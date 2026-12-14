import Target

open SimpleGraph
open scoped Sym2

-- Distances along paths and cycles.
private theorem ascendPath {n : ℕ} (a : Fin n) (v : ℕ) (hv : v < n) (h : a.val ≤ v) :
    ∃ p : (pathGraph n).Walk a ⟨v, hv⟩, p.length = v - a.val := by
  induction v with
  | zero =>
    have eq : a = ⟨0, hv⟩ := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst a
    exact ⟨.nil, rfl⟩
  | succ v ih =>
    by_cases he : a.val = v + 1
    · have eq : a = ⟨v+1, hv⟩ := Fin.ext he
      subst a
      exact ⟨.nil, by simp⟩
    · have hprev : v < n := by omega
      obtain ⟨p, hp⟩ := ih hprev (by omega)
      have hadj : (pathGraph n).Adj ⟨v, hprev⟩ ⟨v+1, hv⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      refine ⟨p.append hadj.toWalk, ?_⟩
      have hlen : hadj.toWalk.length = 1 := rfl
      rw [Walk.length_append, hlen, hp]
      omega

private theorem pathWalk_sound {n : ℕ} {a b : Fin n} (p : (pathGraph n).Walk a b) :
    a.val ≤ b.val + p.length ∧ b.val ≤ a.val + p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj p ih =>
    obtain h | h := pathGraph_adj.mp hadj <;>
      simp only [Walk.length_cons] <;> omega

theorem soltes_path_distance {n : ℕ} (a b : Fin n) :
    (pathGraph n).dist a b = a.val - b.val + (b.val - a.val) := by
  obtain ⟨p, hp⟩ := ((preconnected_pathGraph n) a b).exists_walk_length_eq_dist
  obtain ⟨hl, hr⟩ := pathWalk_sound p
  apply le_antisymm _ (by omega)
  by_cases h : a.val ≤ b.val
  · obtain ⟨w, hw⟩ := ascendPath a b.val b.isLt h
    have upper : (pathGraph n).dist a b ≤ b.val - a.val := hw ▸ (pathGraph n).dist_le w
    omega
  · obtain ⟨w, hw⟩ := ascendPath b a.val a.isLt (by omega)
    have upper : (pathGraph n).dist a b ≤ w.reverse.length := (pathGraph n).dist_le w.reverse
    rw [Walk.length_reverse, hw] at upper
    omega

private theorem cycle_adj_in_indices {n : ℕ} {a b : Fin n} (h : (cycleGraph n).Adj a b) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val + 1 = n) ∨ (b.val = 0 ∧ a.val + 1 = n) := by
  have step (x y : Fin n) (h : (x-y).val = 1) :
      y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val+1=n) := by
    have hx := x.isLt
    have hy := y.isLt
    rw [Fin.val_sub] at h
    by_cases hn : n ≤ n - y.val + x.val
    · rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  rcases cycleGraph_adj'.mp h with hab | hba
  · exact (step a b hab).elim (fun h' => Or.inr (Or.inl h'))
      (fun h' => Or.inr (Or.inr (Or.inl h')))
  · exact (step b a hba).elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr h')))

private def cycleIndexDistance {n : ℕ} (a b : Fin n) : ℕ :=
  let d := a.val - b.val + (b.val - a.val)
  min d (n-d)

private theorem cycleIndexDistance_Lipschitz {n : ℕ} (a : Fin n) {x y : Fin n}
    (h : (cycleGraph n).Adj x y) :
    cycleIndexDistance a y ≤ cycleIndexDistance a x + 1 := by
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  rcases cycle_adj_in_indices h with h' | h' | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
    unfold cycleIndexDistance <;> dsimp <;> omega

private theorem cycleWalk_sound {n : ℕ} (a : Fin n) {x y : Fin n}
    (p : (cycleGraph n).Walk x y) :
    cycleIndexDistance a y ≤ cycleIndexDistance a x + p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj p ih =>
    have step := cycleIndexDistance_Lipschitz a hadj
    simp only [Walk.length_cons]
    omega

theorem soltes_cycle_distance {n : ℕ} (a b : Fin n) :
    (cycleGraph n).dist a b = cycleIndexDistance a b := by
  wlog h : a.val ≤ b.val generalizing a b
  · rw [dist_comm]
    have := this b a (Nat.le_of_lt (Nat.lt_of_not_ge h))
    simpa [cycleIndexDistance, Nat.add_comm] using this
  obtain ⟨p, hp⟩ := (preconnected_cycleGraph a b).exists_walk_length_eq_dist
  have lower := cycleWalk_sound a p
  simp only [hp, cycleIndexDistance, Nat.sub_self, Nat.zero_add, Nat.zero_min] at lower
  apply le_antisymm _ lower
  have straight {u v : Fin n} (h : u.val ≤ v.val) :
      ∃ r : (cycleGraph n).Walk u v, r.length = v.val - u.val := by
    obtain ⟨r, hr⟩ := ascendPath u v.val v.isLt h
    exact ⟨r.map (Hom.ofLE pathGraph_le_cycleGraph), by simpa using hr⟩
  obtain ⟨r, hr⟩ := straight h
  have direct := (cycleGraph n).dist_le r
  rw [hr] at direct
  have ha := a.isLt
  have hb := b.isLt
  have side : a.val - b.val = 0 := Nat.sub_eq_zero_of_le h
  simp only [side, Nat.zero_add]
  apply le_min direct
  by_cases small : n = 1
  · omega
  have hn : 1 < n := by omega
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n-1, by omega⟩
  obtain ⟨front, hfront⟩ := straight (u := first) (v := a) (by change 0 ≤ a.val; omega)
  obtain ⟨back, hback⟩ := straight (u := b) (v := last)
    (by change b.val ≤ n-1; omega)
  have turn : (cycleGraph n).Adj first last := by
    apply cycleGraph_adj'.mpr
    left
    rw [Fin.val_sub]
    change (n - (n-1) + 0) % n = 1
    rw [show n - (n-1) + 0 = 1 by omega, Nat.mod_eq_of_lt hn]
  have around := (cycleGraph n).dist_le (front.reverse.append (turn.toWalk.append back.reverse))
  have turnLen : turn.toWalk.length = 1 := rfl
  simp only [Walk.length_append, Walk.length_reverse, turnLen, hfront, hback, first, last] at around
  omega

-- Reachability after deletion.
private theorem bouquetAt_injective {k n r : ℕ} (branch : Fin k) :
    Function.Injective (bouquetAt (n := n) (r := r) branch) := by
  intro a b h
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · exact Fin.ext (ha.trans hb.symm)
  · simp [bouquetAt, ha, hb] at h
  · simp [bouquetAt, ha, hb] at h
  · simp [bouquetAt, ha, hb, Fin.ext_iff] at h ⊢
    omega

private theorem bouquetAt_ne_removed {k n r : ℕ}
    (j : Fin n) (hj : 0 < j.val) (branches : Finset (Fin k))
    (branch : Fin k) (i : Fin n)
    (hi : branch ∉ branches ∨ i.val ≠ j.val) :
    bouquetAt (r := r) branch i ∉ bouquetRemoved j branches := by
  intro h
  obtain ⟨other, ho, hsame⟩ := Finset.mem_image.mp h
  have hj' : j.val ≠ 0 := Nat.ne_of_gt hj
  by_cases hi' : i.val = 0
  · simp [bouquetAt, hi', hj'] at hsame
  · simp [bouquetAt, hi', hj', Fin.ext_iff] at hsame
    rcases hi with hn | hn
    · exact hn ((Fin.ext hsame.1 : other = branch) ▸ ho)
    · exact hn (by omega)

private theorem bouquetAt_adj {k n r : ℕ} (branch : Fin k) {i j : Fin n}
    (h : (cycleGraph n).Adj i j) :
    (bouquet (r := r)).Adj (bouquetAt branch i) (bouquetAt branch j) := by
  apply (fromEdgeSet_adj _).mpr
  exact ⟨Or.inl ⟨branch, i, j, h, rfl⟩,
    fun he => h.ne (bouquetAt_injective branch he)⟩

theorem soltes_bouquet_after_connected {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (branches : Finset (Fin k)) : (bouquetAfter (r := r) j branches).Connected := by
  classical
  let G := bouquetAfter (r := r) j branches
  have hubOk : (none : BouquetVertex k n r) ∉ bouquetRemoved j branches := by
    intro h
    obtain ⟨branch, _, he⟩ := Finset.mem_image.mp h
    simp [bouquetAt, Nat.ne_of_gt hj] at he
  let hub : {v : BouquetVertex k n r // v ∉ bouquetRemoved j branches} := ⟨none, hubOk⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨hub, ?_⟩
  rintro ⟨_ | vertex, hvertex⟩
  · exact Reachable.rfl
  cases vertex with
  | inr leaf =>
    apply Adj.reachable
    change bouquet.Adj none (some (Sum.inr leaf))
    exact (fromEdgeSet_adj _).mpr ⟨Or.inr ⟨leaf, rfl⟩, by simp⟩
  | inl branchIndex =>
    obtain ⟨branch, index⟩ := branchIndex
    let point (i : Fin n) (allowed : branch ∉ branches ∨ i.val ≠ j.val) :=
      (⟨bouquetAt (r := r) branch i,
        bouquetAt_ne_removed j hj branches branch i allowed⟩ :
        {v : BouquetVertex k n r // v ∉ bouquetRemoved j branches})
    have edge (i i' : Fin n) (hi : branch ∉ branches ∨ i.val ≠ j.val)
        (hi' : branch ∉ branches ∨ i'.val ≠ j.val)
        (ha : (cycleGraph n).Adj i i') :
        G.Reachable (point i hi) (point i' hi') :=
      Adj.reachable (bouquetAt_adj branch ha)
    have consecutive (a b : Fin n) (hab : a.val + 1 = b.val) :
        (cycleGraph n).Adj a b := by
      apply cycleGraph_adj'.mpr
      right
      have hlt := b.isLt
      rw [Fin.val_sub]
      have h : n - a.val + b.val = n + 1 := by
        have := a.isLt
        omega
      rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have leftPath (s : ℕ) (hs : s < n) (hside : branch ∉ branches ∨ s < j.val) :
        G.Reachable hub (point ⟨s, hs⟩ (hside.imp_right (fun h => Nat.ne_of_lt h))) := by
      induction s with
      | zero =>
        have he : hub = point ⟨0, hs⟩ (hside.imp_right (fun h => Nat.ne_of_lt h)) :=
          Subtype.ext (by simp [hub, point, bouquetAt])
        exact he ▸ Reachable.rfl
      | succ s ih =>
        have hs' : s < n := by omega
        have hside' : branch ∉ branches ∨ s < j.val := hside.imp_right (fun h => by omega)
        exact (ih hs' hside').trans
          (edge _ _ (hside'.imp_right Nat.ne_of_lt) (hside.imp_right Nat.ne_of_lt)
            (consecutive ⟨s, hs'⟩ ⟨s+1, hs⟩ rfl))
    have wrap (last : Fin n) (h : last.val + 1 = n) :
        (cycleGraph n).Adj ⟨0, by omega⟩ last := by
      apply cycleGraph_adj'.mpr
      left
      rw [Fin.val_sub]
      simp only [Nat.add_zero]
      have hz : n - last.val = 1 := by omega
      rw [hz, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have rightPath (offset : ℕ) (ho : offset < n) (hside : j.val < n - 1 - offset) :
        G.Reachable hub (point ⟨n - 1 - offset, by omega⟩ (Or.inr (Nat.ne_of_gt hside))) := by
      induction offset with
      | zero =>
        let zero : Fin n := ⟨0, ho⟩
        let last : Fin n := ⟨n - 1, by omega⟩
        have zeroOk : branch ∉ branches ∨ zero.val ≠ j.val := Or.inr (by
          change 0 ≠ j.val
          omega)
        have lastOk : branch ∉ branches ∨ last.val ≠ j.val := Or.inr (by
          change n - 1 ≠ j.val
          omega)
        have atEnd : last.val + 1 = n := by
          change n - 1 + 1 = n
          omega
        have he : hub = point zero zeroOk := Subtype.ext (by simp [hub, point, bouquetAt, zero])
        rw [he]
        exact edge zero last zeroOk lastOk (wrap last atEnd)
      | succ offset ih =>
        have ho' : offset < n := by omega
        have hside' : j.val < n - 1 - offset := by omega
        have hstep : n - 1 - (offset + 1) + 1 = n - 1 - offset := by omega
        exact (ih ho' hside').trans
          (edge _ _ (Or.inr (Nat.ne_of_gt hside')) (Or.inr (Nat.ne_of_gt hside))
            (consecutive ⟨n - 1 - (offset + 1), by omega⟩
              ⟨n - 1 - offset, by omega⟩ hstep).symm)
    let i : Fin n := ⟨index.val + 1, by have := index.isLt; omega⟩
    have idxCorrect : bouquetAt (r := r) branch i = some (Sum.inl (branch, index)) := by
      simp [bouquetAt, i]
    have allowed : branch ∉ branches ∨ i.val ≠ j.val := by
      by_contra! bad
      have hi : i = j := Fin.ext bad.2
      apply hvertex
      exact Finset.mem_image.mpr ⟨branch, bad.1, hi ▸ idxCorrect⟩
    have he : point i allowed = ⟨some (Sum.inl (branch, index)), hvertex⟩ :=
      Subtype.ext idxCorrect
    rw [← he]
    obtain hn | hi := allowed
    · exact leftPath i.val i.isLt (Or.inl hn)
    · rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact leftPath i.val i.isLt (Or.inr hlt)
      · have hoff : n - 1 - i.val < n := by have := i.isLt; omega
        have hloc : n - 1 - (n - 1 - i.val) = i.val := by have := i.isLt; omega
        let upper : Fin n := ⟨n - 1 - (n - 1 - i.val), by omega⟩
        have above : j.val < upper.val := by simpa only [upper, hloc] using hgt
        have upperOk : branch ∉ branches ∨ upper.val ≠ j.val := Or.inr (Nat.ne_of_gt above)
        have hp : G.Reachable hub (point upper upperOk) :=
          rightPath (n - 1 - i.val) hoff above
        have samePoint : point upper upperOk = point i (Or.inr hi) := by
          apply Subtype.ext
          change bouquetAt branch upper = bouquetAt branch i
          exact congrArg (bouquetAt branch) (Fin.ext hloc)
        exact samePoint ▸ hp


-- A walk between distinct branches passes through the hub.
private def bouquetBranch {k n r : ℕ} : BouquetVertex k n r → Option (Fin k ⊕ Fin r)
  | none => none
  | some (Sum.inl (branch, _)) => some (Sum.inl branch)
  | some (Sum.inr leaf) => some (Sum.inr leaf)

private theorem bouquetAt_branch {k n r : ℕ} {branch : Fin k} {i : Fin n}
    (h : bouquetAt (r := r) branch i ≠ none) :
    bouquetBranch (bouquetAt (r := r) branch i) = some (Sum.inl branch) := by
  by_cases hi : i.val = 0
  · exact (h (by simp [bouquetAt, hi])).elim
  · simp [bouquetBranch, bouquetAt, hi]

private theorem bouquet_adj_preserves_branch {k n r : ℕ}
    {v w : BouquetVertex k n r} (h : (bouquet (k:=k) (n:=n) (r:=r)).Adj v w)
    (hv : v ≠ none) (hw : w ≠ none) : bouquetBranch v = bouquetBranch w := by
  have he := ((fromEdgeSet_adj _).mp h).1
  rcases he with ⟨branch, i, i', _, hpair⟩ | ⟨leaf, hpair⟩
  · rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals rw [bouquetAt_branch hv, bouquetAt_branch hw]
  · rw [Sym2.eq_iff] at hpair
    exact hpair.elim (fun h' => (hv h'.1).elim) (fun h' => (hw h'.2).elim)

private theorem branch_preserved_along_walk {V β : Type*} {G : SimpleGraph V}
    (hub : V) (branch : V → β)
    (edge : ∀ {x y}, G.Adj x y → x ≠ hub → y ≠ hub → branch x = branch y)
    {v w : V} (p : G.Walk v w) (h : hub ∉ p.support) : branch v = branch w := by
  induction p with
  | nil => rfl
  | @cons u v w huv tail ih =>
    have hf : u ≠ hub := by
      intro he
      apply h
      subst u
      simp
    have ht : hub ∉ tail.support := by
      intro he
      exact h (by simp [he])
    have hv : v ≠ hub := by
      intro he
      apply ht
      rw [← he]
      exact tail.start_mem_support
    exact (edge huv hf hv).trans (ih ht)

theorem soltes_dist_across_branches {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (branches : Finset (Fin k))
    (v w : {u : BouquetVertex k n r // u ∉ bouquetRemoved j branches})
    (hub : {u : BouquetVertex k n r // u ∉ bouquetRemoved j branches})
    (hHub : hub.val = none) (hDifferent : bouquetBranch v.val ≠ bouquetBranch w.val) :
    (bouquetAfter j branches).dist v w =
      (bouquetAfter j branches).dist v hub + (bouquetAfter j branches).dist hub w := by
  classical
  let G := bouquetAfter (r := r) j branches
  have connected : G.Connected := soltes_bouquet_after_connected j hj branches
  apply le_antisymm connected.dist_triangle
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist v w
  have hSupport : hub ∈ p.support := by
    by_contra h
    apply hDifferent
    apply branch_preserved_along_walk hub (fun x => bouquetBranch x.val) _ p h
    intro x y he hx hy
    exact bouquet_adj_preserves_branch he
      (fun h' => hx (Subtype.ext (h'.trans hHub.symm)))
      (fun h' => hy (Subtype.ext (h'.trans hHub.symm)))
  have hl := G.dist_le (p.takeUntil hub hSupport)
  have hr := G.dist_le (p.dropUntil hub hSupport)
  have hlength := congrArg Walk.length (Walk.take_spec p hSupport)
  rw [Walk.length_append, hp] at hlength
  omega


private theorem walk_image_with_collapses {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : V → W)
    (edge : ∀ {x y}, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {x y : V} (p : G.Walk x y) : ∃ q : H.Walk (f x) (f y), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons x z y h tail ih =>
    obtain ⟨q, hq⟩ := ih
    rcases edge h with eq | adj
    · refine ⟨q.copy eq.symm rfl, ?_⟩
      simpa using hq.trans (Nat.le_succ _)
    · exact ⟨q.cons adj, Nat.succ_le_succ hq⟩

theorem soltes_isometric_section {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (Gconn : G.Connected) (insert : H →g G) (project : V → W)
    (leftInv : Function.LeftInverse project insert)
    (projectAdj : ∀ {x y}, G.Adj x y → project x = project y ∨ H.Adj (project x) (project y))
    (a b : W) : G.dist (insert a) (insert b) = H.dist a b := by
  obtain ⟨p, hp⟩ := Gconn.exists_walk_length_eq_dist (insert a) (insert b)
  obtain ⟨q, hq⟩ := walk_image_with_collapses project @projectAdj p
  let image : H.Walk a b := q.copy (leftInv a) (leftInv b)
  have hreach : H.Reachable a b := image.reachable
  obtain ⟨s, hs⟩ := hreach.exists_walk_length_eq_dist
  apply le_antisymm
  · simpa [hs] using G.dist_le (s.map insert)
  · have hd : H.dist a b ≤ q.length := by
      simpa only [image, Walk.length_copy] using H.dist_le image
    exact hd.trans (hp ▸ hq)


-- Retraction onto a branch preserves its intrinsic distances.
private def branchZero {n : ℕ} (hn : 0 < n) : Fin n := ⟨0, hn⟩

private def branchPositive {n : ℕ} (x : Fin (n-1)) : Fin n :=
  ⟨x.val + 1, by have := x.isLt; omega⟩

private def bouquetProject {k n r : ℕ} (branch : Fin k) (hn : 0 < n) :
    BouquetVertex k n r → Fin n
  | none => branchZero hn
  | some (Sum.inl (other, x)) =>
    if other = branch then branchPositive x else branchZero hn
  | some (Sum.inr _) => branchZero hn

private theorem bouquetProject_at {k n r : ℕ} (branch other : Fin k) (hn : 0 < n)
    (i : Fin n) :
    bouquetProject (r := r) branch hn (bouquetAt other i) =
      if other = branch then i else branchZero hn := by
  by_cases hi : i.val = 0
  · have he : i = branchZero hn := Fin.ext hi
    simp [bouquetAt, bouquetProject, he, branchZero]
  · by_cases hb : other = branch
    · simp [bouquetAt, hi, bouquetProject, hb]
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    · simp [bouquetAt, hi, bouquetProject, hb]

private theorem bouquetProject_adj {k n r : ℕ} (branch : Fin k) (hn : 0 < n)
    {v w : BouquetVertex k n r} (h : (bouquet (k:=k) (n:=n) (r:=r)).Adj v w) :
    bouquetProject branch hn v = bouquetProject branch hn w ∨
      (cycleGraph n).Adj (bouquetProject branch hn v) (bouquetProject branch hn w) := by
  rcases ((fromEdgeSet_adj _).mp h).1 with ⟨other, x, y, hxy, he⟩ | ⟨leaf, he⟩
  · rw [Sym2.eq_iff] at he
    by_cases hb : other = branch
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (by simpa [bouquetProject_at, hb] using hxy)
      · exact Or.inr (by simpa [bouquetProject_at, hb] using hxy.symm)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals exact Or.inl (by simp [bouquetProject_at, hb])
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals exact Or.inl rfl

private theorem bouquetProject_allowed {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (branches : Finset (Fin k)) (branch : Fin k)
    (v : {u : BouquetVertex k n r // u ∉ bouquetRemoved j branches}) :
    branch ∉ branches ∨ (bouquetProject branch (Nat.zero_lt_of_lt j.isLt) v.val).val ≠ j.val := by
  by_cases hb : branch ∈ branches
  · right
    rcases v with ⟨_ | variant, hv⟩
    · exact Nat.ne_of_lt hj
    · cases variant with
      | inr leaf => exact Nat.ne_of_lt hj
      | inl pair =>
        obtain ⟨other, x⟩ := pair
        by_cases same : other = branch
        · subst other
          intro he
          have hjx : j.val = x.val + 1 := by
            simpa [bouquetProject, branchPositive] using he.symm
          apply hv
          refine Finset.mem_image.mpr ⟨branch, hb, ?_⟩
          simp [bouquetAt, hjx]
        · simpa [bouquetProject, same, branchZero] using Nat.ne_of_lt hj
  · exact Or.inl hb

theorem soltes_same_branch_distance {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (branches : Finset (Fin k)) (branch : Fin k)
    (a b : {x : Fin n // branch ∉ branches ∨ x.val ≠ j.val}) :
    (bouquetAfter j branches).dist
      ⟨bouquetAt (r := r) branch a.val, bouquetAt_ne_removed j hj branches branch a.val a.prop⟩
      ⟨bouquetAt (r := r) branch b.val, bouquetAt_ne_removed j hj branches branch b.val b.prop⟩ =
    ((cycleGraph n).induce {x : Fin n | branch ∉ branches ∨ x.val ≠ j.val}).dist a b := by
  let G := bouquetAfter (r := r) j branches
  let H := (cycleGraph n).induce {x : Fin n | branch ∉ branches ∨ x.val ≠ j.val}
  let embed : H →g G :=
    { toFun := fun x => ⟨bouquetAt branch x.val, bouquetAt_ne_removed j hj branches branch x.val x.prop⟩
      map_rel' := fun h => bouquetAt_adj branch h }
  let project : {u : BouquetVertex k n r // u ∉ bouquetRemoved j branches} →
      {x : Fin n // branch ∉ branches ∨ x.val ≠ j.val} :=
    fun v => ⟨bouquetProject branch (Nat.zero_lt_of_lt j.isLt) v.val,
      bouquetProject_allowed j hj branches branch v⟩
  change G.dist (embed a) (embed b) = H.dist a b
  apply soltes_isometric_section (soltes_bouquet_after_connected j hj branches) embed project
  · intro x
    apply Subtype.ext
    change bouquetProject branch _ (bouquetAt (r := r) branch x.val) = x.val
    simp [bouquetProject_at]
  · intro x y he
    rcases bouquetProject_adj branch (Nat.zero_lt_of_lt j.isLt) he with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h


-- Starting after the removed vertex identifies a cut cycle with a path.
private def deletedCycleRank {n : ℕ} (j : Fin n)
    (i : {v : Fin n // v.val ≠ j.val}) : Fin (n - 1) :=
  ⟨if j.val < i.val.val then i.val.val - (j.val+1)
    else n-(j.val+1)+i.val.val, by
    have hi := i.val.isLt
    have hj := j.isLt
    have hne := i.prop
    split <;> omega⟩

private def deletedCycleVertex {n : ℕ} (j : Fin n) (x : Fin (n-1)) :
    {v : Fin n // v.val ≠ j.val} := by
  let i := if x.val < n-(j.val+1) then x.val+j.val+1 else x.val-(n-(j.val+1))
  have hx := x.isLt
  have hj := j.isLt
  exact ⟨⟨i, by dsimp [i]; split <;> omega⟩, by
    change i ≠ j.val
    dsimp [i]
    split <;> omega⟩

private def deletedCycleEquiv {n : ℕ} (j : Fin n) :
    {v : Fin n // v.val ≠ j.val} ≃ Fin (n-1) where
  toFun := deletedCycleRank j
  invFun := deletedCycleVertex j
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hx := x.val.isLt
    have hj := j.isLt
    have hn := x.prop
    simp only [deletedCycleVertex, deletedCycleRank]
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    have hx := x.isLt
    have hj := j.isLt
    simp only [deletedCycleVertex, deletedCycleRank]
    split_ifs <;> omega

private theorem shifted_adj_iff {n : ℕ} (j : Fin n)
    (a b : {v : Fin n // v.val ≠ j.val}) :
    (cycleGraph n).Adj a.val b.val ↔
      (pathGraph (n-1)).Adj (deletedCycleRank j a) (deletedCycleRank j b) := by
  have ha := a.val.isLt
  have hb := b.val.isLt
  have hj := j.isLt
  have hane := a.prop
  have hbne := b.prop
  rw [pathGraph_adj]
  simp only [deletedCycleRank]
  constructor
  · intro h
    rcases cycle_adj_in_indices h with h' | h' | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
      split_ifs <;> omega
  · intro h
    have h' : a.val.val + 1 = b.val.val ∨ b.val.val + 1 = a.val.val ∨
        (a.val.val = 0 ∧ b.val.val + 1 = n) ∨ (b.val.val = 0 ∧ a.val.val + 1 = n) := by
      split_ifs at h <;> omega
    have wrap {u v : Fin n} (hu : u.val = 0) (hv : v.val + 1 = n) :
        (cycleGraph n).Adj u v := by
      apply cycleGraph_adj'.mpr
      left
      have hn : 1 < n := by omega
      rw [Fin.val_sub, hu, Nat.add_zero, show n-v.val = 1 by omega, Nat.mod_eq_of_lt hn]
    rcases h' with ha' | hb' | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl ha'))
    · exact pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inr hb'))
    · exact wrap ha' hb'
    · exact (wrap ha' hb').symm

def soltes_deleted_cycle_iso {n : ℕ} (j : Fin n) :
    ((cycleGraph n).induce {i : Fin n | i.val ≠ j.val}) ≃g pathGraph (n-1) where
  toEquiv := deletedCycleEquiv j
  map_rel_iff' := fun {a b} => (shifted_adj_iff j a b).symm

theorem soltes_deleted_cycle_dist {n : ℕ} (j : Fin n)
    (a b : {i : Fin n // i.val ≠ j.val}) :
    ((cycleGraph n).induce {i : Fin n | i.val ≠ j.val}).dist a b =
      (deletedCycleRank j a).val - (deletedCycleRank j b).val +
        ((deletedCycleRank j b).val - (deletedCycleRank j a).val) := by
  let E := soltes_deleted_cycle_iso j
  have hn : 0 < n - 1 := Nat.zero_lt_of_lt (deletedCycleRank j a).isLt
  have connected : (pathGraph (n-1)).Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨0, hn⟩, fun i => (preconnected_pathGraph _) _ i⟩
  have sourceConnected := E.connected_iff.mpr connected
  have metric := soltes_isometric_section sourceConnected E.symm.toHom E
    E.apply_symm_apply (fun h => Or.inr (E.map_rel_iff'.mpr h)) (E a) (E b)
  change ((cycleGraph n).induce {i : Fin n | i.val ≠ j.val}).dist
    (E.symm (E a)) (E.symm (E b)) = (pathGraph (n-1)).dist (E a) (E b) at metric
  rw [E.symm_apply_apply, E.symm_apply_apply, soltes_path_distance] at metric
  exact metric


open scoped BigOperators
open Finset

-- Exact distance sums for a path and an even cycle.
private theorem sum_sub_right (n i : ℕ) :
    (∑ j ∈ range n, (j - i)) = ∑ j ∈ range (n-i), j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hi : i ≤ n
    · rw [show n + 1 - i = (n-i) + 1 by omega, sum_range_succ]
    · rw [show n - i = 0 by omega, show n+1-i = 0 by omega]
      simp

theorem soltes_path_transmission_range (n i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, ((i - j) + (j-i))) = (i+1).choose 2 + (n-i).choose 2 := by
  have hflip : (∑ j ∈ range n, (i - j)) = ∑ j ∈ range n, (j - (n - 1 - i)) := by
    rw [← sum_range_reflect (fun j => i-j) n]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    omega
  rw [sum_add_distrib, hflip, sum_sub_right, sum_sub_right]
  rw [show n - (n - 1 - i) = i + 1 by omega, Nat.choose_two_right, Nat.choose_two_right]
  simp [sum_range_id]

private theorem sum_choose_two (n : ℕ) :
    (∑ i ∈ range n, (i+1).choose 2) = (n+1).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, ih]
    change (n + 1).choose 3 + (n + 1).choose 2 = (n + 1).succ.choose (Nat.succ 2)
    rw [Nat.choose_succ_succ]
    exact Nat.add_comm _ _

theorem soltes_path_wiener_range (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, ((i-j) + (j-i))) = 2 * ((n+1).choose 3) := by
  have hflip : (∑ i ∈ range n, (n-i).choose 2) = ∑ i ∈ range n, (i+1).choose 2 := by
    rw [← sum_range_reflect (fun i => (n-i).choose 2) n]
    apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    rw [show n - (n - 1 - i) = i+1 by omega]
  calc
    (∑ i ∈ range n, ∑ j ∈ range n, ((i-j) + (j-i))) =
        ∑ i ∈ range n, ((i+1).choose 2 + (n-i).choose 2) :=
      sum_congr rfl (fun i hi => soltes_path_transmission_range n i (mem_range.mp hi))
    _ = 2 * ((n+1).choose 3) := by
      rw [sum_add_distrib, hflip, sum_choose_two, two_mul]


private theorem cycle_range_transmission (m : ℕ) :
    (∑ i ∈ Finset.range (m+m), min i (m+m-i)) = m * m := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range m, min i (m+m-i)) = ∑ i ∈ Finset.range m, i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact Nat.min_eq_left (by omega)
  have back : (∑ i ∈ Finset.range m, min (m+i) (m+m-(m+i))) =
      ∑ i ∈ Finset.range m, (m-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  rw [front, back, ← Finset.sum_add_distrib]
  calc
    (∑ i ∈ Finset.range m, (i + (m-i))) = ∑ _i ∈ Finset.range m, m := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      omega
    _ = m * m := by simp

private theorem soltes_iso_distance {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hc : G.Connected) (u v : V) :
    G.dist u v = H.dist (e u) (e v) := by
  have got := soltes_isometric_section hc e.symm.toHom e
    e.apply_symm_apply (fun h => Or.inr (e.map_rel_iff'.mpr h)) (e u) (e v)
  change G.dist (e.symm (e u)) (e.symm (e v)) = _ at got
  simpa only [e.symm_apply_apply] using got

private def rotateCycle {n : ℕ} [NeZero n] (a : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro b c
    change (cycleGraph n).Adj (b+a) (c+a) ↔ (cycleGraph n).Adj b c
    simp only [cycleGraph_adj', add_sub_add_right_eq_sub]

theorem soltes_even_cycle_transmission (m : ℕ) (hm : 0 < m) (a : Fin (m+m)) :
    (∑ b : Fin (m+m), (cycleGraph (m+m)).dist a b) = m * m := by
  let : NeZero (m+m) := ⟨by omega⟩
  let G := cycleGraph (m+m)
  have connected : G.Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨0, fun b => preconnected_cycleGraph 0 b⟩
  have h0 : (0 : Fin (m+m)) + a = a := zero_add a
  calc
    (∑ b : Fin (m+m), G.dist a b) = ∑ b : Fin (m+m), G.dist 0 b :=
      Fintype.sum_equiv (Equiv.addRight a).symm _ _ (fun b => by
        have E := soltes_iso_distance (rotateCycle a) connected 0 ((Equiv.addRight a).symm b)
        change G.dist 0 ((Equiv.addRight a).symm b) =
          G.dist (0 + a) (Equiv.addRight a ((Equiv.addRight a).symm b)) at E
        rw [h0, Equiv.apply_symm_apply] at E
        exact E.symm)
    _ = m * m := by
      simp only [G, soltes_cycle_distance, cycleIndexDistance, Fin.val_zero, Nat.zero_sub,
        Nat.sub_zero, Nat.zero_add]
      rw [Fin.sum_univ_eq_sum_range (fun i => min i (m+m-i)) (m+m)]
      exact cycle_range_transmission m

theorem soltes_even_cycle_wiener (m : ℕ) (hm : 0 < m) :
    (∑ a : Fin (m+m), ∑ b : Fin (m+m), (cycleGraph (m+m)).dist a b) = (m+m)*(m*m) := by
  simp only [soltes_even_cycle_transmission m hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

theorem soltes_path_transmission {n : ℕ} (a : Fin n) :
    (∑ b : Fin n, (pathGraph n).dist a b) = (a.val+1).choose 2 + (n-a.val).choose 2 := by
  simp only [soltes_path_distance]
  rw [Fin.sum_univ_eq_sum_range (fun b => (a.val - b) + (b-a.val))]
  exact soltes_path_transmission_range n a.val a.isLt

theorem soltes_path_wiener (n : ℕ) :
    (∑ a : Fin n, ∑ b : Fin n, (pathGraph n).dist a b) = 2 * ((n+1).choose 3) := by
  simp only [soltes_path_distance]
  calc
    (∑ a : Fin n, ∑ b : Fin n, (a.val - b.val + (b.val - a.val))) =
        ∑ a : Fin n, ∑ b ∈ Finset.range n, (a.val - b + (b - a.val)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fin.sum_univ_eq_sum_range (fun b => a.val - b + (b-a.val)) n
    _ = 2 * ((n+1).choose 3) := by
      rw [Fin.sum_univ_eq_sum_range (fun a => ∑ j ∈ Finset.range n, ((a-j) + (j-a))) n]
      exact soltes_path_wiener_range n


open scoped BigOperators

-- Decompose the ordered sum by the branches of the bouquet.
theorem soltes_bouquet_wiener_sum {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Fintype (B i)]
    (D : Option (Sigma B) → Option (Sigma B) → ℕ)
    (hzero : D none none = 0)
    (hsymm : ∀ x y, D x y = D y x)
    (hsep : ∀ (i j : I) (_hi : i ≠ j) (a : B i) (b : B j),
      D (some ⟨i, a⟩) (some ⟨j, b⟩) =
        D (some ⟨i, a⟩) none + D (some ⟨j, b⟩) none) :
    (∑ x : Option (Sigma B), ∑ y : Option (Sigma B), D x y) =
      ∑ i : I,
        ((∑ a : B i, ∑ b : B i, D (some ⟨i, a⟩) (some ⟨i, b⟩)) +
          2 * (1 + (∑ j : I, Fintype.card (B j)) - Fintype.card (B i)) *
            (∑ a : B i, D (some ⟨i, a⟩) none)) := by
  classical
  let T (i : I) := ∑ a : B i, D (some ⟨i,a⟩) none
  let N (i : I) := Fintype.card (B i)
  let Q (i j : I) := ∑ a : B i, ∑ b : B j, D (some ⟨i,a⟩) (some ⟨j,b⟩)
  have hCross (i j : I) (h : i ≠ j) : Q i j = T i * N j + N i * T j := by
    simp only [Q, hsep i j h, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
    rw [← Finset.mul_sum]
    change N j * T i + N i * T j = _
    rw [mul_comm (N j)]
  have hroot : (∑ x : Sigma B, D none (some x)) = ∑ i : I, T i := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun _ _ => hsymm _ _))
  have hflat :
      (∑ x : Option (Sigma B), ∑ y : Option (Sigma B), D x y) =
        (∑ i : I, T i) + ∑ i : I, (T i + ∑ j : I, Q i j) := by
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option, hzero, zero_add]
    rw [hroot, Fintype.sum_sigma]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.sum_add_distrib, Fintype.sum_sigma, T, Q]
    rw [Finset.sum_comm]
  have hErase (i : I) : (∑ j ∈ Finset.univ.erase i, N j) = (∑ j : I, N j) - N i := by
    have h := Finset.sum_erase_add (Finset.univ : Finset I) N (Finset.mem_univ i)
    omega
  have hRow (i : I) : (∑ j : I, Q i j) =
      Q i i + (∑ j ∈ Finset.univ.erase i, T i * N j) +
        ∑ j ∈ Finset.univ.erase i, N i * T j := by
    have h := Finset.sum_erase_add (Finset.univ : Finset I) (Q i) (Finset.mem_univ i)
    rw [← h, add_comm, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => hCross i j (Finset.ne_of_mem_erase hj).symm)
  have hFlip : (∑ i : I, ∑ j ∈ Finset.univ.erase i, N i * T j) =
      ∑ i : I, ∑ j ∈ Finset.univ.erase i, T i * N j := by
    simp only [← Finset.filter_ne', Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i = j <;> simp [he, Ne.symm, mul_comm]
  have hsum (i : I) : (∑ j ∈ Finset.univ.erase i, T i * N j) =
      T i * ((∑ j : I, N j) - N i) := by
    rw [← Finset.mul_sum, hErase]
  have hle (i : I) : N i ≤ ∑ j : I, N j := by
    have := Finset.sum_erase_add (Finset.univ : Finset I) N (Finset.mem_univ i)
    omega
  rw [hflat]
  simp_rw [hRow, Finset.sum_add_distrib]
  rw [hFlip]
  simp_rw [hsum]
  change _ = (∑ i : I, Q i i) +
    ∑ i : I, (2 * (1 + (∑ j : I, N j) - N i) * T i)
  have term (i : I) : 2 * (1 + (∑ j : I, N j) - N i) * T i =
      (T i + T i) + (T i * ((∑ j : I, N j) - N i) +
        T i * ((∑ j : I, N j) - N i)) := by
    have hshift : 1 + (∑ j : I, N j) - N i = 1 + ((∑ j : I, N j) - N i) := by
      have := hle i
      omega
    rw [hshift]
    ring
  simp_rw [term, Finset.sum_add_distrib]
  ac_rfl


private def soltesBranchFiber {k n r : ℕ} (j : Fin n) (removed : Finset (Fin k)) :
    Fin k ⊕ Fin r → Type
  | .inl b => {i : Fin n // i.val ≠ 0 ∧ (b ∉ removed ∨ i.val ≠ j.val)}
  | .inr _ => Unit

private noncomputable instance {k n r : ℕ} (j : Fin n) (removed : Finset (Fin k))
    (b : Fin k ⊕ Fin r) : Fintype (soltesBranchFiber j removed b) := by
  classical
  cases b <;> dsimp [soltesBranchFiber] <;> infer_instance

private theorem hub_not_removed {k n r : ℕ}
    (j : Fin n) (hj : 0 < j.val) (removed : Finset (Fin k)) :
    (none : BouquetVertex k n r) ∉ bouquetRemoved j removed := by
  intro h
  obtain ⟨branch, _, e⟩ := Finset.mem_image.mp h
  simp [bouquetAt, Nat.ne_of_gt hj] at e

private theorem leaf_not_removed {k n r : ℕ}
    (j : Fin n) (hj : 0 < j.val) (removed : Finset (Fin k)) (p : Fin r) :
    (some (Sum.inr p) : BouquetVertex k n r) ∉ bouquetRemoved j removed := by
  intro h
  obtain ⟨branch, _, e⟩ := Finset.mem_image.mp h
  simp [bouquetAt, Nat.ne_of_gt hj] at e

private theorem allowed_of_at_not_removed {k n r : ℕ}
    (j : Fin n) (removed : Finset (Fin k)) (branch : Fin k) (i : Fin n)
    (h : bouquetAt (r := r) branch i ∉ bouquetRemoved j removed) :
    branch ∉ removed ∨ i.val ≠ j.val := by
  by_contra! hbad
  exact h (Finset.mem_image.mpr ⟨branch, hbad.1, congrArg (bouquetAt branch) (Fin.ext hbad.2.symm)⟩)

private def expandCoordinates {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) :
    Option (Sigma (soltesBranchFiber (r := r) j removed)) →
      {v : BouquetVertex k n r // v ∉ bouquetRemoved j removed}
  | none => ⟨none, hub_not_removed j hj removed⟩
  | some ⟨.inr p, _⟩ => ⟨some (Sum.inr p), leaf_not_removed j hj removed p⟩
  | some ⟨.inl b, i⟩ => ⟨bouquetAt b i.val, bouquetAt_ne_removed j hj removed b i.val i.prop.2⟩

private theorem expand_coordinates_branch {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (b : Fin k ⊕ Fin r) (i : soltesBranchFiber j removed b) :
    bouquetBranch (expandCoordinates j hj removed (some ⟨b,i⟩)).val = some b := by
  cases b with
  | inr p => rfl
  | inl b =>
    change bouquetBranch (bouquetAt (r:=r) b i.val) = some (.inl b)
    exact bouquetAt_branch (by simp [bouquetAt, i.prop.1])

private theorem expand_coordinates_bijective {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) : Function.Bijective (expandCoordinates (r := r) j hj removed) := by
  constructor
  · rintro (_ | ⟨a,x⟩) (_ | ⟨b,y⟩) h
    · rfl
    · have he := congrArg (fun v => bouquetBranch v.val) h
      rw [expand_coordinates_branch] at he
      simp [expandCoordinates, bouquetBranch] at he
    · have he := congrArg (fun v => bouquetBranch v.val) h
      rw [expand_coordinates_branch] at he
      simp [expandCoordinates, bouquetBranch] at he
    · have he := congrArg (fun v => bouquetBranch v.val) h
      rw [expand_coordinates_branch, expand_coordinates_branch] at he
      have hb : a = b := Option.some.inj he
      subst b
      have hxy : x = y := by
        cases a with
        | inl c =>
          apply Subtype.ext
          exact bouquetAt_injective c (congrArg Subtype.val h)
        | inr c =>
          exact @Subsingleton.elim Unit inferInstance x y
      simp [hxy]
  · rintro ⟨_ | v, hv⟩
    · exact ⟨none, rfl⟩
    · cases v with
      | inr p => exact ⟨some ⟨.inr p, ()⟩, rfl⟩
      | inl p =>
        obtain ⟨b, i⟩ := p
        let vi := branchPositive i
        have hexp : bouquetAt (r:=r) b vi = some (Sum.inl (b,i)) := by
          simp [bouquetAt, vi, branchPositive]
        have hallow := allowed_of_at_not_removed j removed b vi (hexp.symm ▸ hv)
        refine ⟨some ⟨.inl b, ⟨vi, by simp [vi, branchPositive], hallow⟩⟩, ?_⟩
        exact Subtype.ext hexp

private noncomputable def coordinateEquiv {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) :
    Option (Sigma (soltesBranchFiber (r := r) j removed)) ≃
      {v : BouquetVertex k n r // v ∉ bouquetRemoved j removed} :=
  Equiv.ofBijective _ (expand_coordinates_bijective j hj removed)

theorem soltes_bouquet_split {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) :
    let B := soltesBranchFiber (r:=r) j removed
    let E := coordinateEquiv (r:=r) j hj removed
    let G := bouquetAfter (r:=r) j removed
    let N := ∑ b, Fintype.card (B b)
    let D := fun x y => G.dist (E x) (E y)
    doubledWiener G =
      ∑ i, ((∑ a : B i, ∑ b : B i, D (some ⟨i,a⟩) (some ⟨i,b⟩)) +
          2 * (1 + N - Fintype.card (B i)) *
            (∑ a : B i, D (some ⟨i,a⟩) none)) := by
  classical
  dsimp only
  let B := soltesBranchFiber (r:=r) j removed
  let E := coordinateEquiv (r:=r) j hj removed
  let G := bouquetAfter (r:=r) j removed
  let D := fun x y => G.dist (E x) (E y)
  have hsum : (∑ x : Option (Sigma B), ∑ y : Option (Sigma B), D x y) = doubledWiener G := by
    unfold doubledWiener
    apply Fintype.sum_equiv E
    intro x
    exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [← hsum]
  apply soltes_bouquet_wiener_sum B D (dist_self) (fun _ _ => dist_comm)
  intro i l h a b
  have hx := expand_coordinates_branch j hj removed i a
  have hy := expand_coordinates_branch j hj removed l b
  exact (soltes_dist_across_branches j hj removed _ _ (E none) rfl (by
    change bouquetBranch (expandCoordinates j hj removed (some ⟨i,a⟩)).val ≠
      bouquetBranch (expandCoordinates j hj removed (some ⟨l,b⟩)).val
    simpa [hx, hy] using h)).trans (by
    change G.dist (E (some ⟨i,a⟩)) (E none) + G.dist (E none) (E (some ⟨l,b⟩)) = _
    rw [dist_comm (u := E none) (v := E (some ⟨l,b⟩))])


private def withBranchRoot {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (b : Fin k) :
    Option (soltesBranchFiber (r:=r) j removed (.inl b)) →
      {i : Fin n // b ∉ removed ∨ i.val ≠ j.val}
  | none => ⟨⟨0, Nat.zero_lt_of_lt j.isLt⟩, Or.inr (Nat.ne_of_lt hj)⟩
  | some i => ⟨i.val, i.prop.2⟩

private theorem withBranchRoot_bij {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (b : Fin k) :
    Function.Bijective (withBranchRoot (r:=r) j hj removed b) := by
  constructor
  · rintro (_ | a) (_ | c) e
    · rfl
    · exact (c.prop.1 (congrArg (fun x => x.val.val) e).symm).elim
    · exact (a.prop.1 (congrArg (fun x => x.val.val) e)).elim
    · apply congrArg some
      apply Subtype.ext
      exact congrArg (fun x : {i : Fin n // b ∉ removed ∨ i.val ≠ j.val} => x.val) e
  · rintro ⟨i, hi⟩
    by_cases zero : i.val = 0
    · refine ⟨none, Subtype.ext (Fin.ext ?_)⟩
      exact zero.symm
    · exact ⟨some ⟨i,zero,hi⟩, rfl⟩

private noncomputable def rootedBranchEquiv {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (b : Fin k) :
    Option (soltesBranchFiber (r:=r) j removed (.inl b)) ≃
      {i : Fin n // b ∉ removed ∨ i.val ≠ j.val} :=
  Equiv.ofBijective _ (withBranchRoot_bij j hj removed b)

private def rootedSlot {I : Type*} {B : I → Type*} (b : I) :
    Option (B b) → Option (Sigma B)
  | none => none
  | some i => some ⟨b,i⟩

private theorem rootedBranch_matches {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (b : Fin k)
    (x : Option (soltesBranchFiber (r:=r) j removed (.inl b))) :
    (coordinateEquiv j hj removed (rootedSlot (.inl b) x)).val =
      bouquetAt b (rootedBranchEquiv j hj removed b x).val := by
  cases x
  · rfl
  · rfl

private theorem rootedBranch_dist {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (b : Fin k)
    (x y : Option (soltesBranchFiber (r:=r) j removed (.inl b))) :
    let E := coordinateEquiv (r:=r) j hj removed
    let G := bouquetAfter (r:=r) j removed
    let F := rootedBranchEquiv (r:=r) j hj removed b
    G.dist (E (rootedSlot (.inl b) x)) (E (rootedSlot (.inl b) y)) =
      ((cycleGraph n).induce {i : Fin n | b ∉ removed ∨ i.val ≠ j.val}).dist (F x) (F y) := by
  dsimp only
  let F := rootedBranchEquiv (r:=r) j hj removed b
  have hx : coordinateEquiv (r:=r) j hj removed (rootedSlot (.inl b) x) =
      ⟨bouquetAt b (F x).val, bouquetAt_ne_removed j hj removed b (F x).val (F x).prop⟩ :=
    Subtype.ext (rootedBranch_matches j hj removed b x)
  have hy : coordinateEquiv (r:=r) j hj removed (rootedSlot (.inl b) y) =
      ⟨bouquetAt b (F y).val, bouquetAt_ne_removed j hj removed b (F y).val (F y).prop⟩ :=
    Subtype.ext (rootedBranch_matches j hj removed b y)
  rw [hx, hy]
  exact soltes_same_branch_distance j hj removed b (F x) (F y)

private theorem fullRootedSum {A : Type*} [Fintype A] (D : Option A → Option A → ℕ)
    (hself : D none none = 0) (hsymm : ∀ a b, D a b = D b a) :
    (∑ x : Option A, ∑ y : Option A, D x y) =
      (∑ x : A, ∑ y : A, D (some x) (some y)) + 2 * (∑ x : A, D (some x) none) := by
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, hself, zero_add, Finset.sum_add_distrib]
  conv_lhs => enter [1, 2, x]; rw [hsymm]
  omega

theorem soltes_bouquet_rooted_split {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) :
    let B := soltesBranchFiber (r:=r) j removed
    let E := coordinateEquiv (r:=r) j hj removed
    let G := bouquetAfter (r:=r) j removed
    let N := ∑ b, Fintype.card (B b)
    let T := fun b => ∑ i : B b, G.dist (E (some ⟨b,i⟩)) (E none)
    let W := fun b => ∑ a : Option (B b), ∑ c : Option (B b),
      G.dist (E (rootedSlot b a)) (E (rootedSlot b c))
    doubledWiener G =
      ∑ b, (W b + 2 * (N - Fintype.card (B b)) * T b) := by
  classical
  dsimp only
  rw [soltes_bouquet_split j hj removed]
  dsimp only
  apply Finset.sum_congr rfl
  intro b _
  let G := bouquetAfter (r:=r) j removed
  let E := coordinateEquiv (r:=r) j hj removed
  let D := fun a c : Option (soltesBranchFiber (r:=r) j removed b) =>
    G.dist (E (rootedSlot b a)) (E (rootedSlot b c))
  rw [fullRootedSum D (by simp [D]) (fun _ _ => dist_comm)]
  simp only [D, rootedSlot]
  let N := ∑ l, Fintype.card (soltesBranchFiber (r:=r) j removed l)
  let d := Fintype.card (soltesBranchFiber (r:=r) j removed b)
  have hd : d ≤ N := by
    have ht := Finset.sum_erase_add (Finset.univ : Finset (Fin k ⊕ Fin r))
      (fun l => Fintype.card (soltesBranchFiber (r:=r) j removed l)) (Finset.mem_univ b)
    change _ + d = N at ht
    omega
  have expand : (1 + N - d) = 1 + (N-d) := by omega
  change _ + 2 * (1 + N - d) * _ = _
  rw [expand]
  ring


private theorem reindexRootedStats {A V : Type*} [Fintype A] [Fintype V]
    (E : Option A ≃ V) (D : Option A → Option A → ℕ) (H : SimpleGraph V)
    (hMetric : ∀ a b, D a b = H.dist (E a) (E b)) :
    Fintype.card A + 1 = Fintype.card V ∧
      (∑ a : Option A, ∑ b : Option A, D a b) = ∑ a : V, ∑ b : V, H.dist a b ∧
      (∑ a : A, D (some a) none) = ∑ b : V, H.dist (E none) b := by
  constructor
  · simpa using Fintype.card_congr E
  constructor
  · apply Fintype.sum_equiv E
    intro a
    exact Fintype.sum_equiv E _ _ (hMetric a)
  · have full := Fintype.sum_equiv E (fun a => D a none) (fun v => H.dist (E none) v)
        (fun a => (hMetric a none).trans dist_comm)
    rw [Fintype.sum_option, hMetric none none, dist_self, zero_add] at full
    exact full

-- Branch sizes, internal distance sums, and transmissions to the hub.
private theorem soltes_cycle_contrib {k m r : ℕ} (hm : 0 < m)
    (j : Fin (m+m)) (hj : 0 < j.val) (removed : Finset (Fin k)) (i : Fin k) :
    let B := soltesBranchFiber (r:=r) j removed
    let C := coordinateEquiv (r:=r) j hj removed
    let G := bouquetAfter (r:=r) j removed
    let D := fun a b : Option (B (.inl i)) =>
      G.dist (C (rootedSlot (.inl i) a)) (C (rootedSlot (.inl i) b))
    let rank := (deletedCycleRank j ⟨branchZero (Nat.zero_lt_of_lt j.isLt), Nat.ne_of_lt hj⟩).val
    (Fintype.card (B (.inl i)) = if i ∈ removed then m+m-2 else m+m-1) ∧
      ((∑ a, ∑ b, D a b) =
        if i ∈ removed then 2 * ((m+m).choose 3) else (m+m)*(m*m)) ∧
      ((∑ a : B (.inl i), D (some a) none) =
        if i ∈ removed then (rank+1).choose 2 + (m+m-1-rank).choose 2 else m*m) := by
  classical
  dsimp only
  let F := rootedBranchEquiv (r:=r) j hj removed i
  let H := (cycleGraph (m+m)).induce {x : Fin (m+m) | i ∉ removed ∨ x.val ≠ j.val}
  let C := coordinateEquiv (r:=r) j hj removed
  let G := bouquetAfter (r:=r) j removed
  let D := fun a b : Option (soltesBranchFiber (r:=r) j removed (.inl i)) =>
    G.dist (C (rootedSlot (.inl i) a)) (C (rootedSlot (.inl i) b))
  have base := rootedBranch_dist (r:=r) j hj removed i
  by_cases hi : i ∈ removed
  · let e : H ≃g
        (cycleGraph (m+m)).induce {x : Fin (m+m) | x.val ≠ j.val} := by
      exact ⟨Equiv.subtypeEquivRight (fun x => by simp [hi]), fun {_ _} => Iff.rfl⟩
    let intoPath := soltes_deleted_cycle_iso j
    let P : H ≃g pathGraph (m+m-1) := e.trans intoPath
    let E := F.trans P.toEquiv
    have hsize : 0 < m+m-1 := by omega
    have conn : (pathGraph (m+m-1)).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨0,hsize⟩, fun b => (preconnected_pathGraph _) _ b⟩
    have hconn : H.Connected := P.connected_iff.mpr conn
    have criterion (a b) : D a b = (pathGraph (m+m-1)).dist (E a) (E b) :=
      (base a b).trans (soltes_iso_distance P hconn (F a) (F b))
    obtain ⟨card, w, tr⟩ := reindexRootedStats E D _ criterion
    have rootVal : (E none).val =
        (deletedCycleRank j ⟨branchZero (Nat.zero_lt_of_lt j.isLt), Nat.ne_of_lt hj⟩).val := rfl
    simp only [hi, ite_true]
    constructor
    · rw [Fintype.card_fin] at card
      omega
    constructor
    · rw [w, soltes_path_wiener, show m+m-1+1 = m+m by omega]
    · rw [tr, soltes_path_transmission, rootVal]
  · let e : H ≃g cycleGraph (m+m) := by
      refine ⟨Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, ?_⟩, fun {_ _} => Iff.rfl⟩
      intro x
      exact ⟨⟨x, Or.inl hi⟩, rfl⟩
    let E := F.trans e.toEquiv
    let : NeZero (m+m) := ⟨by omega⟩
    have conn : (cycleGraph (m+m)).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨0, fun b => preconnected_cycleGraph 0 b⟩
    have hconn : H.Connected := e.connected_iff.mpr conn
    have criterion (a b) : D a b = (cycleGraph (m+m)).dist (E a) (E b) :=
      (base a b).trans (soltes_iso_distance e hconn (F a) (F b))
    obtain ⟨card, w, tr⟩ := reindexRootedStats E D _ criterion
    simp only [hi, ite_false]
    constructor
    · rw [Fintype.card_fin] at card
      omega
    exact ⟨w.trans (soltes_even_cycle_wiener m hm), tr.trans (soltes_even_cycle_transmission m hm _)⟩

private theorem soltes_leaf_contrib {k n r : ℕ} (j : Fin n) (hj : 0 < j.val)
    (removed : Finset (Fin k)) (p : Fin r) :
    let B := soltesBranchFiber (r := r) j removed
    let C := coordinateEquiv (r := r) j hj removed
    let G := bouquetAfter (r := r) j removed
    let D := fun a b : Option (B (.inr p)) =>
      G.dist (C (rootedSlot (.inr p) a)) (C (rootedSlot (.inr p) b))
    (Fintype.card (B (.inr p)) = 1) ∧
      ((∑ a, ∑ b, D a b) = 2) ∧
      ((∑ a : B (.inr p), D (some a) none) = 1) := by
  classical
  dsimp only
  let B := soltesBranchFiber (r := r) j removed (.inr p)
  let u : B := ()
  let C := coordinateEquiv (r := r) j hj removed
  let G := bouquetAfter (r := r) j removed
  let D := fun a b : Option B =>
    G.dist (C (rootedSlot (.inr p) a)) (C (rootedSlot (.inr p) b))
  have hAdjacent : G.Adj (C none) (C (some ⟨.inr p, u⟩)) := by
    change bouquet.Adj none (some (Sum.inr p))
    exact (fromEdgeSet_adj _).mpr ⟨Or.inr ⟨p, rfl⟩, by simp⟩
  have hForward : D none (some u) = 1 := dist_eq_one_iff_adj.mpr hAdjacent
  have hBack : D (some u) none = 1 := dist_eq_one_iff_adj.mpr hAdjacent.symm
  change Fintype.card B = 1 ∧
    ((∑ a, ∑ b, D a b) = 2) ∧ ((∑ a : B, D (some a) none) = 1)
  have self (a : Option B) : D a a = 0 := dist_self
  have card : Fintype.card B = 1 := @Fintype.card_unique B ⟨⟨u⟩, fun a => by cases a; rfl⟩ _
  have sumUnit (f : B → ℕ) : (∑ a : B, f a) = f u := by
    apply Finset.sum_eq_single u
    · intro a _ ha
      exact (ha (by cases a; rfl)).elim
    · simp
  simp [card, Fintype.sum_option, sumUnit, self, hForward, hBack]

private theorem soltes_sum_by_membership {k : ℕ} (removed : Finset (Fin k))
    (cut intact : ℕ) :
    (∑ i : Fin k, if i ∈ removed then cut else intact) =
      removed.card * cut + (k - removed.card) * intact := by
  classical
  have member : (Finset.univ.filter (· ∈ removed)) = removed := by simp
  have partition := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ removed)
  rw [member, Finset.card_univ, Fintype.card_fin] at partition
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, member]
  simp only [nsmul_eq_mul]
  have count : (Finset.univ.filter (fun i : Fin k => i ∉ removed)).card = k - removed.card := by
    change removed.card + (Finset.univ.filter (fun i : Fin k => i ∉ removed)).card = k at partition
    omega
  rw [count]
  rfl

-- Count intact cycles, cut cycles, and pendant leaves.
private def soltesDoubledFormula (m b k r removed : ℕ) : ℕ :=
  let n := m + m
  let cutSize := n - 2
  let intactSize := n - 1
  let rank := n - (b + 1)
  let N := removed * cutSize + (k - removed) * intactSize + r
  let cutTransmission := (rank + 1).choose 2 + (n - 1 - rank).choose 2
  let cutTerm := 2 * n.choose 3 + 2 * (N - cutSize) * cutTransmission
  let intactTerm := n * (m*m) + 2 * (N - intactSize) * (m*m)
  removed * cutTerm + (k - removed) * intactTerm + r * (2 + 2 * (N - 1))

private theorem soltes_doubled_formula {k m r : ℕ} (hm : 0 < m)
    (j : Fin (m+m)) (hj : 0 < j.val) (removed : Finset (Fin k)) :
    doubledWiener (bouquetAfter (r := r) j removed) =
      soltesDoubledFormula m j.val k r removed.card := by
  classical
  let n := m + m
  let B := soltesBranchFiber (r := r) j removed
  let C := coordinateEquiv (r := r) j hj removed
  let G := bouquetAfter (r := r) j removed
  let size (b : Fin k ⊕ Fin r) := Fintype.card (B b)
  let W (b : Fin k ⊕ Fin r) :=
    ∑ a : Option (B b), ∑ c : Option (B b),
      G.dist (C (rootedSlot b a)) (C (rootedSlot b c))
  let T (b : Fin k ⊕ Fin r) := ∑ i : B b, G.dist (C (some ⟨b,i⟩)) (C none)
  let N := removed.card * (n - 2) + (k - removed.card) * (n - 1) + r
  let rank := n - (j.val + 1)
  have rootRank :
      (deletedCycleRank j ⟨branchZero (Nat.zero_lt_of_lt j.isLt), Nat.ne_of_lt hj⟩).val = rank := by
    simp [deletedCycleRank, branchZero, rank, n]
  have cycle (i : Fin k) :
      (size (.inl i) = if i ∈ removed then n-2 else n-1) ∧
      (W (.inl i) = if i ∈ removed then 2 * n.choose 3 else n*(m*m)) ∧
      (T (.inl i) = if i ∈ removed then (rank+1).choose 2 + (n-1-rank).choose 2 else m*m) := by
    have q := soltes_cycle_contrib (r := r) hm j hj removed i
    dsimp only at q
    rw [rootRank] at q
    exact q
  have leaf (p : Fin r) : size (.inr p) = 1 ∧ W (.inr p) = 2 ∧ T (.inr p) = 1 :=
    soltes_leaf_contrib j hj removed p
  have hN : (∑ b, size b) = N := by
    rw [Fintype.sum_sum_type]
    simp only [(cycle _).1, (leaf _).1, soltes_sum_by_membership, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, N]
    rfl
  calc
    doubledWiener G = ∑ b, (W b + 2 * ((∑ a, size a) - size b) * T b) :=
      soltes_bouquet_rooted_split j hj removed
    _ = soltesDoubledFormula m j.val k r removed.card := by
      rw [hN, Fintype.sum_sum_type]
      simp only [(cycle _).1, (cycle _).2.1, (cycle _).2.2, (leaf _).1, (leaf _).2.1,
        (leaf _).2.2, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      let cutTerm := 2 * n.choose 3 + 2 * (N - (n-2)) *
        ((rank+1).choose 2 + (n-1-rank).choose 2)
      let intactTerm := n*(m*m) + 2 * (N - (n-1)) * (m*m)
      have point (i : Fin k) :
          (if i ∈ removed then 2 * n.choose 3 else n*(m*m)) +
            2 * (N - (if i ∈ removed then n-2 else n-1)) *
              (if i ∈ removed then (rank+1).choose 2 + (n-1-rank).choose 2 else m*m) =
          if i ∈ removed then cutTerm else intactTerm := by
        by_cases hi : i ∈ removed <;> simp [hi, cutTerm, intactTerm]
      simp_rw [point]
      rw [soltes_sum_by_membership]
      rfl

private theorem soltes_empty_deletion {k n r : ℕ} (j : Fin n) (hj : 0 < j.val) :
    doubledWiener (bouquetAfter (k := k) (r := r) j ∅) =
      doubledWiener (bouquet (k := k) (n := n) (r := r)) := by
  classical
  let G := bouquetAfter (k := k) (r := r) j ∅
  let H := bouquet (k := k) (n := n) (r := r)
  let e : G ≃g H := by
    refine ⟨Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, ?_⟩, fun {_ _} => Iff.rfl⟩
    intro v
    exact ⟨⟨v, by simp [bouquetRemoved]⟩, rfl⟩
  unfold doubledWiener
  apply Fintype.sum_equiv e.toEquiv
  intro a
  apply Fintype.sum_equiv e.toEquiv
  intro b
  exact soltes_iso_distance e (soltes_bouquet_after_connected j hj ∅) a b

private def soltesWienerTable : List ℕ :=
  [5424, 10996440, 709866720, 13101769824, 124200686400, 776423164824, 3648128058960]

private theorem soltes_table_bounds (first : Fin 7) :
    0 < soltesGeneratedB (first.val + 1) ∧
      soltesGeneratedB (first.val + 1) < soltesGeneratedN (first.val + 1) := by
  fin_cases first <;> decide

-- The arithmetic depends only on the number of deleted vertices.
private theorem soltes_table_finite (first : Fin 7) :
    let t := first.val + 1
    ∀ removed : Fin (soltesGeneratedK t + 1),
      soltesDoubledFormula (9*t^2) (soltesGeneratedB t)
        (soltesGeneratedK t) (soltesGeneratedR t) removed.val =
        2 * soltesWienerTable.getD first.val 0 := by
  simp only [soltesDoubledFormula, Nat.choose_eq_descFactorial_div_factorial]
  fin_cases first <;> decide

theorem wishpool_solution : wishpool_target_prop := by
  intro first
  dsimp only
  let t := first.val + 1
  let m := 9 * t^2
  have nEq : soltesGeneratedN t = m+m := by unfold soltesGeneratedN m; ring
  have hm : 0 < m := by positivity
  obtain ⟨hb, hbn⟩ := soltes_table_bounds first
  let b : Fin (soltesGeneratedN t) := ⟨soltesGeneratedB t, hbn⟩
  have H (removed : Finset (Fin (soltesGeneratedK t))) :
      doubledWiener (bouquetAfter (r := soltesGeneratedR t) b removed) =
        2 * soltesWienerTable.getD first.val 0 := by
    have card : removed.card < soltesGeneratedK t + 1 := by
      simpa [Nat.lt_succ_iff] using (Finset.card_le_univ removed)
    refine Eq.trans ?_ (soltes_table_finite first ⟨removed.card, card⟩)
    change doubledWiener (bouquetAfter (r := soltesGeneratedR t)
      (⟨soltesGeneratedB t, hbn⟩ : Fin (soltesGeneratedN t)) removed) = _
    generalize soltesGeneratedN t = n at hbn nEq ⊢
    subst n
    exact soltes_doubled_formula hm _ hb removed
  refine ⟨?_, b, rfl, fun removed => ⟨soltes_bouquet_after_connected b hb removed, H removed⟩⟩
  exact (soltes_empty_deletion b hb).symm.trans (H ∅)
