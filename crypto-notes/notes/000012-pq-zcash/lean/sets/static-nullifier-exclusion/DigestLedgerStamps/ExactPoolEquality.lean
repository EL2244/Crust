import LedgerRules.DigestSolvency
/-! Distinct leaves and the exact pool equality on digests of the standard mode, unless there is a collision under one key or a preimage of zero (the simulation trapdoor). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable {C : CEnv} {l : List Qy}
open Classical in
noncomputable def RC (C : CEnv) (l : List Qy) (y : Dg) : Dg :=
  if c : ∃ m, ∃ s, (∀ q ∈ comQ C.G "cm" m s, q ∈ l) ∧ y = Cell.Com C.G "cm" (Cell.H C.G "cm" m) s then ofL (c.choose.drop 2) else Z
open Classical in
noncomputable def TL (C : CEnv) (l : List Qy) (y : Dg) : Dg ⊕ Nat × Nat :=
  if c : ∃ m, ("leaf", m) ∈ l ∧ y = Cell.H C.G "leaf" m then (if (c.choose.getD 4 0).toNat = 0 then .inl (RC C l (ofL c.choose)) else .inr ((c.choose.getD 6 0).toNat, (c.choose.getD 7 0).toNat)) else .inl Z
/-- c has an opening with inputs in l and value at least a -/
def Out (C : CEnv) (l : List Qy) (a : Nat) (c : Dg) : Prop := ∃ v rho rcm pk s, (∀ y ∈ comQ C.G "cm" (cmM v rho rcm pk) s, y ∈ l) ∧ c = Cell.cmOf C.G v rho rcm s pk ∧ a ≤ v.toNat
/-- how a leaf was made: an opened output with amt <= v, or a mint -/
def Made (C : CEnv) (l : List Qy) (y : Dg) : Prop := (∃ c amt, Out C l amt.toNat c ∧ leafQ c 0 amt 0 0 ∈ l ∧ y = ev C.G (leafQ c 0 amt 0 0)) ∨ ∃ c mu t j, leafQ c 1 mu t j ∈ l ∧ y = ev C.G (leafQ c 1 mu t j)
theorem sum_split (V : Dg → Nat) (U : Dg → Bool) : ∀ L : List Dg, (L.map V).sum = ((L.filter U).map V).sum + ((L.filter fun y => !U y).map V).sum
  | [] => rfl
  | x :: L => by have := sum_split V U L; cases h : U x <;> simp [List.filter_cons, h] at this ⊢ <;> omega
theorem step_out {g id V x a nf cm A s s'} (S : Cell.Step (C.par g id) V x a nf cm A s s') (q : ∀ y ∈ actQ (C.par g id) nf A, y ∈ l) {n} (h : n ≤ A.v'.toNat) : Out C l n cm := by
  simp only [actQ, List.forall_mem_append] at q
  exact ⟨_, nf, _, _, _, comQ_par C g id ▸ q.1.2, by rw [S.O.1, Cell.cmOf, Com_par, H_par]; rfl, h⟩
theorem mint_made {t} : ∀ j (m : List (Nat × Dg)), (∀ y ∈ mintQ t j m, y ∈ l) → ∀ y ∈ mintQ t j m, Made C l (ev C.G y)
  | _, [], _ => by simp [mintQ]
  | j, (mu, c) :: m, q => by
    simp only [mintQ, List.forall_mem_cons] at q ⊢
    exact ⟨.inr ⟨_, _, _, _, q.1, rfl⟩, mint_made _ m q.2⟩
section
variable (J : Inj C.G l)
include J
theorem RC_cm {g i v a b s c} (m : ∀ y ∈ comQ (C.par g i) "cm" (cmM v a b c) s, y ∈ l) : RC C l (Cell.cmOf (C.par g i) v a b s c) = a := by
  have k : ∃ m, ∃ t, (∀ q ∈ comQ C.G "cm" m t, q ∈ l) ∧ Cell.cmOf (C.par g i) v a b s c = Cell.Com C.G "cm" (Cell.H C.G "cm" m) t :=
    ⟨cmM v a b c, s, comQ_par C g i ▸ m, by rw [Cell.cmOf, Com_par, H_par]; rfl⟩
  obtain ⟨t, p, e⟩ := k.choose_spec
  rw [RC, dif_pos k, ← com2 J m p e]; rfl
theorem TL_leaf {c a b u v} (m : leafQ c a b u v ∈ l) : TL C l (ev C.G (leafQ c a b u v)) = if a.toNat = 0 then .inl (RC C l c) else .inr (u.toNat, v.toNat) := by
  have k : ∃ m, ("leaf", m) ∈ l ∧ ev C.G (leafQ c a b u v) = Cell.H C.G "leaf" m := ⟨_, m, rfl⟩
  rw [TL, dif_pos k, ← J.inj m k.choose_spec.1 k.choose_spec.2]; rfl
theorem step_rho {g id V x a nf cm A s s'} (S : Cell.Step (C.par g id) V x a nf cm A s s') (q : ∀ y ∈ actQ (C.par g id) nf A, y ∈ l) : RC C l cm = nf := by
  simp only [actQ, List.forall_mem_append] at q; rw [S.O.1, RC_cm J q.1.2]
theorem cells_rho (ok : C.ok) {t : CTx} {k : Dg × Nat} : ∀ i cs, t.Cells C k i cs → (∀ y ∈ t.cellsQ C k i cs, y ∈ l) →
    (cs.flatMap fun c => [c.cm0, c.cm1]).map (RC C l) = (cs.flatMap fun c => [c.nf0, c.nf1]) ∧ (∀ x ∈ cs.flatMap fun c => [c.cm0, c.cm1], Out C l 0 x) ∧
    ∀ c ∈ cs.head?, i = 0 → Out C l (n64 (t.phi C k.2)).toNat c.cm0
  | _, [], _, _ => by simp
  | i, c :: cs, ⟨⟨a1, a2, a3⟩, b, c'⟩, q => by
    simp only [CTx.cellsQ, cellQ, List.forall_mem_append, List.forall_mem_cons] at q
    obtain ⟨⟨⟨q1, q2, q3, -⟩, ⟨⟨q4, q6⟩, q7⟩, q8⟩, q5⟩ := q
    have R := acc_rel' J ok a2 a3 q1 q2 q3
    obtain ⟨i1, i2, -⟩ := cells_rho ok (i + 1) cs c' q5
    simp only [List.forall_mem_cons, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, i1]
    refine ⟨congr (congrArg _ (step_rho J R.act0 q4)) (congrArg (· :: _) (step_rho J R.act1 q6)), ⟨step_out R.act0 q4 (Nat.zero_le _), step_out R.act1 q6 (Nat.zero_le _), i2⟩, ?_⟩
    rintro _ ⟨⟩ rfl
    have fee := R.act0.A1.2.2.2.2 rfl
    exact step_out R.act0 q4 (Nat.le_trans fee.1 fee.2)
theorem out_tag {phi} : ∀ N : List Dg, (∀ y ∈ outQ phi N, y ∈ l) → ((outQ phi N).map (ev C.G)).map (TL C l) = (N.map (RC C l)).map .inl
  | [], _ => rfl
  | c :: N, q => by
    simp only [outQ, List.forall_mem_cons, List.forall_mem_map] at q
    simp only [outQ, List.map_cons, List.map_map, Function.comp_def]
    exact congr (congrArg _ (TL_leaf J q.1)) (List.map_congr_left fun y m => TL_leaf J (q.2 y m))
theorem mint_tag {t} (ht : t < 2 ^ 64) : ∀ j (m : List (Nat × Dg)), j + m.length ≤ 16 → (∀ y ∈ mintQ t j m, y ∈ l) →
    ((mintQ t j m).map (ev C.G)).map (TL C l) = (List.range' j m.length).map fun i => .inr (t, i)
  | _, [], _, _ => rfl
  | j, (mu, c) :: m, b, q => by
    simp only [mintQ, List.forall_mem_cons, List.length_cons] at q b
    simp only [mintQ, List.map_cons, List.length_cons, List.range'_succ, mint_tag ht _ m (by omega) q.2, TL_leaf J q.1]
    rw [nn ht, nn (k := j) (by omega)]; rfl
theorem tags (ok : C.ok) {s l'} (r : CReach C s l') (q : ∀ y ∈ l', y ∈ l) : (s.leaves.map (TL C l)).Nodup ∧
    (∀ x, .inl x ∈ s.leaves.map (TL C l) → x ∈ s.filed) ∧ (∀ t j, .inr (t, j) ∈ s.leaves.map (TL C l) → t < s.ctx.length) ∧ ∀ y ∈ s.leaves, Made C l y := by
  induction r with
  | init => simp
  | @step s _ e _ c f ih =>
    rw [List.forall_mem_append] at q
    obtain ⟨i1, i2, i3, i4⟩ := ih q.1
    have q := q.2
    cases e with
    | openOnly => exact ⟨i1, i2, i3, i4⟩
    | close m x lay b cl =>
      simp only [evQ, List.forall_mem_cons, List.forall_mem_append] at q
      have e := mint_tag J c.1 0 m (by have := c.2.1; omega) q.2.1
      simp only [capply, CLed.mints, List.map_append, e, List.length_append, List.length_singleton]
      refine ⟨List.nodup_append.2 ⟨i1, List.pairwise_map.2 ((List.nodup_range' 1).imp fun ne z => ne (by cases z; rfl)), fun a p b n z => ?_⟩, fun x p => ?_, fun t j p => ?_,
        List.forall_mem_append.2 ⟨i4, List.forall_mem_map.2 (mint_made _ _ q.2.1)⟩⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 n; subst z; exact Nat.lt_irrefl _ (i3 _ _ p)
      · rcases List.mem_append.1 p with p | p
        · exact i2 x p
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z
      · rcases List.mem_append.1 p with p | p
        · have := i3 t j p; omega
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z; omega
    | tx t =>
      simp only [evQ, List.forall_mem_append] at q
      obtain ⟨r1, r2, r3⟩ := cells_rho J ok 0 _ c.2.2.2.2.2 q.1
      have e := out_tag J _ q.2
      rw [show t.cms.map (RC C l) = t.nfs from r1] at e
      simp only [capply, List.map_append, e]
      refine ⟨List.nodup_append.2 ⟨i1, List.pairwise_map.2 (f.1.imp fun ne z => ne (by cases z; rfl)), fun a p b n z => ?_⟩, fun x p => ?_, fun t j p => ?_,
        List.forall_mem_append.2 ⟨i4, List.forall_mem_map.2 ?_⟩⟩
      · obtain ⟨i, m, rfl⟩ := List.mem_map.1 n; subst z; exact (f.2 i m).2 (i2 _ p)
      · rcases List.mem_append.1 p with p | p
        · exact List.mem_append_left _ (i2 x p)
        · obtain ⟨i, m, z⟩ := List.mem_map.1 p; cases z; exact List.mem_append_right _ m
      · rcases List.mem_append.1 p with p | p
        · exact i3 t j p
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z
      · obtain ⟨c0, cs, ec⟩ := List.exists_cons_of_ne_nil c.1
        have r3 := r3 c0 (by rw [ec]; rfl) rfl
        obtain ⟨N, eN⟩ : ∃ N, t.cms = c0.cm0 :: N := ⟨_, by rw [CTx.cms, ec]; rfl⟩
        rw [show (t.cells.flatMap fun c => [c.cm0, c.cm1]) = t.cms from rfl] at r2
        have oq := q.2
        rw [eN] at oq r2 ⊢
        simp only [outQ, List.forall_mem_cons, List.forall_mem_map] at oq r2 ⊢
        exact ⟨.inl ⟨_, _, r3, oq.1, rfl⟩, fun y m => .inl ⟨_, 0, r2.2 y m, oq.2 y m, rfl⟩⟩
omit J in
structure Exact (C : CEnv) (s : CLed) (l : List Qy) : Prop where
  /-- leaves are distinct -/
  nb : s.leaves.Nodup
  made : ∀ y ∈ s.leaves, Made C l y
  /-- V is the value given at creation (and the val of every opening), U says that no opening has a filed nf -/
  pool : ∃ (V : Dg → Nat) (U : Dg → Bool), s.pool = (((s.leaves.filter U).map V).sum : Nat) ∧
    (∀ v a b c m amt, (∀ y ∈ comQ C.G "cm" (cmM v a b c) m, y ∈ l) → leafQ (Cell.cmOf C.G v a b m c) 0 amt 0 0 ∈ l → V (ev C.G (leafQ (Cell.cmOf C.G v a b m c) 0 amt 0 0)) = v.toNat - amt.toNat) ∧
    (∀ c mu t j, leafQ c 1 mu t j ∈ l → V (ev C.G (leafQ c 1 mu t j)) = mu.toNat) ∧
    (∀ o : Op, Opens C l o.1 o.2 → V (lamO C o) = o.2.val) ∧
    (∀ y, U y = false ↔ ∃ o : Op, Opens C l o.1 o.2 ∧ lamO C o = y ∧ nfO C o ∈ s.filed) ∧
    ∀ o : Op, Opens C l o.1 o.2 → (U (lamO C o) = true ↔ nfO C o ∉ s.filed)
theorem exact' (ok : C.ok) {s l'} (r : CReach C s l') (q : ∀ y ∈ l', y ∈ l) : Exact C s l := by
  obtain ⟨t1, -, -, t4⟩ := tags J ok r q
  have nb : s.leaves.Nodup := (List.pairwise_map.1 t1).imp fun ne e => ne (congrArg _ e)
  have I := di_reach J ok r q
  generalize s.acts = ops at I
  have nf : (ops.map (nfO C)).Nodup := I.filed ▸ filed_nodup r
  have nl : (ops.map (lamO C)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at nf ⊢
    exact nf.imp_of_mem fun a b ne e => ne ((nullifier_names_leaf J (I.src _ a).1 (I.src _ b).1).1 e)
  have iff : ∀ o : Op, Opens C l o.1 o.2 → (lamO C o ∈ ops.map (lamO C) ↔ nfO C o ∈ s.filed) := fun o h => by
    rw [← I.filed]; simp only [List.mem_map]
    exact ⟨fun ⟨a, m, e⟩ => ⟨a, m, (nullifier_names_leaf J (I.src _ m).1 h).1 e⟩, fun ⟨a, m, e⟩ => ⟨a, m, (nullifier_names_leaf J (I.src _ m).1 h).2 e⟩⟩
  refine ⟨nb, t4, VL C l, fun y => decide (y ∉ ops.map (lamO C)), ?_, fun v a b c m amt p q => ?_, fun c mu t j q => VL_leaf J q, fun o h => VL_open J h, fun y => ?_, fun o h => ?_⟩
  · have a := sum_split (VL C l) (fun y => decide (y ∉ ops.map (lamO C))) s.leaves
    have b := sum_le (VL C l) (s.leaves.filter fun y => !decide (y ∉ ops.map (lamO C))) (ops.map (lamO C)) (nb.filter _) fun x m => .inr (by simpa only [decide_not, Bool.not_not, decide_eq_true_eq] using (List.mem_filter.1 m).2)
    have c := sum_le (VL C l) (ops.map (lamO C)) (s.leaves.filter fun y => !decide (y ∉ ops.map (lamO C))) nl (List.forall_mem_map.2 fun o m =>
      (I.src o m).2.imp (fun z => (VL_open J (I.src o m).1).trans z) fun z => List.mem_filter.2 ⟨z, by simp only [decide_not, Bool.not_not, decide_eq_true_eq]; exact List.mem_map_of_mem m⟩)
    have d : (ops.map (lamO C)).map (VL C l) = ops.map (·.2.val) := by rw [List.map_map]; exact List.map_congr_left fun o m => VL_open J (I.src o m).1
    rw [d] at b c
    have p := I.pool; omega
  · rw [VL_leaf J q, if_pos (by decide)]; exact congrArg (· - _) (VC_cm (g := 0) (i := 0) J p)
  · simp only [decide_eq_false_iff_not, Decidable.not_not]
    refine ⟨fun m => ?_, fun ⟨o, h, e, m⟩ => e ▸ (iff o h).2 m⟩
    obtain ⟨o, a, rfl⟩ := List.mem_map.1 m
    exact ⟨o, (I.src o a).1, rfl, (iff o (I.src o a).1).1 m⟩
  · rw [decide_eq_true_eq, iff o h]
end
theorem exact_cr (ok : C.ok) {s} (r : CReach C s l) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨ Exact C s (l ++ x) := by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have w := List.forall_mem_append.2 ⟨short_reach r, wx⟩
  have J : Inj C.G (l ++ x) := ⟨fun m m' e => Decidable.byContradiction fun ne => a ⟨_, _, _, m, m', w _ m, w _ m', ne, e⟩, fun m e => b ⟨_, m, e⟩⟩
  exact exact' J ok r fun _ m => List.mem_append_left _ m
end Link
#print axioms Link.exact_cr
