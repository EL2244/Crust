import EvidenceRootTrie
import FingerprintDoomStep
/-! Closed instances: evidence trees, and a toy with three levels of late fingerprints. -/
open Finset Polynomial Fintype

namespace InheritedNames.NameRangeEvidence
variable {ρ : Type*} (Hl : ℕ → ℕ → List ℕ → ρ) (Hf : ℕ → ℕ → ℕ → ρ → ρ → ρ)

/-- Five values at capacity 2: two inner nodes and three leaves. -/
theorem small_tree : Acc [5, 2, 7, 12, 4] 2 Hl Hf 0 0 5
    (Hf 0 0 5 (Hf 1 0 3 (Hl 2 0 [12, 4]) (Hl 2 2 [2])) (Hl 1 1 [5, 7])) 2 :=
  Acc.split_node (d := 0) (b := 0) (m0 := 3) (m1 := 2) (h0 := 2) (h1 := 1)
    (Acc.split_node (d := 1) (b := 0) (m0 := 2) (m1 := 1) (h0 := 2) (h1 := 2)
      (.leaf 2 0 (by decide)) (.leaf 2 2 (by decide)) (by decide))
    (.leaf 1 1 (by decide)) (by decide)

/-- Twice as many values as the capacity 2^13 have a tree. -/
theorem page_tree : ∃ r h, Acc (List.range (2 ^ 14)) (2 ^ 13) Hl Hf 0 0 (2 ^ 14) r h := by
  obtain ⟨r, ⟨m, h, a⟩, u⟩ := canonical_evidence_root (S := List.range (2 ^ 14)) (cap := 2 ^ 13) (Hl := Hl) (Hf := Hf)
    List.nodup_range (fun x hx => (List.mem_range.1 hx).trans (Nat.pow_lt_pow_right (by omega) (by omega))) 13 (by omega) le_rfl
  have e := (u m r h a).2.1
  rw [List.length_range] at e
  subst e; exact ⟨r, h, a⟩

/-- Three copies of 5 at capacity 2: the prefix 0 has a tree, the empty leaf, and the root has none. -/
theorem repeat_tree : Acc (List.replicate 3 5) 2 Hl Hf 1 0 0 (Hl 1 0 []) 1 ∧
    ∀ m r h, ¬ Acc (List.replicate 3 5) 2 Hl Hf 0 0 m r h :=
  ⟨.leaf 1 0 (by decide), fun _ _ _ a => evidence_repeat_needed 5 a rfl⟩
end InheritedNames.NameRangeEvidence

namespace InheritedNames.LateFingerprints.Toy
instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩
/-- two component fields of size 257 -/
abbrev K := Bool → ZMod 257
/-- K[X]/(X^4 - 1) -/
abbrev R := Rq 4 (1 : K)
noncomputable abbrev x : R := AdjoinRoot.root _
/-- the constant challenges -/
noncomputable def Cr : Finset K := constCh Bool (ZMod 257)
theorem card_Cr : #Cr = 257 := by
  letI := Classical.decEq K
  exact (card_image_of_injective _ fun a b h => congrFun h true).trans (card_univ.trans (ZMod.card 257))
theorem unit_Cr : UnitDiff Cr :=
  (fold_level_instance (σ := Bool) (F := ZMod 257) (ι := Unit) (κ := Unit) (μ := Unit) (μ0 := Unit) 1 one_pos 0 0 0 0 0 0).1
theorem add_Cr {a b : K} (ha : a ∈ Cr) (hb : b ∈ Cr) : a + b ∈ Cr := by
  obtain ⟨u, rfl⟩ := (mem_constCh a).1 ha
  obtain ⟨v, rfl⟩ := (mem_constCh b).1 hb
  exact (mem_constCh _).2 ⟨u + v, rfl⟩
attribute [irreducible] Cr
theorem monic : (X ^ 4 - C (1 : K)).Monic := monic_X_pow_sub_C _ (by norm_num)
theorem inv : x ^ 3 * x = 1 := by rw [← pow_succ, root_pow, map_one]

noncomputable def UP : (Fin 2 → R) →ₗ[K] (Fin 1 → K[X]) := upC 4 1 monic fun _ => (0 : Fin 2)
/-- the vectors (1, 1) and (X², X²) -/
noncomputable def s (i : Fin 2) : Fin 2 → R := fun _ => x ^ (2 * i.1)
noncomputable def U (i : Fin 2) : Fin 1 → K[X] := UP ((x ^ 3) ^ i.1 • s i)
/-- the range test, on S alone: degree below 2, with coefficients among the challenges -/
def Low (S : Fin 2 → R) : Prop := ∀ j, ∃ a ∈ Cr, ∃ b ∈ Cr, S j = a • (1 : R) + b • x

/-- a level with any matrix, the shifts 0 and 1, and the range test Low -/
noncomputable def level (A : Matrix (Fin 1) (Fin 2) R) : Level 4 (1 : K) (Fin 2) (Fin 1) (Fin 2) :=
  { mkLevel A s U fun i p => by simp [U, UP, upC_apply] with
    c := fun i => i.1, hc := fun i => by omega, inRange := fun S _ => Low S }

theorem fold_low (r) (hr : r ∈ piFinset fun _ : Fin 2 => Cr) : Low (fold 4 1 (x ^ 3) r (fun i => i.1) s) := fun j =>
  ⟨r 0, mem_piFinset.1 hr 0, r 1, mem_piFinset.1 hr 1, by
    have : x ^ 3 * x ^ 2 = x := by rw [pow_two, ← mul_assoc, inv, one_mul]
    simp [fold, s, this]⟩

/-- The range test refuses (X², X²). -/
theorem not_low : ¬ Low (s 1) := fun h => by
  obtain ⟨a, -, b, -, e⟩ := h 0
  have m : (X ^ 2 - (C b * X + C a) : K[X]).Monic := by monicity!
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt monic m.ne_zero ?_ ?_
  · rw [natDegree_X_pow_sub_C]; compute_degree!
  · simp only [s, Fin.val_one, mul_one, Algebra.smul_def, AdjoinRoot.algebraMap_eq] at e
    simp [e, add_comm]

/-- Three levels, any matrices. A false claim passes without a kernel vector with probability at most 27/257, and the true claim can pass for certain. -/
theorem three_levels (A : ℕ → Matrix (Fin 1) (Fin 2) R) {H : Type} (h : H) :
    (∀ P Pl, round Cr (x ^ 3) (level (A 2)) Pl UP (U + 1) h
      (inner Cr (x ^ 3) (fun l => level (A l)) P UP U 2) ≤ 27 / 257) ∧
    ∃ P Pl, 1 ≤ round Cr (x ^ 3) (level (A 2)) Pl UP U h
      (inner Cr (x ^ 3) (fun l => level (A l)) P UP U 2) := by
  have nr : Cr.Nonempty := card_pos.1 (by rw [card_Cr]; norm_num)
  refine ⟨fun P Pl => ?_, ?_⟩
  swap
  · obtain ⟨P, Pl, e⟩ := fold_level_honest Cr (x ^ 3) nr (by norm_num) inv 0 le_rfl 2 (fun l => level (A l)) (level (A 2))
      (fun _ _ => by simp only [zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff, not_not]; exact fold_low)
      (by simp only [zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff, not_not]; exact fold_low)
      UP (fun _ => U) (fun _ _ => rfl) rfl (fun _ _ _ => rfl) UP h
    exact ⟨P, Pl, (le_of_eq (by ring)).trans e⟩
  refine (fold_level_soundness Cr (x ^ 3) (Slots.pi Bool (ZMod 257)) unit_Cr nr (by norm_num) isUnit_one inv 0 le_rfl 2
    (fun l => level (A l)) (level (A 2)) (fun _ _ => ?_) ?_ UP (fun _ => U) (fun _ _ => rfl) rfl (fun _ _ _ => rfl)
    UP (U + 1) ⟨0, fun e => ?_⟩ P Pl h).trans (le_of_eq ?_)
  · simp [level, mkLevel]
  · simp [level, mkLevel]
  · exact one_ne_zero (add_eq_left.1 (show U 0 + 1 = U 0 from e))
  · rw [card_Cr, ZMod.card]; norm_num

/-- the value at X = 1 -/
noncomputable def ev : R →+* K := AdjoinRoot.lift (RingHom.id K) 1 (by simp)
theorem ev_x : ev x = 1 := AdjoinRoot.lift_root _
/-- the value of the first entry at X = 1, times 1 + X² -/
noncomputable def UP' : (Fin 2 → R) →ₗ[K] (Fin 1 → K[X]) where
  toFun S := fun _ => ev (S 0) • (1 + X ^ 2)
  map_add' S T := by funext p; simp only [Pi.add_apply, map_add, add_smul]
  map_smul' c S := by
    funext p
    simp [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ev, AdjoinRoot.lift_of, mul_assoc]
noncomputable def U' : Fin 2 → Fin 1 → K[X] := fun _ _ => 1 + X ^ 2

/-- a level with the matrix (1, X²), no error, and a range test that also asks for E = 0 -/
noncomputable def tight : Level 4 (1 : K) (Fin 2) (Fin 1) (Fin 2) where
  A := !![1, x ^ 2]
  c := fun i => i.1
  s := s
  e := 0
  u := U'
  short := fun _ => True
  inRange := fun S E => Low S ∧ E = 0
  hc := fun i => by omega
  hu := fun _ _ => by unfold U'; compute_degree!
  tree := fun i p => by
    have h4 : x ^ 4 = 1 := by rw [pow_succ, inv]
    fin_cases i <;> simp [U', s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← pow_add, h4, add_comm]

theorem fold_s (r : Fin 2 → K) (j) : fold 4 1 (x ^ 3) r (fun i => i.1) s j = r 0 • (1 : R) + r 1 • x := by
  have : x ^ 3 * x ^ 2 = x := by rw [pow_two, ← mul_assoc, inv, one_mul]
  simp [fold, s, this]
theorem fold_e (r : Fin 2 → K) : fold 4 1 (x ^ 3) r tight.c tight.e = 0 := by simp [fold, tight]

/-- No sent fold that passes this range test gives a kernel vector. -/
theorem no_kernel (r S E) : ¬ Ker (x ^ 3) tight r S E := by
  rintro ⟨⟨hS, rfl⟩, -, hne, hk⟩
  obtain ⟨a, -, b, -, e0⟩ := hS 0
  obtain ⟨a', -, b', -, e1⟩ := hS 1
  rw [fold_e] at hk
  have hk := congrFun hk 0
  simp only [tight, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, fold_s, e0, e1, Pi.zero_apply, sub_zero,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq] at hk
  have z : (C (a - r 0) + C (b - r 1) * X + C (a' - r 0) * X ^ 2 + C (b' - r 1) * X ^ 3 : K[X]) = 0 := by
    by_contra h
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt monic h ?_ ?_
    · rw [natDegree_X_pow_sub_C]; compute_degree!
    · simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_sub]
      linear_combination hk
  have c0 := congrArg (coeff · 0) z
  have c1 := congrArg (coeff · 1) z
  have c2 := congrArg (coeff · 2) z
  have c3 := congrArg (coeff · 3) z
  simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, coeff_zero] at c0 c1 c2 c3
  norm_num [sub_eq_zero] at c0 c1 c2 c3
  refine hne (funext fun j => ?_)
  fin_cases j <;> simp [tight, fold_s, e0, e1, c0, c1, c2, c3]

/-- For every challenge, some vector in range passes the leaf's linear test for the false claim 2U'. -/
theorem false_passes_leaf (r) (hr : r ∈ piFinset fun _ : Fin 2 => Cr) :
    ∃ S, tight.inRange S 0 ∧ UP' S = ∑ i, r i • (U' + U') i := by
  refine ⟨fun _ => (r 0 + r 0) • (1 : R) + (r 1 + r 1) • x, ⟨fun _ => ⟨_, add_Cr (mem_piFinset.1 hr 0) (mem_piFinset.1 hr 0),
    _, add_Cr (mem_piFinset.1 hr 1) (mem_piFinset.1 hr 1), rfl⟩, rfl⟩, funext fun p => ?_⟩
  have e : ∀ a : K, ev (AdjoinRoot.of _ a) = a := fun a => AdjoinRoot.lift_of _
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]
  simp only [UP', U', LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_add, map_mul,
    map_one, ev_x, e]
  ring

/-- Three levels with this test. The false claim 2U' passes with probability at most 27/257, and the true claim can pass for certain. -/
theorem tight_levels {H : Type} (h : H) :
    (∀ P Pl, round Cr (x ^ 3) tight Pl UP' (U' + U') h (inner Cr (x ^ 3) (fun _ => tight) P UP' U' 2) ≤ 27 / 257) ∧
    ∃ P Pl, 1 ≤ round Cr (x ^ 3) tight Pl UP' U' h (inner Cr (x ^ 3) (fun _ => tight) P UP' U' 2) := by
  have nr : Cr.Nonempty := card_pos.1 (by rw [card_Cr]; norm_num)
  have lk : ∀ i, UP' ((x ^ 3) ^ tight.c i • tight.s i) = U' i := fun i => by
    funext p; simp [UP', U', tight, s, ev_x]
  have ok : ∀ r ∈ piFinset fun _ : Fin 2 => Cr, tight.inRange (fold 4 1 (x ^ 3) r tight.c tight.s)
      (fold 4 1 (x ^ 3) r tight.c tight.e) := fun r hr => ⟨fold_low r hr, fold_e r⟩
  refine ⟨fun P Pl => ?_, ?_⟩
  swap
  · obtain ⟨P, Pl, e⟩ := fold_level_honest Cr (x ^ 3) nr (by norm_num) inv 0 le_rfl 2 (fun _ => tight) tight
      (fun _ _ => by simp only [zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff, not_not]; exact ok)
      (by simp only [zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff, not_not]; exact ok)
      UP' (fun _ => U') (fun _ _ => rfl) rfl (fun _ _ => lk) UP' h
    simp only [lk] at e
    exact ⟨P, Pl, (le_of_eq (by ring)).trans e⟩
  refine (fold_level_soundness Cr (x ^ 3) (Slots.pi Bool (ZMod 257)) unit_Cr nr (by norm_num) isUnit_one inv 0 le_rfl 2
    (fun _ => tight) tight (fun _ _ => ?_) ?_ UP' (fun _ => U') (fun _ _ => rfl) rfl (fun _ _ => lk)
    UP' (U' + U') ⟨0, fun e => ?_⟩ P Pl h).trans (le_of_eq ?_)
  · simp [tight]
  · simp [tight]
  · rw [lk] at e
    have := congrArg (coeff · 0) (congrFun (add_eq_left.1 (show U' 0 + U' 0 = U' 0 from e)) 0)
    simp [U'] at this
  · rw [card_Cr, ZMod.card]; norm_num
end InheritedNames.LateFingerprints.Toy
#print axioms InheritedNames.NameRangeEvidence.small_tree
#print axioms InheritedNames.NameRangeEvidence.page_tree
#print axioms InheritedNames.NameRangeEvidence.repeat_tree
#print axioms InheritedNames.LateFingerprints.Toy.not_low
#print axioms InheritedNames.LateFingerprints.Toy.three_levels
#print axioms InheritedNames.LateFingerprints.Toy.no_kernel
#print axioms InheritedNames.LateFingerprints.Toy.false_passes_leaf
#print axioms InheritedNames.LateFingerprints.Toy.tight_levels
