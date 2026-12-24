import Aggregate.Outer.Statement.Fold
open Compressed

open Polynomial

namespace Aggregate.Iop

variable {E : Type} [Field E] {T nz : ℕ}

noncomputable def ev2 (Φ : MvPolynomial (Fin 2) E) (zy : E × E) : E :=
  MvPolynomial.eval ![zy.1, zy.2] Φ

theorem ncard_zero_pairs [Fintype E] (Φ : MvPolynomial (Fin 2) E) (hΦ : Φ ≠ 0) :
    Set.ncard {zy : E × E | ev2 Φ zy = 0} ≤ Φ.totalDegree * Fintype.card E := by
  classical
  have h := MvPolynomial.schwartz_zippel_totalDegree hΦ (Finset.univ : Finset E)
  set Z := (Fintype.piFinset fun _ : Fin 2 => (Finset.univ : Finset E)).filter
    (fun f => MvPolynomial.eval f Φ = 0) with hZ
  have hq : (0 : ℚ≥0) < (Fintype.card E : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  have h1 : Z.card ≤ Φ.totalDegree * Fintype.card E := by
    rw [Finset.card_univ, div_le_div_iff₀ (by positivity) hq] at h
    have h2 : (Z.card : ℚ≥0) * Fintype.card E ≤
        ((Φ.totalDegree : ℚ≥0) * Fintype.card E) * Fintype.card E := by
      calc (Z.card : ℚ≥0) * Fintype.card E ≤ Φ.totalDegree * (Fintype.card E : ℚ≥0) ^ 2 := h
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_right h2 hq
  calc Set.ncard {zy : E × E | ev2 Φ zy = 0} ≤ (Z : Set (Fin 2 → E)).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun zy => ![zy.1, zy.2]) ?_ ?_ (Set.toFinite _)
        · intro zy hzy
          simp only [hZ, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true,
            true_and, Set.mem_ofPred_eq]
          exact hzy
        · intro a _ b _ hab
          have h0 := congrFun hab 0
          have h1 := congrFun hab 1
          exact Prod.ext (by simpa using h0) (by simpa using h1)
    _ = Z.card := Set.ncard_coe_finset Z
    _ ≤ _ := h1

theorem ncard_forall_mem {Ω : Type} [Fintype Ω] (Z : Set Ω) (S : Finset (Fin nz)) :
    Set.ncard {pt : Fin nz → Ω | ∀ s ∈ S, pt s ∈ Z} =
      Z.ncard ^ S.card * Fintype.card Ω ^ (nz - S.card) := by
  classical
  have hset : {pt : Fin nz → Ω | ∀ s ∈ S, pt s ∈ Z} =
      (Fintype.piFinset fun s : Fin nz => if s ∈ S then Z.toFinset else Finset.univ :
        Finset (Fin nz → Ω)) := by
    ext pt
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset]
    constructor
    · intro h s
      by_cases hs : s ∈ S
      · simpa [hs] using h s hs
      · simp [hs]
    · intro h s hs
      simpa [hs] using h s
  rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset]
  have hc : ∀ s : Fin nz, (if s ∈ S then Z.toFinset else Finset.univ).card =
      if s ∈ S then Z.ncard else Fintype.card Ω := by
    intro s
    by_cases hs : s ∈ S
    · simp [hs, Set.ncard_eq_toFinset_card']
    · simp [hs]
  simp only [hc]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun s : Fin nz => s ∈ S) = S := by ext s; simp
  have h2 : (Finset.univ.filter fun s : Fin nz => ¬ s ∈ S) = Sᶜ := by ext s; simp
  rw [h1, h2, Finset.card_compl, Fintype.card_fin]

noncomputable def sumPoly (P : Fin T → E[X]) : MvPolynomial (Fin 2) E :=
  ∑ t : Fin T, MvPolynomial.X 1 ^ (t : ℕ) * aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) E) (P t)

theorem ev2_sumPoly (P : Fin T → E[X]) (zy : E × E) : ev2 (sumPoly P) zy = sumAt zy P := by
  have key : ∀ p : E[X], MvPolynomial.eval ![zy.1, zy.2]
      (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) E) p) = p.eval zy.1 := by
    intro p
    have h := aeval_algHom_apply (MvPolynomial.aeval ![zy.1, zy.2] : MvPolynomial (Fin 2) E →ₐ[E] E)
      (MvPolynomial.X 0) p
    rw [MvPolynomial.aeval_X] at h
    rw [← MvPolynomial.coe_aeval_eq_eval]
    simpa [coe_aeval_eq_eval] using h.symm
  unfold ev2 sumPoly sumAt
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_pow, MvPolynomial.eval_X, key]
  simp

theorem sumPoly_ne_zero {P : Fin T → E[X]} (hP : P ≠ 0) : sumPoly P ≠ 0 := by
  intro h0
  apply hP
  funext t0
  let φ : MvPolynomial (Fin 2) E →ₐ[E] E[X][X] := MvPolynomial.aeval ![C X, X]
  have key : ∀ p : E[X], φ (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) E) p) = C p := by
    intro p
    rw [← aeval_algHom_apply φ]
    have h1 : φ (MvPolynomial.X 0) = (CAlgHom : E[X] →ₐ[E] E[X][X]) X := by simp [φ]
    rw [h1, aeval_algHom_apply, aeval_X_left_apply]
    rfl
  have h1 : φ (sumPoly P) = ∑ t : Fin T, C (P t) * X ^ (t : ℕ) := by
    unfold sumPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, key, mul_comm]
    simp [φ]
  rw [h0, map_zero] at h1
  have h2 := congrArg (fun p : E[X][X] => p.coeff (t0 : ℕ)) h1
  simp only [coeff_zero, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] at h2
  rw [Finset.sum_ite_eq] at h2
  simpa using h2.symm

theorem totalDegree_sumPoly_le {d : ℕ} {P : Fin T → E[X]} (hd : ∀ t, (P t).natDegree ≤ d) :
    (sumPoly P).totalDegree ≤ d + T - 1 := by
  have key : ∀ p : E[X], (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) E) p).totalDegree ≤
      p.natDegree := by
    intro p
    rw [aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  unfold sumPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun t _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  have h1 := (key (P t)).trans (hd t)
  have h2 := t.isLt
  omega

theorem ncard_sumAt_zero [Fintype E] {d : ℕ} {P : Fin T → E[X]} (hP : P ≠ 0)
    (hd : ∀ t, (P t).natDegree ≤ d) :
    Set.ncard {zy : E × E | sumAt zy P = 0} ≤ (d + T - 1) * Fintype.card E := by
  have h := ncard_zero_pairs (sumPoly P) (sumPoly_ne_zero hP)
  simp only [ev2_sumPoly] at h
  exact h.trans (Nat.mul_le_mul_right _ (totalDegree_sumPoly_le hd))

theorem ncard_sumAt_vanish_on [Fintype E] {d : ℕ} {P : Fin T → E[X]} (hP : P ≠ 0)
    (hd : ∀ t, (P t).natDegree ≤ d) (S : Finset (Fin nz)) :
    Set.ncard {pt : Fin nz → E × E | ∀ s ∈ S, sumAt (pt s) P = 0} ≤
      ((d + T - 1) * Fintype.card E) ^ S.card * (Fintype.card E ^ 2) ^ (nz - S.card) := by
  have h := ncard_forall_mem (nz := nz) {zy : E × E | sumAt zy P = 0} S
  simp only [Set.mem_ofPred_eq] at h
  rw [h, Fintype.card_prod, ← sq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ncard_sumAt_zero hP hd) _)

theorem sumAt_sub (zy : E × E) (P Q : Fin T → E[X]) :
    sumAt zy (fun t => P t - Q t) = sumAt zy P - sumAt zy Q := by
  simp only [sumAt, eval_sub, mul_sub, Finset.sum_sub_distrib]

section Chance

variable {Ω : Type} [Fintype Ω]

theorem chance_nonneg (A : Set Ω) : 0 ≤ chance A := by
  unfold chance; positivity

theorem chance_mono {A B : Set Ω} (h : A ⊆ B) : chance A ≤ chance B := by
  unfold chance
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard h (Set.toFinite _))
    (by positivity)

theorem chance_empty : chance (∅ : Set Ω) = 0 := by simp [chance]

theorem chance_union_le (A B : Set Ω) : chance (A ∪ B) ≤ chance A + chance B := by
  unfold chance
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le A B) (by positivity)

theorem chance_biUnion_le {ι : Type*} (I : Finset ι) (A : ι → Set Ω) :
    chance (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, chance (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [chance_empty]
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (chance_union_le _ _).trans (add_le_add le_rfl ih)

theorem chance_le_card_mul {ι : Type*} (I : Finset ι) (A : ι → Set Ω) {B : Set Ω} {p : ℚ}
    (hB : ∀ ω ∈ B, ∃ i ∈ I, ω ∈ A i) (hp : ∀ i ∈ I, chance (A i) ≤ p) :
    chance B ≤ I.card * p := by
  calc chance B ≤ chance (⋃ i ∈ I, A i) := chance_mono fun ω hω => by
        obtain ⟨i, hi, h⟩ := hB ω hω
        exact Set.mem_biUnion hi h
    _ ≤ ∑ i ∈ I, chance (A i) := chance_biUnion_le I A
    _ ≤ I.card • p := Finset.sum_le_card_nsmul _ _ _ hp
    _ = I.card * p := nsmul_eq_mul _ _

theorem chance_forall_mem [Nonempty Ω] (Z : Set Ω) (S : Finset (Fin nz)) :
    chance {pt : Fin nz → Ω | ∀ s ∈ S, pt s ∈ Z} = chance Z ^ S.card := by
  have hS : S.card ≤ nz := by simpa using Finset.card_le_univ S
  have hΩ : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold chance
  rw [ncard_forall_mem, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hS
  have h1 : nz - S.card = m := by omega
  rw [h1]
  push_cast
  have h2 : (Fintype.card Ω : ℚ) ^ nz =
      (Fintype.card Ω : ℚ) ^ S.card * (Fintype.card Ω : ℚ) ^ m := by rw [← pow_add, ← hm]
  rw [h2, div_pow, mul_div_mul_right _ _ (pow_ne_zero m hΩ)]

end Chance

theorem chance_sumAt_zero [Fintype E] {D : ℕ} {P : Fin T → E[X]} (hP : P ≠ 0)
    (hd : ∀ t, (P t).natDegree ≤ D + 1) :
    chance {zy : E × E | sumAt zy P = 0} ≤ rho (Fintype.card E) D T := by
  have h := ncard_sumAt_zero hP hd
  have h1 : D + 1 + T - 1 = D + T := by omega
  rw [h1] at h
  have hq : (0 : ℚ) < (Fintype.card E : ℚ) := by exact_mod_cast Fintype.card_pos
  unfold chance rho
  rw [Fintype.card_prod, div_le_div_iff₀ (by push_cast; positivity) hq]
  have h2 : ((Set.ncard {zy : E × E | sumAt zy P = 0} : ℕ) : ℚ) ≤
      ((D : ℚ) + T) * Fintype.card E := by exact_mod_cast h
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h2 hq.le]

theorem chance_sumAt_vanish_on [Fintype E] {D : ℕ} {P : Fin T → E[X]} (hP : P ≠ 0)
    (hd : ∀ t, (P t).natDegree ≤ D + 1) (S : Finset (Fin nz)) :
    chance {pt : Fin nz → E × E | ∀ s ∈ S, sumAt (pt s) P = 0} ≤
      rho (Fintype.card E) D T ^ S.card := by
  have h := chance_forall_mem (nz := nz) {zy : E × E | sumAt zy P = 0} S
  simp only [Set.mem_ofPred_eq] at h
  rw [h]
  exact pow_le_pow_left₀ (chance_nonneg _) (chance_sumAt_zero hP hd) _

end Aggregate.Iop
