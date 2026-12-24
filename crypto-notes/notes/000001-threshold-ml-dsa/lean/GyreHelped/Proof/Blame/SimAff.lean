import GyreHelped.Proof.Blame.SimDefs
/-! # Uniform values with a given sum

`affU U s` is uniform among the values on `U` that sum to `s`. It equals uniform values with one coordinate solved
(`affU_eq_solve`). Uniform values on `U` are a uniform sum and then values with that sum (`mean_unif_sum`), and one
coordinate of `affU U s` is uniform, with the others again of this form (`affU_erase`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {N : ℕ} {V : Type} [AddCommGroup V] [Module Fq V] [Fintype V] [Nonempty V]

/-- The size of a nonempty set below `q` is a unit of `ℤ/q`. -/
theorem card_mul_inv {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) : (U.card : Fq) * (U.card : Fq)⁻¹ = 1 := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  refine mul_inv_cancel₀ fun h => ?_
  have h1 := (ZMod.natCast_eq_zero_iff _ _).1 h
  exact absurd (Nat.le_of_dvd hne.card_pos h1) (not_le.2 hU)

omit [Fintype V] [Nonempty V] in
theorem card_smul_inv {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (w : V) :
    U.card • ((U.card : Fq)⁻¹ • w) = w := by
  rw [← Nat.cast_smul_eq_nsmul Fq, smul_smul, card_mul_inv hU hne, one_smul]

omit [Fintype V] [Nonempty V] in
theorem inv_smul_card {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (w : V) :
    (U.card : Fq)⁻¹ • (U.card • w) = w := by
  rw [← Nat.cast_smul_eq_nsmul Fq, smul_smul, mul_comm, card_mul_inv hU hne, one_smul]

/-- `w ↦ a + |U| w`, a bijection. -/
def cardShift {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (a : V) : V ≃ V where
  toFun w := a + U.card • w
  invFun s := (U.card : Fq)⁻¹ • (s - a)
  left_inv w := by simp only [add_sub_cancel_left, inv_smul_card hU hne]
  right_inv s := by simp only [card_smul_inv hU hne, add_sub_cancel]

omit [AddCommGroup V] [Module Fq V] in
/-- Drawing one coordinate afresh keeps the uniform law. -/
theorem mean_unif_resample (j : Fin N) (F : (Fin N → V) → ℝ≥0∞) :
    mean (unif (Fin N → V)) F = mean (unif V) fun u => mean (unif (Fin N → V)) fun p => F (update p j u) := by
  let e : V × (Fin N → V) ≃ V × (Fin N → V) := ⟨fun c => (c.2 j, update c.2 j c.1), fun c => (c.2 j, update c.2 j c.1),
    fun c => by simp, fun c => by simp⟩
  have h1 := mean_unif_equiv e fun c => F c.2
  rw [mean_unif_prod, mean_unif_prod] at h1
  rw [← mean_const (unif V) (mean (unif (Fin N → V)) F)]
  exact h1.symm

theorem mean_affU (U : Finset (Fin N)) (s : V) (g : (Fin N → V) → ℝ≥0∞) :
    mean (affU U s) g = mean (unif (Fin N → V)) fun x =>
      g fun j => if j ∈ U then x j + ((U.card : Fq)⁻¹ • (s - ∑ i ∈ U, x i)) else 0 := by
  unfold affU; rw [mean_map]

/-- **The support**: zero off `U`, and the sum is `s`. -/
theorem affU_support {U : Finset (Fin N)} (hU : U.card < q) {s : V} {y : Fin N → V} (hy : y ∈ (affU U s).support) :
    (∀ j ∉ U, y j = 0) ∧ (U.Nonempty → ∑ j ∈ U, y j = s) := by
  unfold affU at hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨x, -, rfl⟩ := hy
  refine ⟨fun j hj => if_neg hj, fun hne => ?_⟩
  rw [sum_congr rfl fun j hj => if_pos hj, sum_add_distrib, sum_const, card_smul_inv hU hne, add_sub_cancel]

/-- **Uniform values on `U` are a uniform sum, then uniform values with that sum.** -/
theorem mean_unif_sum {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (g : (Fin N → V) → V → ℝ≥0∞) :
    mean (unif (Fin N → V)) (fun R => g (fun j => if j ∈ U then R j else 0) (∑ j ∈ U, R j)) =
      mean (unif V) fun s => mean (affU U s) fun y => g y s := by
  simp only [mean_affU]
  rw [mean_comm]
  have e1 : ∀ x : Fin N → V, (mean (unif V) fun s =>
      g (fun j => if j ∈ U then x j + ((U.card : Fq)⁻¹ • (s - ∑ i ∈ U, x i)) else 0) s) =
      mean (unif V) fun w => g (fun j => if j ∈ U then x j + w else 0) (∑ j ∈ U, (x j + w)) :=
    fun x => by
      rw [← mean_unif_equiv (cardShift hU hne (∑ i ∈ U, x i))]
      refine mean_congr _ fun w _ => ?_
      show g (fun j => if j ∈ U then x j + ((U.card : Fq)⁻¹ • (∑ i ∈ U, x i + U.card • w - ∑ i ∈ U, x i)) else 0)
        (∑ i ∈ U, x i + U.card • w) = _
      simp only [add_sub_cancel_left, inv_smul_card hU hne, sum_add_distrib, sum_const]
  simp only [e1]
  rw [mean_comm, ← mean_const (unif V) (mean (unif (Fin N → V)) _)]
  refine mean_congr _ fun w _ => ?_
  exact (mean_unif_equiv (Equiv.addRight (fun _ => w : Fin N → V))
    (fun R => g (fun j => if j ∈ U then R j else 0) (∑ j ∈ U, R j))).symm

/-- The same, as an equality of laws. -/
theorem unif_map_sum {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) :
    (unif (Fin N → V)).map (fun R => ((fun j => if j ∈ U then R j else 0), ∑ j ∈ U, R j)) =
      (unif V).bind fun s => (affU U s).map (·, s) :=
  ext_mean fun g => by
    simp only [mean_map, mean_bind]
    exact mean_unif_sum hU hne fun y s => g (y, s)

/-- The values `x` on `U`, with the one at `k` solved so that the sum is `s`. -/
def solveAt (U : Finset (Fin N)) (k : Fin N) (s : V) (x : Fin N → V) : Fin N → V :=
  fun j => if j = k then s - ∑ i ∈ U.erase k, x i else if j ∈ U then x j else 0

/-- **One coordinate solved**: `affU U s` is uniform values with the one at `k ∈ U` solved from the sum. -/
theorem affU_eq_solve {U : Finset (Fin N)} (hU : U.card < q) {k : Fin N} (hk : k ∈ U) (s : V) :
    affU U s = (unif (Fin N → V)).map (solveAt U k s) := by
  have hne : U.Nonempty := ⟨k, hk⟩
  refine ext_mean fun g => ?_
  rw [mean_affU, mean_map, mean_unif_resample k, mean_comm]
  have e1 : ∀ x : Fin N → V, (mean (unif V) fun u => g fun j => if j ∈ U then update x k u j +
      ((U.card : Fq)⁻¹ • (s - ∑ i ∈ U, update x k u i)) else 0) =
      mean (unif V) fun w => g (solveAt U k s (x + fun _ => w)) := fun x => by
    rw [← mean_unif_equiv ((Equiv.neg V).trans (cardShift hU hne (s - ∑ i ∈ U.erase k, x i)))]
    refine mean_congr _ fun w _ => congrArg g (funext fun j => ?_)
    have hs : ∑ i ∈ U, update x k (s - ∑ i ∈ U.erase k, x i + U.card • -w) i = s - U.card • w := by
      rw [sum_update_of_mem hk, ← erase_eq, smul_neg]; abel
    show (if j ∈ U then update x k (s - ∑ i ∈ U.erase k, x i + U.card • -w) j +
      ((U.card : Fq)⁻¹ • (s - ∑ i ∈ U, update x k (s - ∑ i ∈ U.erase k, x i + U.card • -w) i)) else 0) = _
    rw [hs, sub_sub_cancel, inv_smul_card hU hne]
    unfold solveAt
    by_cases hj : j = k
    · subst hj
      rw [if_pos hk, if_pos rfl, update_self]
      simp only [Pi.add_apply, sum_add_distrib, sum_const, card_erase_of_mem hk]
      have hc : U.card • w = (U.card - 1) • w + w := by
        rw [← succ_nsmul, Nat.sub_add_cancel hne.card_pos]
      rw [smul_neg, hc]; abel
    · rw [if_neg hj, update_of_ne hj]; rfl
  simp only [e1]
  rw [mean_comm, ← mean_const (unif V) (mean (unif (Fin N → V)) fun x => g (solveAt U k s x))]
  refine mean_congr _ fun w _ => ?_
  exact mean_unif_equiv (Equiv.addRight (fun _ => w : Fin N → V)) fun x => g (solveAt U k s x)

/-- **One coordinate is uniform**, and the others are uniform with the rest of the sum. -/
theorem affU_erase {U : Finset (Fin N)} (hU : U.card < q) {j : Fin N} (hj : j ∈ U) (hne : (U.erase j).Nonempty) (s : V) :
    affU U s = (unif V).bind fun v => (affU (U.erase j) (s - v)).map (update · j v) := by
  obtain ⟨k, hk⟩ := hne
  have hkj : k ≠ j := (mem_erase.1 hk).1
  have hkU : k ∈ U := (mem_erase.1 hk).2
  have hU' : (U.erase j).card < q := (card_erase_le).trans_lt hU
  refine ext_mean fun g => ?_
  rw [affU_eq_solve hU hkU, mean_map, mean_unif_resample j, mean_bind]
  refine mean_congr _ fun v _ => ?_
  rw [affU_eq_solve hU' hk, mean_map, mean_map]
  refine mean_congr _ fun x _ => congrArg g (funext fun i => ?_)
  by_cases hi : i = j
  · subst hi
    simp only [solveAt, update_self, if_neg (Ne.symm hkj), if_pos hj]
  · rw [update_of_ne hi]
    unfold solveAt
    by_cases hik : i = k
    · rw [if_pos hik, if_pos hik, sum_update_of_mem (mem_erase.2 ⟨Ne.symm hkj, hj⟩), ← erase_eq, erase_right_comm]
      abel
    · rw [if_neg hik, if_neg hik, update_of_ne hi]
      simp only [mem_erase, hi, ne_eq, not_false_eq_true, true_and]

/-- The same, as means. -/
theorem mean_affU_erase {U : Finset (Fin N)} (hU : U.card < q) {j : Fin N} (hj : j ∈ U) (hne : (U.erase j).Nonempty)
    (s : V) (g : (Fin N → V) → ℝ≥0∞) :
    mean (affU U s) g = mean (unif V) fun v => mean (affU (U.erase j) (s - v)) fun y => g (update y j v) := by
  rw [affU_erase hU hj hne]; simp only [mean_bind, mean_map]

/-- **One value with a given sum** is that sum. -/
theorem affU_single (j : Fin N) (s : V) : affU {j} s = PMF.pure (update (0 : Fin N → V) j s) := by
  rw [affU_eq_solve (by rw [card_singleton]; norm_num [q]) (mem_singleton_self j)]
  have e : solveAt {j} j s = fun _ => update (0 : Fin N → V) j s := by
    funext x i
    unfold solveAt
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [e]
  exact PMF.map_const _ _

/-- With no coordinate, the values are zero. -/
theorem affU_empty (s : V) : affU (∅ : Finset (Fin N)) s = PMF.pure 0 := by
  unfold affU
  simp only [notMem_empty, if_false]
  exact PMF.map_const _ _

/-- If `j` is the only element of `U`, the value at `j` is the sum. -/
theorem affU_last {U : Finset (Fin N)} {j : Fin N} (hj : j ∈ U) (he : U.erase j = ∅) (s : V) :
    affU U s = PMF.pure (update (0 : Fin N → V) j s) := by
  have : U = {j} := by rw [← insert_erase hj, he]; rfl
  rw [this, affU_single]

/-- Adding values `a` on `U` moves the sum by their sum. -/
theorem affU_map_add (U : Finset (Fin N)) (s : V) (a : Fin N → V) :
    (affU U s).map (fun y j => if j ∈ U then y j + a j else 0) = affU U (s + ∑ j ∈ U, a j) := by
  refine ext_mean fun g => ?_
  rw [mean_map, mean_affU, mean_affU, ← mean_unif_equiv (Equiv.addRight a)
    (fun x => g fun j => if j ∈ U then x j + ((U.card : Fq)⁻¹ • (s + ∑ j ∈ U, a j - ∑ i ∈ U, x i)) else 0)]
  refine mean_congr _ fun x _ => congrArg g (funext fun j => ?_)
  simp only [Equiv.coe_addRight, Pi.add_apply, sum_add_distrib]
  by_cases hj : j ∈ U
  · simp only [if_pos hj]
    rw [show s + ∑ j ∈ U, a j - (∑ i ∈ U, x i + ∑ i ∈ U, a i) = s - ∑ i ∈ U, x i by abel]; abel
  · simp only [if_neg hj]

end GyreHelped.Blame
