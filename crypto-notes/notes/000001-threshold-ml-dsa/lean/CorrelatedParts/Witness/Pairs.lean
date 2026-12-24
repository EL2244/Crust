import CorrelatedParts.Proof.Linear
/-! # The parts: values held by pairs, where the bound `1/h` of Proposition 3 fails -/
noncomputable section
namespace CorrelatedParts.Witness
open Classical Finset Real

/-- Control on the premise `N ≤ 2 f + 1` of `Seeded`. For `h ≥ 2`, forms in values that at most two parties hold leave each set of `f` parties the
variance 1 at the mean variance `(N - 1)/(2 h (h - 1))`. This is under `1/h` at each `N > 2 f + 1`, and it is `0.75/17` at 9 of 25. -/
def PairsGain : Prop := ∀ h f : ℕ, 2 ≤ h → let N := h + f; let mean : ℝ := ((N : ℝ) - 1) / (2 * h * (h - 1))
    (∃ (ξ : Fin N × Fin N → EuclideanSpace ℝ (Fin N × Fin N)) (U : Fin N × Fin N → Finset (Fin N)) (b : Fin N → Fin N × Fin N → ℝ),
      Orthonormal ℝ ξ ∧ (∀ a, #(U a) ≤ 2) ∧ (∀ i a, i ∉ U a → b i a = 0) ∧ let r := fun i => ∑ a, b i a • ξ a
      (∀ C : Finset (Fin N), #C = f → missed ξ {a | ¬ Disjoint (U a) C} (∑ i ∈ Cᶜ, r i) = 1) ∧ (∑ i, ‖r i‖ ^ 2) / N = mean) ∧
    (2 * f + 1 < N → mean < 1 / h) ∧
    (h = 17 → f = 8 → mean = 0.75 / 17)

private theorem offSum {N : ℕ} (S : Finset (Fin N)) (t : ℝ) :
    ∑ a : Fin N × Fin N, (if a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 then t else 0) = ((#S : ℝ) * #S - #S) * t := by
  rw [← sum_filter, show filter _ univ = S.offDiag by ext a; simp [mem_offDiag], sum_const, offDiag_card, nsmul_eq_mul,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
private theorem pairSum {N : ℕ} (S : Finset (Fin N)) (a : Fin N × Fin N) (t : ℝ) (h1 : a.1 ∈ S) (h2 : a.2 ∈ S) :
    ∑ i ∈ S, (if a.1 ≠ a.2 ∧ i ∈ ({a.1, a.2} : Finset (Fin N)) then t else 0) = if a.1 ≠ a.2 then 2 * t else 0 := by
  split_ifs with k
  · simp only [k, ne_eq, not_false_eq_true, true_and]
    rw [sum_ite_mem, inter_eq_right.2 (by simp [insert_subset_iff, h1, h2]), sum_pair k, two_mul]
  · simp [k]
theorem pairsGain : PairsGain := by
  intro h f h2 N mean
  have H : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have eN : (N : ℝ) = h + f := Nat.cast_add ..
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have p : (0 : ℝ) < h * h - h := by nlinarith
  refine ⟨?_, fun k => ?_, fun a b => by simp only [mean, eN, a, b]; norm_num⟩
  · have o := (EuclideanSpace.basisFun (Fin N × Fin N) ℝ).orthonormal
    set ξ := (EuclideanSpace.basisFun (Fin N × Fin N) ℝ : Fin N × Fin N → _)
    obtain ⟨β, s⟩ : ∃ β : ℝ, β ^ 2 = 1 / (4 * (h * h - h)) := ⟨_, sq_sqrt (by positivity)⟩
    let U (a : Fin N × Fin N) : Finset (Fin N) := {a.1, a.2}
    let b (i : Fin N) (a : Fin N × Fin N) : ℝ := if a.1 ≠ a.2 ∧ i ∈ U a then β else 0
    refine ⟨ξ, U, b, o, fun a => card_le_two, fun i a k => ite_eq_right fun x => k x.2, fun C hC => ?_, ?_⟩
    · let d (a : Fin N × Fin N) := ∑ i ∈ Cᶜ, b i a
      have e : ∑ i ∈ Cᶜ, ∑ a, b i a • ξ a - ∑ a, (if Disjoint (U a) C then 0 else d a) • ξ a = ∑ a, (if Disjoint (U a) C then d a else 0) • ξ a := by
        rw [sum_comm, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_smul, ← sub_smul]
        split_ifs <;> simp [d]
      have c : (#Cᶜ : ℝ) = h := by rw [card_compl, Fintype.card_fin, hC]; simp [N]
      rw [Proof.missed_eq (z := ∑ a, (if Disjoint (U a) C then 0 else d a) • ξ a) (Submodule.sum_mem _ fun a _ => ?_) fun a k => ?_, e, Proof.norm_comb o,
        sum_congr rfl (g := fun a => if a.1 ∈ Cᶜ ∧ a.2 ∈ Cᶜ ∧ a.1 ≠ a.2 then 4 * β ^ 2 else 0) fun a _ => ?_, offSum, c, s]
      · field_simp
        exact div_self (by linarith)
      · by_cases k : a.1 ∈ Cᶜ ∧ a.2 ∈ Cᶜ
        · rw [ite_eq_left (by simpa [U] using k), show d a = _ from pairSum _ a β k.1 k.2]
          simp only [k, true_and]
          split_ifs <;> ring
        · rw [ite_eq_right (by simpa [U] using k), ite_eq_right fun x => k ⟨x.1, x.2.1⟩]; ring
      · split_ifs with k
        exacts [by simp, Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, k, rfl⟩)]
      · rw [e, o.inner_left_fintype, ite_eq_right k, conj_trivial]
    · have N0 : (N : ℝ) ≠ 0 := by rw [eN]; positivity
      simp only [Proof.norm_comb o]
      rw [sum_comm, sum_congr rfl (g := fun a => if a.1 ∈ univ ∧ a.2 ∈ univ ∧ a.1 ≠ a.2 then 2 * β ^ 2 else 0) fun a _ => ?_, offSum, card_univ, Fintype.card_fin, s]
      · have : (h : ℝ) - 1 ≠ 0 := by linarith
        have : (h : ℝ) ≠ 0 := by linarith
        rw [show (h : ℝ) * h - h = h * (h - 1) by ring]
        simp only [mean]
        field_simp
        ring
      · simp only [b, ite_pow, zero_pow two_ne_zero, mem_univ, true_and]
        exact pairSum _ a _ (mem_univ _) (mem_univ _)
  · have : 2 * (f : ℝ) + 1 < h + f := by exact_mod_cast k
    simp only [mean]
    rw [div_lt_div_iff₀ (by nlinarith) (by linarith), eN]
    nlinarith
end CorrelatedParts.Witness
