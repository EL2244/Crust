import Glaze.Vole.Statement.Columns
import Glaze.Vole.Proof.Check
/-! # The start of a store -/
noncomputable section
namespace Glaze.Vole.Columns
open Common Finset Function
open scoped Classical ENNReal
variable {F K N I : Type} [Field F] [Field K] [Algebra F K] [Fintype N] [Fintype I] (e : Module.Basis (Fin 5) F K)

theorem bar_add (χ : N → K) (v w : N ⊕ Fin 5 → F) : bar e χ (v + w) = bar e χ v + bar e χ w := by simp only [bar, Pi.add_apply, add_smul, sum_add_distrib]; ring
theorem bar_smul (χ : N → K) (c : F) (v : N ⊕ Fin 5 → F) : bar e χ (c • v) = c • bar e χ v := by simp only [bar, Pi.smul_apply, smul_assoc, smul_add, smul_sum]
theorem bar_sub (χ : N → K) (v w : N ⊕ Fin 5 → F) : bar e χ (v - w) = bar e χ v - bar e χ w := by simp only [bar, Pi.sub_apply, sub_smul, sum_sub_distrib]; ring
theorem pair_le [Fintype K] {v w : N ⊕ Fin 5 → F} (h : v ≠ w) : mean (unif (N → K)) (fun χ => ind (bar e χ v = bar e χ w)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have form (χ : N → K) : bar e χ v = bar e χ w ↔ ∑ ν, (v - w) (.inl ν) • χ ν = -∑ b, (v - w) (.inr b) • e b := by
    rw [← sub_eq_zero, ← bar_sub, bar, add_eq_zero_iff_eq_neg]
  simp only [form]
  by_cases n : ∃ ν, (v - w) (.inl ν) ≠ 0
  · exact (mean_form n _).le
  · refine (mean_le _ fun χ _ => (ind_neg fun z => h (sub_eq_zero.1 (funext ?_))).le).trans zero_le
    push Not at n
    simp only [n, zero_smul, sum_const_zero, zero_eq_neg] at z
    have := (pack_bij e).1 (show pack e (fun b => (v - w) (.inr b)) = pack e 0 by simpa [pack] using z)
    exact Sum.rec n (congrFun this)
theorem pairs_le {α β : Type} [Fintype β] (p : PMF α) (E : β → β → α → Prop) (symm : ∀ i j a, E i j a → E j i a) (irr : ∀ i a, ¬ E i i a) {c : ℝ≥0∞}
    (h : ∀ i j, mean p (fun a => ind (E i j a)) ≤ c) : mean p (fun a => ind (∃ i j, E i j a)) ≤ (Fintype.card β).choose 2 * c := by
  refine le_trans (mean_mono _ fun a _ => ind_mono (p' := ∃ s ∈ powersetCard 2 (univ : Finset β), ∃ i j, s = {i, j} ∧ E i j a) fun ⟨i, j, x⟩ =>
    ⟨{i, j}, mem_powersetCard.2 ⟨subset_univ _, card_pair fun e => irr j a (e ▸ x)⟩, i, j, rfl, x⟩) ((mean_ind_exists_le ..).trans ?_)
  refine (sum_le_card_nsmul _ _ c fun s hs => ?_).trans_eq (by simp)
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
  refine le_trans (mean_mono _ fun a _ => ind_mono ?_) (h i j)
  rintro ⟨i', j', e, x⟩
  have hi : i' = i ∨ i' = j := by simpa using (e ▸ mem_insert_self i' {j'} : i' ∈ ({i, j} : Finset β))
  have hj : j' = i ∨ j' = j := by simpa using (e ▸ mem_insert_of_mem (mem_singleton_self j') : j' ∈ ({i, j} : Finset β))
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  exacts [absurd x (irr _ _), x, symm _ _ _ x, absurd x (irr _ _)]

theorem startProver : StartProver := by
  intro F K N I _ _ _ _ _ _ e r u
  refine ⟨(chance_le (by finiteness) (pairs_le _ (fun i j χ => u i ≠ u j ∧ bar e χ (u i) = bar e χ (u j)) (fun _ _ _ h => ⟨h.1.symm, h.2.symm⟩) (fun _ _ h => h.1 rfl)
    (c := (Fintype.card K : ℝ≥0∞)⁻¹) fun i j => ?_)).trans_eq (by simp [div_eq_mul_inv]), fun χ x z clear => ?_⟩
  · by_cases h : u i = u j
    · simp [h]
    · exact (mean_mono _ fun _ _ => ind_mono And.right).trans (pair_le e h)
  have col (i) (b : Bool) : bar e χ (r i + (bit b : F) • u i) = z i + (bit b : F) • x ↔ z i - bar e χ (r i) = (bit b : F) • (bar e χ (u i) - x) := by
    rw [bar_add, bar_smul, smul_sub]; constructor <;> intro h <;> linear_combination -h
  have must {Δ} (h : Passes e χ r u x z Δ) (i) (n : bar e χ (u i) ≠ x) : Δ i = forced e χ r z i := by
    have := (col i _).1 (h i)
    cases d : Δ i <;> simp only [d, bit, forced, if_true, Bool.false_eq_true, if_false, zero_smul, one_smul, sub_eq_zero] at this ⊢
    · simp [this]
    · exact (decide_eq_true (show _ ≠ _ from fun c => n (sub_eq_zero.1 (this.symm.trans (sub_eq_zero.2 c))))).symm
  refine ⟨?_, fun g Δ h ν => ?_⟩
  · refine or_iff_not_imp_left.2 fun some Δ => ⟨must, fun same i => ?_⟩
    push Not at some
    obtain ⟨Δ', h'⟩ := some
    by_cases n : bar e χ (u i) = x
    · have := (col i _).1 (h' i)
      rw [col, this, n, sub_self, smul_zero, smul_zero]
    · rw [same i n, ← must h' i n]; exact h' i
  · rw [mac, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]
    refine congrArg (· • g i) ?_
    split_ifs with n
    · have ex : ∃ i, bar e χ (u i) = x := ⟨i, n⟩
      rw [agreed, dif_pos ex, show u ex.choose = u i from by_contra fun d => clear ⟨_, _, d, ex.choose_spec.trans n.symm⟩]; ring
    · rw [must h i n]; ring

theorem startVerifier : StartVerifier := by
  intro F K N I _ _ _ _ _ _ _ e g Δ s χ
  let c (y : (I → N ⊕ Fin 5 → F) × (N ⊕ Fin 5 → F)) (i : I) := (if Δ i then y.1 i else s i) - (if Δ i then s i else y.1 i) + y.2
  let φ (y : (I → N ⊕ Fin 5 → F) × (N ⊕ Fin 5 → F)) : (I → N ⊕ Fin 5 → F) × K × (N → F) := (c y, bar e (χ (c y)) y.2, fun ν => y.2 (.inl ν))
  have inj : Injective φ := fun y y' h => by
    have h1 : c y = c y' := congrArg (·.1) h
    have h3 : ∀ ν, y.2 (.inl ν) = y'.2 (.inl ν) := congrFun (congrArg (·.2.2) h)
    have h2 : bar e (χ (c y)) y.2 = bar e (χ (c y')) y'.2 := congrArg (·.2.1) h
    simp only [h1, bar, h3, add_right_inj] at h2
    have e2 : y.2 = y'.2 := funext (Sum.rec h3 (congrFun ((pack_bij e).1 h2)))
    refine Prod.ext (funext fun i => ?_) e2
    have := congrFun h1 i
    simp only [c, e2, add_left_inj] at this
    split_ifs at this
    exacts [sub_left_injective this, sub_right_injective this]
  have card : Fintype.card ((I → N ⊕ Fin 5 → F) × (N ⊕ Fin 5 → F)) = Fintype.card ((I → N ⊕ Fin 5 → F) × K × (N → F)) := by
    simp only [Fintype.card_prod, ← Fintype.card_of_bijective (pack_bij e), Fintype.card_fun, Fintype.card_sum, pow_add]; ring
  rw [← map_bijective ((Fintype.bijective_iff_injective_and_card φ).2 ⟨inj, card⟩), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  have q (i) : s i + (bit (Δ i) : F) • c y i = (if Δ i then y.1 i else s i) + (bit (Δ i) : F) • y.2 := by
    cases d : Δ i <;> simp [c, d, bit]; abel
  simp only [comp_apply, φ, q]
  simp only [bar_add, bar_smul, add_sub_cancel_right, Pi.add_apply, Pi.smul_apply, add_smul, sum_add_distrib, smul_sum, smul_smul, smul_eq_mul, mul_comm]
  rfl

end Glaze.Vole.Columns
