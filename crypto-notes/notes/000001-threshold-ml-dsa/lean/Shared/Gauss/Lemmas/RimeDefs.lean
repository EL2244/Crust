import Shared.Gauss.Lemmas.WhiteoutGDefs

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Shared.Mldsa.Rime
open Shared.Mldsa.WhiteoutG (run unif)

lemma tsum_pi_fin {α : Type} : ∀ (n : ℕ) (f : Fin n → α → ℝ≥0∞),
    ∑' x : Fin n → α, ∏ i, f i (x i) = ∏ i, ∑' a, f i a
  | 0, f => by simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ,
      ← tsum_pi_fin n fun i => f i.succ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

noncomputable def piP {α : Type} {n : ℕ} (f : Fin n → PMF α) : PMF (Fin n → α) :=
  ⟨fun x => ∏ i, f i (x i), by
    have h : ∑' x : Fin n → α, ∏ i, f i (x i) = 1 := by
      rw [tsum_pi_fin n fun i a => f i a]; simp
    exact h ▸ ENNReal.summable.hasSum⟩
/-- A bit that is true with probability `min p 1`. -/
noncomputable def coin (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by
    simp [add_tsub_cancel_of_le (min_le_right p 1)])
noncomputable def wP {α : Type} [Inhabited α] (f : α → ℝ≥0∞) : PMF α :=
  if h : ∑' a, f a ≠ 0 ∧ ∑' a, f a ≠ ∞ then PMF.normalize f h.1 h.2 else PMF.pure default

section gauss
variable {κ : Type} [Fintype κ]
noncomputable def nsq (σ x : κ → ℝ) : ℝ := ∑ i, (x i / σ i) ^ 2
noncomputable def rho (σ x : κ → ℝ) : ℝ := Real.exp (-nsq σ x / 2)
end gauss

end Shared.Mldsa.Rime
