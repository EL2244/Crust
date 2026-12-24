import Whiteout.Proof.General.Reductions
/-! # Values of solvers against a hash that is filled on demand -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof
section
variable {X : Type} [MeasurableSpace X] (K : Kernel X X)

noncomputable def val (F : X → ℝ≥0∞) : ℕ → X → ℝ≥0∞
  | 0 => F
  | n + 1 => fun x => ∫⁻ x', val F n x' ∂(K x)

lemma measurable_val {F : X → ℝ≥0∞} (hF : Measurable F) : ∀ n, Measurable (val K F n)
  | 0 => hF
  | n + 1 => (measurable_val hF n).lintegral_kernel

lemma val_le_one [IsMarkovKernel K] {F : X → ℝ≥0∞} (hF : ∀ x, F x ≤ 1) : ∀ n x, val K F n x ≤ 1
  | 0, x => hF x
  | n + 1, x => (lintegral_mono (val_le_one hF n)).trans (by simp)

lemma val_succ' (F : X → ℝ≥0∞) : ∀ n, val K F (n + 1) = val K (fun x => ∫⁻ x', F x' ∂(K x)) n
  | 0 => rfl
  | n + 1 => by
    funext x
    change ∫⁻ x', val K F (n + 1) x' ∂(K x) = _
    rw [val_succ' F n]; rfl

end

lemma loop_bound {u Z e err : ℝ≥0∞} (hu : u ≤ 1) (hZ : Z ≤ 1) (D : ℕ → ℝ≥0∞) : ∀ L : ℕ,
    (∀ j < L, Z * u + (1 - Z) * D j ≤ D (j + 1) + e + Z * err) →
      u ≤ D L + L * e + (1 - Z) ^ L + err
  | 0, _ => by simpa using hu.trans (le_add_right (le_add_left le_rfl))
  | L + 1, h => by
    have ih := loop_bound hu hZ D L fun j hj => h j (by omega)
    have h1 : Z + (1 - Z) = 1 := add_tsub_cancel_of_le hZ
    have h2 : (1 - Z) * (L * e) ≤ L * e := mul_le_of_le_one_left' tsub_le_self
    calc u = Z * u + (1 - Z) * u := by rw [← add_mul, h1, one_mul]
      _ ≤ Z * u + (1 - Z) * (D L + L * e + (1 - Z) ^ L + err) := by gcongr
      _ = (Z * u + (1 - Z) * D L) + (1 - Z) * (L * e) + (1 - Z) ^ (L + 1) + (1 - Z) * err := by ring
      _ ≤ (D (L + 1) + e + Z * err) + L * e + (1 - Z) ^ (L + 1) + (1 - Z) * err :=
          add_le_add (add_le_add (add_le_add (h L (by omega)) h2) le_rfl) le_rfl
      _ = D (L + 1) + (L + 1) * e + (1 - Z) ^ (L + 1) + (Z + (1 - Z)) * err := by ring
      _ = _ := by rw [h1, one_mul]; push_cast; ring

end Whiteout.General
