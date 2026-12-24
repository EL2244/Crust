import Quantum.Weak.Proof.PairsBase
/-! # The inductions on the adversary's tree for two passes -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop)

theorem fm_weak_layer_pass (w : ℝ) (l f) (k : Tree S Q R α) (s φ ψ e) :
    fm E val (weak h fin hit stop w (.layer l f k) s) φ ψ e =
      fm E val (weak h fin hit stop w k s) φ (shift l (adds val h f s e) (scale w (Meets (hit s) l f) ψ)) e +
      φ (.found true) * M (trial w (Meets (hit s) l f) 1 *ᵥ ψ) := by
  rw [weak, fm_act, Fin.sum_univ_two, trial_zero]; rfl

/-- One leaf: the mass at one pass is near that at the other. -/
theorem leaf_le {τ : ℝ} (hτ : 0 < τ) (c : ℝ≥0∞) (hc : c ≤ 1) (u v : S.Basis → ℂ) :
    c * M u ≤ .ofReal (1 + τ) * (c * M v) + .ofReal (1 + 1 / τ) * M (u - v) := by
  have m := mass_add_le v (u - v) hτ
  rw [add_sub_cancel] at m
  have : M u ≤ .ofReal (1 + τ) * M v + .ofReal (1 + 1 / τ) * M (u - v) := by
    unfold M
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by
      have := mass_nonneg v; positivity) (by have := mass_nonneg (u - v); positivity)]
    exact ENNReal.ofReal_le_ofReal m
  calc c * M u ≤ c * (.ofReal (1 + τ) * M v + .ofReal (1 + 1 / τ) * M (u - v)) := by gcongr
    _ = .ofReal (1 + τ) * (c * M v) + c * (.ofReal (1 + 1 / τ) * M (u - v)) := by ring
    _ ≤ .ofReal (1 + τ) * (c * M v) + 1 * (.ofReal (1 + 1 / τ) * M (u - v)) := by gcongr
    _ = _ := by rw [one_mul]

/-- The runs at two passes, weighed by φ, differ by the mass of the difference of their leaves. -/
theorem mink {w w' τ : ℝ} (hτ : 0 < τ) {φ : Verdict β → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) (h0 : φ (.found true) = 0)
    (t : Tree S Q R α) (s u v e) :
    fm E val (weak h fin hit stop w t s) φ u e ≤
      .ofReal (1 + τ) * fm E val (weak h fin hit stop w' t s) φ v e + .ofReal (1 + 1 / τ) * dd E val h hit stop w w' t s u v e := by
  induction t generalizing s u v e with
  | ret a =>
    rw [weak, weak, fm_after, fm_after, dd]
    simp only [fm_ret]
    calc ∑' r, lawWith E (fin a s) e r * (φ (.done r.1) * M u)
        ≤ ∑' r, lawWith E (fin a s) e r * (.ofReal (1 + τ) * (φ (.done r.1) * M v) + .ofReal (1 + 1 / τ) * M (u - v)) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul_right (leaf_le hτ _ (hφ _) u v) _
      _ = _ := by rw [wsum_add, wsum_mul, psum_const]
  | draw p k ih =>
    rw [weak, weak, fm_draw, fm_draw, dd, ← wsum_mul, ← wsum_mul, ← wsum_add]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b s u v e) _
  | ask x k ih =>
    rw [weak, weak, dd]; split_ifs
    · simp only [fm_ret]; exact leaf_le hτ _ (hφ _) u v
    · simp only [fm_ret]; exact leaf_le hτ _ (hφ _) u v
    · rw [fm_after, fm_after, ← wsum_mul, ← wsum_mul, ← wsum_add]
      exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r.1.1 r.1.2 u v r.2) _
  | act m op k ih =>
    rw [weak, weak, fm_act, fm_act, dd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => ih o s _ _ e
  | layer l f k ih =>
    rw [fm_weak_layer_pass, fm_weak_layer_pass, dd, h0, zero_mul, zero_mul, add_zero, add_zero]
    exact ih s _ _ e
end Quantum.Weak
