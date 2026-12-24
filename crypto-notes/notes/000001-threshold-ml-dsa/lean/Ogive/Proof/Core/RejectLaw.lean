import Ogive.Proof.Core.Base
import Common.Hops.Proof.RenyiBase
/-! # Bounds of the form x ≤ Ψ + Φ^θ y^(1 - θ), under draws and along a run -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop Common.Hop.Moment
open scoped ENNReal
variable {β σ : Type} {θ α : ℝ} {Ψ Φ : ℝ≥0∞}

/-- One law on both sides, where Ψ and Φ do not grow in the mean. -/
theorem mean_power (h0 : 0 < θ) (h1 : θ < 1) (P : PMF β) {x y Ψ' Φ' : β → ℝ≥0∞}
    (h : ∀ b ∈ P.support, x b ≤ Ψ' b + Φ' b ^ θ * y b ^ (1 - θ)) (hΨ : mean P Ψ' ≤ Ψ) (hΦ : mean P Φ' ≤ Φ) :
    mean P x ≤ Ψ + Φ ^ θ * mean P y ^ (1 - θ) := by
  refine (mean_mono P h).trans ((mean_add ..).le.trans (add_le_add hΨ ((holder_avg P Φ' y h0 h1).trans ?_)))
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hΦ h0.le) _
/-- Two laws with a stake. -/
theorem Stake.power (hα : 1 < α) {P Q : PMF β} {cut gain : ℝ≥0∞} (st : Stake α P Q cut gain) (fin : gain ≠ ⊤) {x y : β → ℝ≥0∞}
    (one : ∀ b, x b ≤ 1) (h : ∀ b, x b ≤ Ψ + Φ ^ α⁻¹ * y b ^ (1 - α⁻¹)) :
    mean P x ≤ (Ψ + cut) + (Φ * gain) ^ α⁻¹ * mean Q y ^ (1 - α⁻¹) := by
  obtain ⟨w, le, big, mom⟩ := st
  have a0 : 0 < α := by linarith
  have i0 : 0 < α⁻¹ := inv_pos.2 a0
  have i1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have w1 : ∑' b, w b ≤ 1 := (ENNReal.tsum_le_tsum le).trans P.tsum_coe.le
  have rest : ∑' b, (P b - w b) ≤ cut := by
    have e : ∑' b, w b + ∑' b, (P b - w b) = 1 := by
      rw [← ENNReal.tsum_add, ← P.tsum_coe]; exact tsum_congr fun b => add_tsub_cancel_of_le (le b)
    exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top w1)).1 (e.le.trans big)
  have main : ∑' b, w b * y b ^ (1 - α⁻¹) ≤ gain ^ α⁻¹ * mean Q y ^ (1 - α⁻¹) := by
    refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) ((holder (fun b => w b ^ α * Q b ^ (1 - α)) (fun b => Q b * y b) i0 i1).trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow mom i0.le) _))
    rcases root_term hα (w b) (Q.apply_ne_top b) with e | ⟨-, e⟩
    · rw [ENNReal.mul_rpow_of_nonneg (Q b) _ (by linarith), ← mul_assoc]; exact mul_le_mul_left e _
    · exact absurd (top_le_iff.1 (e ▸ (ENNReal.le_tsum (f := fun b => w b ^ α * Q b ^ (1 - α)) b).trans mom)) fin
  calc mean P x = ∑' b, (w b * x b + (P b - w b) * x b) := tsum_congr fun b => by rw [← add_mul, add_tsub_cancel_of_le (le b)]
    _ ≤ ∑' b, (w b * Ψ + Φ ^ α⁻¹ * (w b * y b ^ (1 - α⁻¹)) + (P b - w b)) := ENNReal.tsum_le_tsum fun b =>
        add_le_add ((mul_le_mul_right (h b) _).trans_eq (by ring)) (mul_le_of_le_one_right' (one b))
    _ = (∑' b, w b) * Ψ + Φ ^ α⁻¹ * ∑' b, w b * y b ^ (1 - α⁻¹) + ∑' b, (P b - w b) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ Ψ + Φ ^ α⁻¹ * (gain ^ α⁻¹ * mean Q y ^ (1 - α⁻¹)) + cut :=
        add_le_add (add_le_add (mul_le_of_le_one_left' w1) (mul_le_mul_right main _)) rest
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ i0.le]; ring

variable {ρ : Row} {M : Model ρ}
abbrev Lazy := Tab fun _ : Bytes => Out
/-- Two hosts on one state, with potentials that pay for each step. -/
theorem run_power (h0 : 0 < θ) (h1 : θ < 1) {Even : Table → Prop} {guard : Bool} {dealt : σ → Bool}
    {host host' : Start → (c : Call M) → σ → P (c.Reply × σ)} {last : Start → Bytes × Sig → σ → P Bool} {w : Start}
    (Inv : σ → Prop) (Ψ Φ : σ → ℝ≥0∞) (one : ∀ s, Inv s → 1 ≤ Φ s)
    (step : ∀ (c : Call M) s T (x y : (c.Reply × σ) × Lazy → ℝ≥0∞), Inv s → (guard → Fair Even w (dealt s) c) → (∀ r, x r ≤ 1) →
      (∀ r, Inv r.1.2 → x r ≤ Ψ r.1.2 + Φ r.1.2 ^ θ * y r ^ (1 - θ)) →
      mean (lazyT ro (host w c s) T) x ≤ Ψ s + Φ s ^ θ * mean (lazyT ro (host' w c s) T) y ^ (1 - θ))
    (p : Prog (Call M) Call.Reply (Bytes × Sig)) (s : σ) (T : Lazy) (i : Inv s) :
    lazy ro (run Even guard dealt host last w p s) T true ≤
      Ψ s + Φ s ^ θ * lazy ro (run Even guard dealt host' last w p s) T true ^ (1 - θ) := by
  induction p generalizing s T with
  | ret a =>
    refine le_add_left (le_trans ?_ (le_mul_of_one_le_left' (ENNReal.one_le_rpow (one s i) h0)))
    exact (ENNReal.rpow_one _).ge.trans (ENNReal.rpow_le_rpow_of_exponent_ge (PMF.coe_le_one _ _) (by linarith))
  | draw q k ih =>
    exact (bind_true _ _).trans_le ((mean_power h0 h1 q (fun b _ => ih b s T i) (mean_const ..).le (mean_const ..).le).trans_eq
      (congrArg (fun t => _ + _ * t ^ (1 - θ)) (bind_true _ _).symm))
  | ask c k ih =>
    rw [run, run]
    split_ifs with h
    · rw [lazy_bind, lazy_bind, bind_true, bind_true]
      exact step c s T _ _ i h (fun _ => PMF.coe_le_one _ _) fun r j => ih r.1.1 r.1.2 r.2 j
    · exact le_trans (le_of_eq (by show (PMF.pure false) true = 0; simp)) zero_le
end Ogive.Core
