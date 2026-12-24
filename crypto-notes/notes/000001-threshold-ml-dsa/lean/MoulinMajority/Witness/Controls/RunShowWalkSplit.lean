import Moulin.Proof.Layer.Prim.Law
import MoulinMajority.Proof.Findings.Plan
import MoulinMajority.Witness.Controls.RunShowSplitDith
import MoulinMajority.Witness.Controls.RunShowWalkHub
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def fixedMode {U : Above G3} (μ : Mode G3 (Laws U)) (T : Table G3) (δ : Party G3 → ℕ → Pair) : Mode G3 (Laws U) :=
  fixDith (fixDith (fixDith (μ.fixT 0 T) s0 (δ s0)) s1' (δ s1')) s2 (δ s2)
def Splits (mem : Member) (lock : Bool) : Prop := ∃ δL : PMF (Party G3 → ℕ → Pair), ∀ (stop : Bool) (k : ℕ),
  worthC mem lock Task.plan (mode' Task.plan (U1 G3) stop (·.redraw Task.plan) k) (pay1 G3) A2 s1 =
    avg (unif (Table G3)) fun T => avg δL fun δ =>
      worthC mem lock Task.plan (fixedMode (mode' Task.plan (U1 G3) stop (·.redraw Task.plan) k) T δ) (pay1 G3) A2 s1
def BadAt (T : Table G3) : Prop := Find.Bad t3 (Find.totals t3 (Witness.ownOf t3 T 0))
def CopyPays (mem : Member) (lock : Bool) : Prop := ∀ T δ, ¬ BadAt T →
  worthC mem lock Task.plan (fixedMode (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ) (pay1 G3) A2 s1 = 1
def RedrawnPays (mem : Member) (lock : Bool) : Prop := ∀ T δ,
  worthC mem lock Task.plan (fixedMode (mode' Task.plan (U1 G3) true (·.redraw Task.plan) G3.maxRuns) T δ) (pay1 G3) A2 s1 ≤
    (Fintype.card Moulin.Fp : ℝ≥0∞)⁻¹
def BadRare : Prop := avg (unif (Table G3)) (fun T => if BadAt T then (1 : ℝ≥0∞) else 0) ≤ 2⁻¹

theorem walks2_of {mem : Member} {lock : Bool} (hs : Splits mem lock) (hc : CopyPays mem lock)
    (hr : RedrawnPays mem lock) (hb : BadRare) : ShowWalks2 mem lock := by
  obtain ⟨δL, hδ⟩ := hs
  refine ⟨?_, ?_⟩
  · rw [hδ]
    refine (Tool.Hyb.avg_mono _ fun T => ?_).trans (Tool.Hyb.avg_const _ _).le
    exact (Tool.Hyb.avg_mono _ fun δ => hr T δ).trans (Tool.Hyb.avg_const _ _).le
  · rw [hδ]
    have hpt (T : Table G3) : 1 ≤ avg δL (fun δ => worthC mem lock Task.plan
        (fixedMode (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ) (pay1 G3) A2 s1) +
        (if BadAt T then (1 : ℝ≥0∞) else 0) := by
      by_cases h : BadAt T
      · rw [if_pos h]; exact le_add_self
      · rw [if_neg h, add_zero]
        exact le_of_eq ((Tool.Hyb.avg_const δL 1).symm.trans
          (congrArg _ (funext fun δ => (hc T δ h).symm)))
    have hsum : 1 ≤ avg (unif (Table G3)) (fun T => avg δL fun δ => worthC mem lock Task.plan
        (fixedMode (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ) (pay1 G3) A2 s1) + 2⁻¹ := by
      calc (1 : ℝ≥0∞) = avg (unif (Table G3)) (fun _ => 1) := (Tool.Hyb.avg_const _ _).symm
        _ ≤ avg (unif (Table G3)) (fun T => avg δL (fun δ => worthC mem lock Task.plan
            (fixedMode (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ) (pay1 G3) A2 s1) +
            (if BadAt T then (1 : ℝ≥0∞) else 0)) := Tool.Hyb.avg_mono _ hpt
        _ = _ + avg (unif (Table G3)) (fun T => if BadAt T then (1 : ℝ≥0∞) else 0) := Tool.Hyb.avg_add _ _ _
        _ ≤ _ := add_le_add le_rfl hb
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
      _ ≤ _ := tsub_le_iff_right.2 hsum
end MoulinMajority.Ablation.Game
