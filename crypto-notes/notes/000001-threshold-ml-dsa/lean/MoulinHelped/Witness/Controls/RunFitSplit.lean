import MoulinHelped.Proof.EarlyTable
import MoulinHelped.Proof.Findings.Hit
import MoulinHelped.Witness.Controls.RunFitHub
open MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev μS : Mode G3 (Laws (U3 G3)) := mode' ρ0 (U3 G3) true aim0 0
def ownT (T : Table G3) (j : Party G3) : PartyState G3 := ⟨fun i => (T j i, T i j), 0, 0⟩
def heldT (T : Table G3) (j : Party G3) : PartyState G3 :=
  ⟨fun i => (T j i, T i j), fun b d => P0.entry t3 d (ownT T d) b j + moved3 j b d, 0⟩
def plainT (T : Table G3) (n : ℕ) : Moulin.Fp :=
  (MoulinMajority.through G3.point (t3.core false) (fun j => P0.points t3 j (heldT T j) false) 0 n).1
def BadT (T : Table G3) : Prop :=
  ∃ e ∈ Icc 1 P0.k2, ofCoords (fun c : Fin 8 => plainT T (P0.signs + P0.masks + 16 + c)) = (e : Kp)
def Splits3 : Prop := worthC noFit true ρ0 μS (pay3 G3) A3 false =
  avg (unif (Table G3)) fun T => worthC noFit true ρ0 (μS.fixT 0 T) (pay3 G3) A3 false
def LosesAt : Prop := ∀ T, ¬ BadT T → worthC noFit true ρ0 (μS.fixT 0 T) (pay3 G3) A3 false = 0
def BadRare3 : Prop := avg (unif (Table G3)) (fun T => if BadT T then (1 : ℝ≥0∞) else 0) ≤ 2⁻¹

theorem worth_le_one (μ : Mode G3 (Laws (U3 G3))) : worthC noFit true ρ0 μ (pay3 G3) A3 false ≤ 1 := by
  unfold worthC
  exact Find.val_le_one_supp _ _ A3 _ fun r _ => by simp only [pay3]; split_ifs <;> simp

theorem losesA3_of (hs : Splits3) (hl : LosesAt) (hb : BadRare3) : LosesA3 := by
  unfold LosesA3
  rw [hs]
  refine (Shared.Gauss.Tool.Hyb.avg_mono _ fun T => ?_).trans hb
  by_cases h : BadT T
  · rw [if_pos h]; exact worth_le_one _
  · rw [if_neg h, hl T h]
end MoulinHelped.Ablation.Game.Fit
