import MoulinHelped.Witness.PackedControls.GameCoverCopy
import MoulinHelped.Witness.PackedControls.GameCoverSigns
import MoulinHelped.Witness.PackedControls.GameFitRareAny
open Moulin
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def Vc (δ : Party Gc → ℕ → Pair) (T : Table Gc) : Dealt := values tc (pointsOf tc (oT bareCopy T δ))
def MovesC : Prop := ∀ δ, ∃ shift : (Bool → MoulinMajority.Vals) → Table Gc, Fit.Moves tc shift (Vc δ)
def PointZero (δ : Party Gc → ℕ → Pair) (T : Table Gc) : Prop :=
  ∃ e < Packed.roots tc, (points tc bad (oT bareCopy T δ bad) false (rest tc false + e)).1 = 0
def PointRare : Prop := ∀ δ, avg (unif (Table Gc)) (fun T => if PointZero δ T then (1 : ℝ≥0∞) else 0) ≤
  (Packed.roots tc : ℝ≥0∞) / Fintype.card Fp
def NoTold (δ : Party Gc → ℕ → Pair) (T : Table Gc) : Prop :=
  ¬ ∃ τ < tc.attempts, ((outs tc (Walk.γC tc rc T Kc (dRound δ) 0 (bareGives tc) bareCopy)).revealed τ).isSome
def TellRare : Prop := ∀ δ,
  avg (unif (Table Gc)) (fun T => if ¬ Unlucky tc (Vc δ T) ∧ NoTold δ T then (1 : ℝ≥0∞) else 0) ≤ (2 ^ 8 : ℝ≥0∞)⁻¹

theorem roots_tc : Packed.roots tc = 125432 := by decide
theorem few : tc.slots * Packed.roots tc ≤ 2125260 := by decide

theorem numbers : ENNReal.ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) +
    ((Packed.roots tc : ℝ≥0∞) / Fintype.card Fp + (2 ^ 8 : ℝ≥0∞)⁻¹) ≤ 4⁻¹ := by
  have hP : (0 : ℝ) < Moulin.P := by norm_num [Moulin.P]
  have e1 : (Packed.roots tc : ℝ≥0∞) / Fintype.card Fp = ENNReal.ofReal (125432 / Moulin.P) := by
    rw [roots_tc, ZMod.card, ENNReal.ofReal_div_of_pos hP, ENNReal.ofReal_natCast]; norm_num
  have e2 : (2 ^ 8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 ^ 8)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have e3 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal 4⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [e1, e2, e3, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num [Moulin.P])

theorem badRare_of (h1 : MovesC) (h2 : PointRare) (h3 : TellRare) : BadRareC (Bad bareCopy) := fun δ => by
  obtain ⟨shift, hm⟩ := h1 δ
  have hu := Fit.rare_any tcPack hm few
  have hpt : ∀ T, (if Bad bareCopy T δ then (1 : ℝ≥0∞) else 0) ≤ (if Unlucky tc (Vc δ T) then (1 : ℝ≥0∞) else 0) +
      ((if PointZero δ T then (1 : ℝ≥0∞) else 0) + (if ¬ Unlucky tc (Vc δ T) ∧ NoTold δ T then (1 : ℝ≥0∞) else 0)) := by
    intro T
    by_cases hb : Bad bareCopy T δ
    · rw [if_pos hb]
      rcases hb with h | h | h
      · rw [if_pos (show Unlucky tc (Vc δ T) from h)]; exact le_self_add
      · rw [if_pos (show PointZero δ T from h)]; exact le_add_left le_self_add
      · by_cases hn : Unlucky tc (Vc δ T)
        · rw [if_pos hn]; exact le_self_add
        · rw [if_pos (show ¬ Unlucky tc (Vc δ T) ∧ NoTold δ T from ⟨hn, h⟩)]; exact le_add_left le_add_self
    · rw [if_neg hb]; exact zero_le
  calc avg (unif (Table Gc)) (fun T => if Bad bareCopy T δ then (1 : ℝ≥0∞) else 0)
      ≤ avg (unif (Table Gc)) (fun T => (if Unlucky tc (Vc δ T) then (1 : ℝ≥0∞) else 0) +
        ((if PointZero δ T then (1 : ℝ≥0∞) else 0) + (if ¬ Unlucky tc (Vc δ T) ∧ NoTold δ T then (1 : ℝ≥0∞) else 0))) :=
        Shared.Gauss.Tool.Hyb.avg_mono _ hpt
    _ = avg (unif (Table Gc)) (fun T => if Unlucky tc (Vc δ T) then (1 : ℝ≥0∞) else 0) +
        (avg (unif (Table Gc)) (fun T => if PointZero δ T then (1 : ℝ≥0∞) else 0) +
          avg (unif (Table Gc)) (fun T => if ¬ Unlucky tc (Vc δ T) ∧ NoTold δ T then (1 : ℝ≥0∞) else 0)) := by
        rw [Fit.avg_add5, Fit.avg_add5]
    _ ≤ _ := add_le_add hu (add_le_add (h2 δ) (h3 δ))
    _ ≤ 4⁻¹ := numbers
end MoulinHelped.Packed.Ablation.Game.Cover.Rare
