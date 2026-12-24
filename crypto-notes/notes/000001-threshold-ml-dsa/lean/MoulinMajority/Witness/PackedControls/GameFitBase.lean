import MoulinMajority.Proof.Findings.Hit
import MoulinMajority.Witness.Controls.RunFitKeeps
import MoulinMajority.Witness.Controls.RunShowSplitTable
import MoulinMajority.Witness.PackedControls.GameFitPlan
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member stepC worthC ρ0 P0 lawWith_keeps table_split')
open MoulinMajority.Ablation.Game.Fit (U3 pay3 step3_keeps)
open scoped ENNReal

theorem mem_G5_on {ρ : ℕ} {j : Party G5} : j ∈ G5.members ρ ↔ ρ = 0 :=
  ⟨fun h => (mem_filter.1 h).2.symm, fun h => mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
theorem G5_on_zero : G5.members 0 = univ := by ext j; simp [mem_G5_on]
theorem G5_on_ne {ρ : ℕ} (h : ρ ≠ 0) : G5.members ρ = ∅ := by ext j; simp [mem_G5_on, h]

theorem ok5 : G5.Ok := by
  refine ⟨fun j => ⟨by simp [G5], by have := j.2; simp only [G5] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [G5]; exact Nat.succ_lt_succ hab
  · show #(G5.members ρ ∩ ∅) ≤ _; rw [inter_empty, card_empty]; exact Nat.zero_le _
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [G5], by rw [G5_on_zero, Finset.card_univ, Fintype.card_fin]; simp [G5], by simp [G5, Up.most]⟩
    · left; exact G5_on_ne hρ

theorem small5 : (2⁻¹ : ℝ≥0∞) + (G5.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) < 1 := by
  have hx : (2 : ℝ) ^ (-329.2 : ℝ) ≤ 16⁻¹ := by
    calc (2 : ℝ) ^ (-329.2 : ℝ) ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-329.2 : ℝ) := by positivity
  have hn : (G5.maxRuns : ℝ≥0∞) = ENNReal.ofReal 5 := by simp [G5]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [hn, ← ENNReal.ofReal_mul (by norm_num), h2, ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

theorem keeps5 : Keeps5 := by
  intro A
  have hk := lawWith_keeps (stepC noPlain true ρ0 μK5) (fun z : World G5 × (U3 G5).σ => z.2 = false)
    (fun x z hz r hr => (step3_keeps ρ0 aim5 noPlain true x z r hr).trans hz) A (World.empty, false) rfl
  show avg _ _ = 1
  calc _ = avg (lawWith (stepC noPlain true ρ0 μK5) A (World.empty, false)) (fun _ => 1) :=
        le_antisymm (avg_le_avg fun b hb => by simp only [pay3, hk b hb]; exact le_of_eq (if_pos rfl))
          (avg_le_avg fun b hb => by simp only [pay3, hk b hb]; exact ge_of_eq (if_pos rfl))
    _ = 1 := Tool.Hyb.avg_const _ _

theorem worth_le_one5 (A : Prog (Move G5) Move.Reply Unit) (μ : Mode G5 (Laws (U3 G5))) :
    worthC noPlain true ρ0 μ (pay3 G5) A false ≤ 1 := by
  unfold worthC
  exact Find.val_le_one_supp _ _ A _ fun r _ => by simp only [pay3]; split_ifs <;> simp

theorem loses5_of {A : Prog (Move G5) Move.Reply Unit} {Bad : Table G5 → Prop} (h : LosesOn A Bad) : Loses5 := by
  refine ⟨A, ?_⟩
  have hs : worthC noPlain true ρ0 μS5 (pay3 G5) A false =
      avg (unif (Table G5)) fun T => worthC noPlain true ρ0 (μS5.fixT 0 T) (pay3 G5) A false := by
    unfold worthC; exact table_split' noPlain true ρ0 μS5 (fun _ => rfl) _ A _
  rw [hs]
  refine (Tool.Hyb.avg_mono _ fun T => ?_).trans h.2
  by_cases hb : Bad T
  · rw [if_pos hb]; exact worth_le_one5 A _
  · rw [if_neg hb, h.1 T hb]
end MoulinMajority.Packed.Ablation.Game.Fit
