import MoulinMajority.Proof.Findings.Hit
import MoulinMajority.Proof.Programs.All
import MoulinMajority.Witness.Controls.RunShowSplitDith
import MoulinMajority.Witness.PackedControls.GameCoverBase
open Shared.Gauss Moulin
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member worthC fixDith)
open scoped ENNReal

def honest : List (Party Gc) := (List.finRange 5).take 4
def fixedC (μ : Mode Gc (Laws Uc)) (T : Table Gc) (δ : Party Gc → ℕ → Pair) : Mode Gc (Laws Uc) :=
  honest.foldl (fun μ j => fixDith μ j (δ j)) (μ.fixT 0 T)

variable (A : Prog (Move Gc) Move.Reply (ℕ × Fp))
def worthAt (stop : Bool) (k : ℕ) (f : Mode Gc (Laws Uc) → Mode Gc (Laws Uc)) : ℝ≥0∞ :=
  worthC (memberG true false) true Task.plan (f (mode' Task.plan Uc stop (·.redraw Task.plan) k)) payc A sc
def SplitsC : Prop := ∃ δL : PMF (Party Gc → ℕ → Pair), ∀ (stop : Bool) (k : ℕ),
  worthAt A stop k id = avg (unif (Table Gc)) fun T => avg δL fun δ => worthAt A stop k (fixedC · T δ)
def CopyPaysC (Bad : Table Gc → (Party Gc → ℕ → Pair) → Prop) : Prop :=
  ∀ T δ, ¬ Bad T δ → worthAt A false 0 (fixedC · T δ) = 1
def RedrawnPaysC (Bad : Table Gc → (Party Gc → ℕ → Pair) → Prop) : Prop :=
  ∀ T δ, ¬ Bad T δ → worthAt A true Gc.maxRuns (fixedC · T δ) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹
def BadRareC (Bad : Table Gc → (Party Gc → ℕ → Pair) → Prop) : Prop :=
  ∀ δ, avg (unif (Table Gc)) (fun T => if Bad T δ then (1 : ℝ≥0∞) else 0) ≤ 4⁻¹

theorem worth_le_one (stop : Bool) (k : ℕ) (f : Mode Gc (Laws Uc) → Mode Gc (Laws Uc)) : worthAt A stop k f ≤ 1 := by
  unfold worthAt worthC
  exact Find.val_le_one_supp _ _ A _ fun r _ => by simp only [payc]; split_ifs <;> simp

theorem avg_swap {α β : Type} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    avg p (fun a => avg q (f a)) = avg q (fun b => avg p fun a => f a b) := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

theorem bad_avg (Bad : Table Gc → (Party Gc → ℕ → Pair) → Prop) (hb : BadRareC Bad) (δL : PMF (Party Gc → ℕ → Pair)) :
    avg (unif (Table Gc)) (fun T => avg δL fun δ => if Bad T δ then (1 : ℝ≥0∞) else 0) ≤ 4⁻¹ := by
  rw [avg_swap]
  exact (Tool.Hyb.avg_mono _ fun δ => hb δ).trans (Tool.Hyb.avg_const _ _).le

theorem coverHub_of (Bad : Table Gc → (Party Gc → ℕ → Pair) → Prop) (hs : SplitsC A) (hc : CopyPaysC A Bad)
    (hr : RedrawnPaysC A Bad) (hb : BadRareC Bad) : CoverHub := by
  obtain ⟨δL, hδ⟩ := hs
  have hB := bad_avg Bad hb δL
  refine ⟨Task.plan, A, planned Gc okc, ?_, ?_⟩
  · have e := hδ true Gc.maxRuns
    simp only [worthAt, id] at e
    rw [e]
    have hpt (T : Table Gc) (δ : Party Gc → ℕ → Pair) : worthAt A true Gc.maxRuns (fixedC · T δ) ≤
        (Fintype.card Fp : ℝ≥0∞)⁻¹ + (if Bad T δ then (1 : ℝ≥0∞) else 0) := by
      by_cases h : Bad T δ
      · rw [if_pos h]; exact (worth_le_one A true Gc.maxRuns _).trans le_add_self
      · rw [if_neg h, add_zero]; exact hr T δ h
    calc avg (unif (Table Gc)) (fun T => avg δL fun δ => worthAt A true Gc.maxRuns (fixedC · T δ))
        ≤ avg (unif (Table Gc)) (fun T => avg δL fun δ => (Fintype.card Fp : ℝ≥0∞)⁻¹ + (if Bad T δ then (1 : ℝ≥0∞) else 0)) :=
          Tool.Hyb.avg_mono _ fun T => Tool.Hyb.avg_mono _ fun δ => hpt T δ
      _ = (Fintype.card Fp : ℝ≥0∞)⁻¹ + avg (unif (Table Gc)) (fun T => avg δL fun δ => if Bad T δ then (1 : ℝ≥0∞) else 0) := by
          simp only [Tool.Hyb.avg_add, Tool.Hyb.avg_const]
      _ ≤ _ := add_le_add le_rfl hB
  · have e := hδ false 0
    simp only [worthAt, id] at e
    rw [e]
    have hpt (T : Table Gc) (δ : Party Gc → ℕ → Pair) : 1 ≤ worthAt A false 0 (fixedC · T δ) + (if Bad T δ then (1 : ℝ≥0∞) else 0) := by
      by_cases h : Bad T δ
      · rw [if_pos h]; exact le_add_self
      · rw [if_neg h, add_zero, hc T δ h]
    have hsum : 1 ≤ avg (unif (Table Gc)) (fun T => avg δL fun δ => worthAt A false 0 (fixedC · T δ)) + 4⁻¹ := by
      calc (1 : ℝ≥0∞) = avg (unif (Table Gc)) (fun _ => avg δL fun _ => 1) := by simp only [Tool.Hyb.avg_const]
        _ ≤ avg (unif (Table Gc)) (fun T => avg δL fun δ => worthAt A false 0 (fixedC · T δ) +
            (if Bad T δ then (1 : ℝ≥0∞) else 0)) := Tool.Hyb.avg_mono _ fun T => Tool.Hyb.avg_mono _ fun δ => hpt T δ
        _ = _ + avg (unif (Table Gc)) (fun T => avg δL fun δ => if Bad T δ then (1 : ℝ≥0∞) else 0) := by
            simp only [Tool.Hyb.avg_add]
        _ ≤ _ := add_le_add le_rfl hB
    exact tsub_le_iff_right.2 hsum
end MoulinMajority.Packed.Ablation.Game.Cover
