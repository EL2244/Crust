import MoulinMajority.Witness.Controls.RunShowWalkSplit
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev redrawnMode (T : Table G3) (δ : Party G3 → ℕ → Pair) : Mode G3 (Laws (U1 G3)) :=
  fixedMode (mode' Task.plan (U1 G3) true (·.redraw Task.plan) G3.maxRuns) T δ
def valR (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (A : Prog (Move G3) Move.Reply Fp)
    (z : World G3 × (U1 G3).σ) : ℝ≥0∞ :=
  Hop.val (stepC mem lock Task.plan (redrawnMode T δ)) (fun a z => pay1 G3 a z.2) A z
def SameBut (w w' : World G3) : Prop :=
  w.runs = w'.runs ∧ w.tags = w'.tags ∧ w.tables = w'.tables ∧ w.committed.map (·.1) = w'.committed.map (·.1)
def Blind (mem : Member) (lock : Bool) : Prop := ∀ T δ (A : Prog (Move G3) Move.Reply Fp) (w : World G3),
  ∃ Q : Fp → ℝ≥0∞, ∑ g, Q g ≤ 1 ∧ ∀ w', SameBut w w' → ∀ v b,
    valR mem lock T δ A (w', ((some v, b) : (U1 G3).σ)) = if b = false then Q v else 0

end MoulinMajority.Ablation.Game
