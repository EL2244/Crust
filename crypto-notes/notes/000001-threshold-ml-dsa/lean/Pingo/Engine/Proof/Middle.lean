import Pingo.Engine.Proof.MiddleDigits
/-! On runs without a collision, each mean in the first middle game is at most the mean in the second. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


theorem middle (ok : G.Ok) (good : G.circ.Good) {α : Type} (A : Prog G.Call (Call.Ans G) α) {g : α → ℝ≥0∞}
    (hg : ∀ a, g a ≤ 1) :
    mean (unif G.Table) (fun hid => val (gen (midRules hid)) Inv g A (Mid.first G)) ≤
      mean (unif (Spare G)) fun ω => val (gen (simRules ω)) Inv g A (Mid.first G) := 
  (defers_truths ok good).le (defers_digits ok good) A hg

end Pingo.Engine.Proof
