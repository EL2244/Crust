import MoulinMajority.Adaptive.Counted.Proof.BankPatch
import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # The parts of a patch that join the others -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

/-- The streams, dithers and wide masks of a session after a patch. -/
def redrawn (t : Task G) : Cost.Rep (Coins G) := fun ω w =>
  streams t ω.T (place 0 w) ∧ dithsAt t ω.dith (place 1 w) ∧ widesAt t ω.wide (place 2 w)
def Mended : Prop := Part k (2 ^ 27 + 2 ^ 20) (2 ^ 62 + 2 ^ 59) (2 ^ 24) (fun t => Cost.both moved (Cost.both (coinsAt t) (streams t))) redrawn
  (fun _ _ _ _ => True) fun D j S d x => Stored.mended D j S d x.1 x.2.1 x.2.2
/-- A session of the committee of j keeps a party outside D and j. -/
theorem heir_some [Fair G] {D : Finset (Party G)} {j : Party G} {t : Task G} (h : t.Ok) (b : G.Bears (insert j D)) :
    ∃ i : Party G, (t.parties \ insert j D).min = some i := by
  refine min_of_nonempty (sdiff_nonempty.2 fun s => ?_)
  have := card_le_card (subset_inter h.1 s); have := b t.committee; have := task_f h
  unfold Task.f at this; omega
end MoulinMajority.Adaptive.Code
