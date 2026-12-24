import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreJoin
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreNumbers
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
/-- The steps and the fall give both halves. -/
theorem books_of (steps : ∀ (G : Setup) (W : Gear G), Stepping W) (falls : ∀ (G : Setup) (W : Gear G), Falling W) : ToBooks := fun G W _ room =>
  ⟨fun A hM => (coded_by (steps G W) (falls G W) judged_lost (fun o f _ _ _ ok J e t => last_step ok o f J e t) room hM).trans
      ((Numbers.forging_le _).trans_eq (congrArg _ (books_through' A))),
    fun A hM => (coded_by (steps G W) (falls G W) sighted_lost (fun o a _ _ _ ok J e t => sighted_ends ok o a J e t) room hM).trans
      ((Numbers.naming_le _).trans_eq (congrArg _ (books_through' A)))⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
