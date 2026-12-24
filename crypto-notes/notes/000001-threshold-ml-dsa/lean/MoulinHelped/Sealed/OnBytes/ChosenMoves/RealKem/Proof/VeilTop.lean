import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilB
/-! # From pads to strings -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Veil (Known Agree Grew alike counted' rest sgn nth_zero' sgn_zero nth_at known_padOf pair_swap' pair_inj pair_eq sum_pads tr avg_padded trade
  avg_swapped leaves_congr only_mono dropped avg_pair guess swap swap_swap filter_owns calls_neither rest_eq)
theorem toVeiled : RealKem.ToVeiled := fun G B M _ t => by
  have nb : Law.Calls bad (B ()) 0 := calls_neither (fun x u v => by
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _⟩
    iterate 7 rfl
    · cases x <;> first | rfl | (simp only [bad, decide_eq_false_iff_not, not_or] at u v ⊢; tauto)
    all_goals rfl) _ t.sized t.narrow
  exact (stepA G B nb).trans (stepB G B M nb t.verdicts)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
