import Refine.MoulinHelpedSealed.Keys.Witness
import Refine.MoulinHelpedSealed.Keys.Proof.Committee
/-! # Equal keys end each first call -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}
theorem refuses_holds : Refuses := fun G T X seeds i hedge d p task period u h n => by
  let M : Machine G := ⟨T, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, i, 0, hedge⟩
  unfold opens
  dsimp only
  by_cases c : d.procs p ≠ none ∨ i ∉ G.members T.home
  · exact if_pos c
  rw [if_neg c]
  obtain ⟨r, er, ⟨rfl, -⟩ | ⟨x, -, hx⟩⟩ := Machine.read_committee (M := M) h (not_not.1 fun m => c (.inr m))
  · exact (after_ok er _).trans (if_neg n)
  · exact (n (Machine.apart_of (M := M) h hx.2.1)).elim
end Refine.MoulinHelpedSealed.Keys
