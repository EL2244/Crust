import Refine.MoulinSealedBound.Keys.Witness
import Refine.MoulinSealedBound.Keys.Proof.Committee
/-! # Equal keys end each first call -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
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
end Refine.MoulinSealedBound.Keys
