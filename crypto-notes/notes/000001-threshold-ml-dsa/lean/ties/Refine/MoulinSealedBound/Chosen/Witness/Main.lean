import Refine.MoulinSealedBound.Chosen.Witness.Beside
import Refine.MoulinSealedBound.Chosen.Witness.Met
import Refine.MoulinSealedBound.Chosen.Witness.More
import Refine.MoulinSealedBound.Chosen.Witness.Refuses
import Refine.MoulinSealedBound.Chosen.Witness.Run
import Refine.MoulinSealedBound.Chosen.Witness.Stores
import Refine.MoulinSealedBound.Chosen.Proof.Whole
/-! # The witness of the sealed game on the code, with chosen keys -/
namespace Refine.MoulinSealedBound.Chosen
open Finset
theorem met : Met := met_of making_holds
theorem stores : Stores := stores_holds
theorem stores_beside_chosen_key : Beside := Near.beside_holds
theorem signs_on_code : SignsOnCode := signs_of wishes using_holds making_holds
theorem refuses : Refuses := refuses_holds
theorem starts_all : StartsAll := fun G T X seeds hedge j y d p period v h hj tk free => More.starts_any G T X h seeds hedge j hj y tk d p period v free
theorem split : Split := fun wide => ⟨four, site, More.KK, apart, at4 1, at4 2, More.suits wide, by decide, by decide, by decide, More.split wide⟩
theorem again : Again := fun _ => More.again
theorem at_full_size : AtFullSize := fun wide => ⟨More.big, site, _, rfl, More.big_on, rfl, (More.real wide).2.2.1, rfl, (More.real wide).1, (More.real wide).2.1,
  More.seeds128, More.wholeRow, More.row_chosen, More.takes_row⟩
theorem answers : Answers := More.answers_strong
theorem refused_by_code : RefusedByCode := fun wide => ⟨four, site, More.strict, apart, at4 1, chosen, More.strict_suits wide, by decide,
  ⟨at4 0, by decide, (congrArg List.length (chosen_key _)).trans List.length_replicate, fun k => k.2 (chosen_key _)⟩, fun r d hedge task a b => by
  have := More.refused_by_code wide r d hedge task a b
  rwa [show (#(four.members site.home)) = 4 by decide]⟩
theorem copy_refused : CopyRefused := ⟨More.copy_read, fun wide => ⟨four, site, More.KK, apart, More.copied, More.suits wide, More.copied_met.1, More.copied_met.2.1,
  More.copied_form, at4 0, by decide, at4 1, by decide, More.copied_met.2.2⟩⟩
end Refine.MoulinSealedBound.Chosen
