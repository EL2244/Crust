import Refine.MoulinUnaided.Apart.Proof.Tosses
import Refine.MoulinUnaided.Apart.Proof.Whole
/-! # The theorems on the bytes of G that the specification reads -/
namespace Refine.MoulinUnaided.Apart.Main

theorem draws : Draws := Apart.draws
theorem first_toss : First := Apart.first_toss
theorem later_tosses : Later := Apart.later
theorem in_turns : Turns := Apart.in_turns
theorem strings : Strings := Apart.strings
theorem others : Others := Apart.others
theorem whole : Whole := Apart.whole
end Refine.MoulinUnaided.Apart.Main
