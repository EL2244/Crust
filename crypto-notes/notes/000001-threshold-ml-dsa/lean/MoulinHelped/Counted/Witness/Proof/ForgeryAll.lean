import MoulinHelped.Counted.Witness.Proof.ForgeryRest
import MoulinHelped.Counted.Witness.Proof.ForgeryWin
import MoulinHelped.Counted.Witness.Proof.LibraryAll
open MoulinHelped.Counted.Witness
namespace MoulinHelped.Counted.Forgery.Witness
theorem claims : Claims :=
  have held := Counted.Witness.claims
  ⟨⟨held.1.1, held.1.2, held.2.2.2.2⟩, ⟨wins_of ⟨_, samples⟩, slot⟩, held.2.2.1, ⟨held.2.2.2.1, apart⟩,
    ⟨sites, answers⟩, ⟨lent_fits, gives⟩, sound⟩
end MoulinHelped.Counted.Forgery.Witness
