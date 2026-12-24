import MoulinMajority.Counted.Witness.Proof.ForgeryRest
import MoulinMajority.Counted.Witness.Proof.ForgeryWin
import MoulinMajority.Counted.Witness.Proof.LibraryAll
open MoulinMajority.Counted.Witness
namespace MoulinMajority.Counted.Forgery.Witness
theorem claims : Claims :=
  have held := Counted.Witness.claims
  ⟨⟨held.1.1, held.1.2, held.2.2.2.2⟩, ⟨wins_of ⟨_, samples⟩, slot⟩, held.2.2.1, ⟨held.2.2.2.1, apart⟩,
    ⟨sites, answers⟩, ⟨lent_fits, gives⟩, sound⟩
end MoulinMajority.Counted.Forgery.Witness
