import Moulin.Proof.ExpandA.Game
open Common.ExpandA
noncomputable section
namespace Shared.Gauss.Wide
open Classical Finset Function Common Shared.Gauss.Keygen
variable {G : Setting} {T : Signer G}

abbrev _root_.Moulin.Proof.ExpandA.mark : ExpandA.Ask (Moulin.Proof.ExpandA.Plain (T := T)) → Bool := Ask.isOra Call.isOra
end Shared.Gauss.Wide
