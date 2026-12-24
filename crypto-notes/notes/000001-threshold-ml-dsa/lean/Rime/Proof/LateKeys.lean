import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.Top
import Rime.Statement.LateKeys
import Rime.Witness.Live.KeyEval
namespace Rime
open Shared.Games Shared.GamesRime Common Rime.Model Rime.Bound
theorem kem_late {ρ : Row} {W : World ρ.n} (weak C' ld r j i) (B : Inner ρ W) :
    cca W.kem (kemDistinguisher weak C' ld r j i B) = cca W.kem (kemDistinguisherLate weak C' ld r j i B) :=
  (Tool.Hyb.cca_late _ _ _ _ _).symm
theorem lateRows : LateRows := fun _ h _ _ _ _ f _ r => Wide.rowKemLate tools Hop.lasts Keygen.claims.2.2.2.2.1 (fitMasked h f) r
end Rime
