import Sylvanite.Spec.Tokens.Mac
import Sylvanite.Spec.Math.Tokens.System
import Sylvanite.Spec.Lemmas.Math.Oracle.Bets
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! The MAC of mac.rs in the classical random-oracle model: `roMac`, with the oracle in place of SHAKE256. -/
open ENNReal PMF
namespace Sylvanite.Tok.MacRom
open Final.Model Privacy Sylvanite.Comp

abbrev R1 (_ : Bytes) := Block
/-! ### The MAC with the oracle -/

/-- The first digest of a block. -/
def macTag (b : Block) : Bytes := Hash.bytes (List.ofFn (Hash.digest b))

/-- The MAC of mac.rs with the oracle in place of SHAKE256 (`macWith_shake`). -/
def roMac (k m : Bytes) : Comp Bytes R1 Bytes := macTag <$> ask (R := R1) (List.replicate 8 0 ++ k ++ m)

end Sylvanite.Tok.MacRom
