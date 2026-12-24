import Sylvanite.Proof.Defs.Tokens.IndClaims
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Impl.Tokens.VisitsRefineCore
/-! The bound `Small`: a byte string of at most 2^14 bytes. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Visits.Twin
open Client Impl Impl.Tok Impl.Tok.Cl Tok.Ind

def Small (x : Bytes) : Prop := x.length ≤ 2 ^ 14

end Sylvanite.Tok.Visits.Twin
