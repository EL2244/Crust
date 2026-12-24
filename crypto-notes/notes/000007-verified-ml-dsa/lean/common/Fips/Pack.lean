import Fips.Use
import Problems.Cut
/-! SimpleBitPack of FIPS 204 and its inverse. -/
namespace MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes)
open Sig.Encode (bitsToBytes intToBits simpleBitUnpack)

/-- SimpleBitPack of FIPS 204 on n values of c bits, and value k of such a string at place o. -/
def pack (c n : Nat) (f : Nat → Nat) : Bytes := bitsToBytes ((List.range n).flatMap fun i => intToBits (f i) c)
def unpack (c : Nat) (b : Bytes) (o k : Nat) : Nat := simpleBitUnpack c (b.drop o) k
end MlDsa.Spec
