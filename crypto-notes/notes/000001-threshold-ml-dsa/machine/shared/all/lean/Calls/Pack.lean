import Fips.Use
import Calls.Types
/-! Encodings: bytes read at a place, and SimpleBitPack of FIPS 204. -/
namespace Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes)
open Vecs (T48 cut48)

/-- The n bytes of b from place o on. -/
def fin (n : Nat) (b : Bytes) (o : Nat) : Fin n → Fin 256 := fun i => Fin.ofNat 256 (b.getD (o + i.val) 0)
export OnLists (pack)
/-- Value k of c bits in the string at place o. -/
def unpack (c : Nat) (b : Bytes) (o k : Nat) : Nat := OnLists.unpack c (b.drop o) k
theorem unpack_bits (c : Nat) (b : Bytes) (o k : Nat) : unpack c b o k = Sig.Encode.simpleBitUnpack c (b.drop o) k := OnLists.unpack_eq ..
end Threshold.Spec
