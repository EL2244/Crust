import NistP.Protocol.Standards.Link
import NistP.Protocol.Sha2
import Standards.Fips186
import Theorems.Sec1.Conversions

/-!
# The conversions of `NistP.Protocol.Bytes` are those of the standards
-/
namespace NistP.Tie
open Standards Standards.Sec1

@[simp] theorem ofLib_toLib (m : Bytes) : ofLib (toLib m) = m := by simp [ofLib, toLib, Function.comp_def]
@[simp] theorem toLib_ofLib (M : Standards.Bytes) : toLib (ofLib M) = M := by simp [ofLib, toLib, Function.comp_def]
theorem toLib_injective : Function.Injective toLib := Function.LeftInverse.injective ofLib_toLib
theorem eq_ofLib {m : Bytes} {M : Standards.Bytes} : m = ofLib M ↔ toLib m = M :=
  ⟨fun e => e ▸ toLib_ofLib M, fun e => e ▸ (ofLib_toLib m).symm⟩

@[simp] theorem toLib_nil : toLib [] = [] := rfl
@[simp] theorem toLib_cons (b : UInt8) (m : Bytes) : toLib (b :: m) = b.toBitVec :: toLib m := rfl
@[simp] theorem toLib_append (a b : Bytes) : toLib (a ++ b) = toLib a ++ toLib b := List.map_append
@[simp] theorem ofLib_append (a b : Standards.Bytes) : ofLib (a ++ b) = ofLib a ++ ofLib b := List.map_append
@[simp] theorem length_toLib (m : Bytes) : (toLib m).length = m.length := List.length_map _
@[simp] theorem length_ofLib (M : Standards.Bytes) : (ofLib M).length = M.length := List.length_map _
theorem toLib_take (m : Bytes) (k : ℕ) : toLib (m.take k) = (toLib m).take k := List.map_take ..
theorem toLib_drop (m : Bytes) (k : ℕ) : toLib (m.drop k) = (toLib m).drop k := List.map_drop ..
theorem toLib_replicate (k : ℕ) (b : UInt8) : toLib (.replicate k b) = .replicate k b.toBitVec := List.map_replicate ..

theorem natOfBytesBE_toLib (m : Bytes) : natOfBytesBE (toLib m) = beNat m := by
  simp only [natOfBytesBE, natOfBytesLE, toLib, beNat, List.foldr_reverse, List.foldl_map, UInt8.toNat_toBitVec]
  congr; funext a b; omega

/-- STATUS: The conversion of octets to an integer of SEC 1, 2.3.8, is `beNat`, and so is the way through bits (SEC 1, 2.3.2, then FIPS 186-5, B.2.1). -/
theorem int_eq (m : Bytes) : int m = beNat m ∧ Fips186.bitStringToInteger (octetsToBits (whole (toLib m))) = beNat m :=
  ⟨natOfBytesBE_toLib m, by
    rw [Fips186.bitStringToInteger, octetsToBits_eq, natOfBitsMsb_bitsOfBytesMsb, toList_first, List.take_length, natOfBytesBE_toLib]⟩

theorem toLib_beBytes (l x : ℕ) : toLib (beBytes l x) = (bytesBE (n := l) (.ofNat _ x)).toList := by
  refine eq_ofLib.1 (beNat_inj (by simp) ?_)
  rw [← natOfBytesBE_toLib (ofLib _), toLib_ofLib, natOfBytesBE_bytesBE, beNat_beBytes_mod, BitVec.toNat_ofNat, pow_mul]; rfl

/-- STATUS: For a number that fits, `beBytes` is the conversion of an integer to octets of SEC 1, 2.3.7, and of FIPS 186-5, B.2.3, and its bits are the
binary expansion of B.2.2. -/
theorem octets_eq {l x : ℕ} (h : x < 2 ^ (8 * l)) : octets l x = beBytes l x ∧ toLib (beBytes l x) = Fips186.integerToOctetString x l (by rwa [pow_mul] at h) ∧
    (octetsToBits (whole (toLib (beBytes l x)))).toList = Fips186.integerToBitString (8 * l) x h := by
  rw [octets, dif_pos h, eq_comm, eq_ofLib, octetsToBits_eq, toList_first, List.take_length, toLib_beBytes, bitsOfBytesMsb_bytesBE,
    integerToOctets, Fips186.integerToBitString, Fips186.integerToOctetString, BitVec.ofNatLT_eq_ofNat]
  exact ⟨rfl, rfl, rfl⟩

theorem pieces_eq (size count : ℕ) (bs : Bytes) :
    Hash.pieces size count bs = (List.range count).map fun i => (bs.drop (size * i)).take size := by
  induction count generalizing bs with
  | zero => rfl
  | succ k ih => simp [Hash.pieces, ih, List.range_succ_eq_map, mul_add, Nat.add_comm size]

end NistP.Tie
