import ByteInstance.LedgerBytes
import Words.KeccakField
import Words.Sha3
/-! Two adapters, in terms of those on lanes. -/
namespace HashVectors
open LedgerRules.ChainCircuits Standards Standards.Fips202 Agree.Lanes

theorem bytes_lanes (l : List W4) : (l.flatMap W4.bytes).map (·.toBitVec) = Agree.Lanes.bytes (bv (l.flatMap l4)) := by
  have one (v : UInt64) : ((List.range 8).map fun i => (v >>> UInt64.ofNat (8 * i)).toUInt8).map (·.toBitVec) =
      (bytesLE (n := 8) v.toBitVec).toList :=
    List.ext_getElem (by simp) fun i hi _ => BitVec.eq_of_getLsbD_eq fun j hj => by
      have : i < 8 := by simpa using hi
      simp [bytesLE, hj, show 8 * i % 64 = 8 * i by omega, show 8 * i % 2 ^ 64 = 8 * i by omega, -BitVec.getLsbD_eq_getElem]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, ih]
    simp only [W4.bytes, l4, List.flatMap_cons, List.flatMap_nil, List.map_append, one, bv, Agree.Lanes.bytes, List.map_cons,
      List.cons_append, List.nil_append, List.append_assoc, List.map_nil, List.append_nil]

/-- On four words, `sha3W` is `sha3Sixteen` of their lanes, which is one call of the permutation by `sha3Sixteen_eq`. -/
theorem sha3W_eq {l : List W4} (h : l.length = 4) :
    bv (l4 (WalletNet.sha3W l)) = Words.sha3Sixteen ((bv (l.flatMap l4)).getD · 0) := by
  have len : (bv (l.flatMap l4)).length = 16 := by
    match l, h with | [_, _, _, _], _ => rfl
  rw [WalletNet.sha3W, bytes_lanes, Words.sha3Sixteen]
  generalize bv (l.flatMap l4) = a at len
  have e : (Words.string (a.getD · 0)).toList.take 1024 = bitsOfBytesLsb (Agree.Lanes.bytes a) :=
    List.ext_getElem (by simp [length_bytes, len]) fun i hi _ => by
      have : i < 1024 := by simpa using hi
      rw [List.getElem_eq_getD false (l := bitsOfBytesLsb _), Agree.Keccak.getD_bits, getD_bytes _ _ (by omega),
        show i / 8 / 8 = i / 64 by omega, show 8 * (i / 8 % 8) + i % 8 = i % 64 by omega]
      simp [Words.string, -BitVec.getLsbD_eq_getElem]
  rw [e]
  generalize (SHA3_256 _).toList = D
  have lane (j) (hj : j < 4) : (UInt64.ofNat (natOfBitsLsb D / 2 ^ (64 * j))).toBitVec = .ofNat 64 (natOfBitsLsb ((D.drop (64 * j)).take 64)) :=
    BitVec.eq_of_getLsbD_eq fun z hz => by
      show (BitVec.ofNat 64 _).getLsbD z = _
      simp [BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, Nat.testBit_div_two_pow, hz, Nat.add_comm, -BitVec.getLsbD_eq_getElem]
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, ← lane 0 (by omega),
    ← lane 1 (by omega), ← lane 2 (by omega), ← lane 3 (by omega), bv, l4, W4.ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

/-- Lanes as a state over the field of two elements. -/
def state (a : Nat → BitVec 64) : Words.Field.State := fun r x => if (a (5 * r.1.val + x.val)).getLsbD r.2.val then 1 else 0

/-- The permutation over the field is the permutation on lanes. -/
theorem field_keccakP (n : Nat) (a : Nat → BitVec 64) :
    Words.Field.keccakP n (state a) = state ((Words.keccakP n a).getD · 0) := by
  have e : (.ofFn fun i => Words.Field.bit (state a ((i / 320 : ℕ), (i % 64 : ℕ)) (i / 64 % 5 : ℕ))) = Words.string a :=
    Vector.ext fun i hi => by
      simp only [Vector.getElem_ofFn, Words.string, state, Words.Field.bit_ite, ZMod.val_cast_of_lt (show i / 320 < 5 by omega),
        ZMod.val_cast_of_lt (show i % 64 < 64 by omega), ZMod.val_cast_of_lt (show i / 64 % 5 < 5 by omega),
        show 5 * (i / 320) + i / 64 % 5 = i / 64 by omega]
  rw [Words.Field.keccakP, Words.keccakP, e]
  generalize KECCAK_p 1600 n _ = S
  funext ⟨y, z⟩ x
  have := y.val_lt; have := z.val_lt; have := x.val_lt
  have j : 5 * y.val + x.val < 25 := by omega
  refine congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0) ?_
  dsimp only
  rw [← List.getElem_eq_getD (l := List.map _ _) (h := by simpa using j), List.getElem_map, List.getElem_range,
    Words.getLsbD_lane _ j (by omega), ← List.getElem_eq_getD (h := by simp; omega), Vector.getElem_toList]
end HashVectors
