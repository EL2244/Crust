import LedgerRules.QuadSlotBytes
import Forms.TurboShake
/-! The hash of the epoch trees is TurboSHAKE128 of RFC 9861. -/
namespace LedgerRules.ChainCircuits.QuadByteHash
open Standards Standards.Rfc9861 Agree Agree.Lanes

/-- If the 21 lanes `l` are the message `M` padded with the domain byte `D`, `p12 l` is TurboSHAKE128 to 32 bytes. -/
theorem p12_eq (l : List UInt64) (hl : l.length = 21) (M : Bytes) (D : Byte) (hD : IsSeparator D)
    (h : bytes (bv l) = pad 168 M D) : bytes (bv (l4 (p12 l))) = (TurboSHAKE128 M D 32 hD).toList := by
  have hM : M.length < 168 := by
    have := congrArg List.length h
    simp [length_bytes, pad_eq, hl] at this; omega
  have e : Words.string (fun i => if i < 21 then (l.getD i 0).toBitVec else 0) = lanes (bv l) := by
    rw [lanes_bv, Words.string_eq]; exact str_congr fun j _ z _ => by by_cases c : j < 21 <;> simp [c, hl, ubit, Nat.not_lt.1]
  refine bytes_eq rfl fun i hi j hj => ?_
  show (TurboSHAKE 168 _ _ 32 (by decide))[i].getLsbD j = _
  rw [TurboShake.one_block (S := lanes (bv l)) _ hM D (fun i hi => ?_) hi (by omega) hj]
  · have i32 : i < 32 := hi
    have g : (bv (l4 (p12 l))).getD (i / 8) 0 = Words.lane (Fips202.KECCAK_p 1600 12 (lanes (bv l))) (i / 8) := by
      rw [p12, Words.keccakP, e]; generalize Fips202.KECCAK_p 1600 12 _ = S
      have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> rfl
    rw [g, Words.getLsbD_lane _ (by omega) (by omega)]; congr 1; omega
  · rw [getElem_lanes, ← h]
    by_cases c : i / 8 < 168
    · simp [c]
    · simp [c, List.getElem?_eq_none, length_bytes, hl, Nat.not_lt.1 c]

end LedgerRules.ChainCircuits.QuadByteHash
#print axioms LedgerRules.ChainCircuits.QuadByteHash.p12_eq
