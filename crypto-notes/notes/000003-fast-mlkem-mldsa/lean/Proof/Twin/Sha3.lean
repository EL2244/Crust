import Proof.Twin.Sponge
import Spec.Sha3Api
/-! # The output in the contracts of SHA-3 is that of the sponge on lanes, and under `real` that of FIPS 202 -/
namespace PQ.Sha3
open Spec Spec.Keccak Standards Standards.Fips202

theorem output_eq [Perm] {k} (hk : k ∈ kinds) (M n) : output k M n = take (sponge k.1 (BitVec.ofNat 8 k.2) M) n := by
  have ⟨h, s⟩ : (0 < k.1 ∧ k.1 < 200) ∧ Agree.Keccak.Suffix (BitVec.ofNat 8 k.2) (if k.2 = 0x06 then [0, 1] else [1, 1, 1, 1]) := by
    revert k; decide
  have e : 1600 - (1600 - 8 * k.1) = 8 * k.1 := by omega
  rw [output, dite_eq_left h, Twin.sponge_eq h s, keccak]
  simp only [e]

theorem output_drop [Perm] {k} (hk : k ∈ kinds) (M g n) :
    (output k M (g + n)).drop g = (List.range' g n).map (sponge k.1 (BitVec.ofNat 8 k.2) M) := by
  rw [output_eq hk, take, ← List.map_drop, List.range_eq_range', List.drop_range']; simp

theorem output_real (k M n) (h : 0 < k.1 ∧ k.1 < 200) : @output real k M n =
    (bytesOfBitsLsb (KECCAK (1600 - 8 * k.1) (bitsOfBytesLsb M ++ if k.2 = 0x06 then [0, 1] else [1, 1, 1, 1]) (8 * n) (by omega))).toList := by
  simp only [output, dite_eq_left h, keccak, Twin.permutation_real]; rfl

theorem output_take [Perm] {k} (hk : k ∈ kinds) (M) {n d} (h : n ≤ d) : output k M n = (output k M d).take n := by
  rw [output_eq hk, output_eq hk, take, take, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem little_lane (x : Lane) : BitVec.ofNat 64 (little ((List.range 8).map fun t => BitVec.ofNat 8 (x.toNat >>> (8 * t)))) = x := by
  have := x.isLt
  refine BitVec.eq_of_toNat_eq ?_
  simp only [little, List.range, List.range.loop, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Block `j` of the output is the first part of state `j`. -/
theorem output_states [Perm] {k} (hk : k ∈ kinds) (M j) :
    (lanes ((output k M (k.1 * j + k.1)).drop (k.1 * j))).take (k.1 / 8) = (Hash.states (k.1, .ofNat 8 k.2, M) j).take (k.1 / 8) := by
  have ⟨r, l, h⟩ : 0 < k.1 ∧ k.1 < 200 ∧ k.1 % 8 = 0 := by revert k; decide
  have len (a : State) : (permute a).length = 25 := by
    rw [permute, show roundConstants = roundConstants.dropLast ++ [_] from rfl, List.foldl_append]; exact Perm.length ..
  have : (Hash.states (k.1, .ofNat 8 k.2, M) j).length = 25 := by
    cases j with
    | succ j => rw [Hash.states, Nat.repeat, len]
    | zero =>
      rw [Hash.states, Nat.repeat, Keccak.absorb]; generalize List.length _ / _ = c
      cases c with
      | zero => rfl
      | succ c => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock, len]
  rw [output_drop hk]
  refine List.ext_getElem (by simp [lanes, this]) fun i a b => ?_
  have hi : i < k.1 / 8 := by simp at b; omega
  rw [List.getElem_take, List.getElem_take, ← little_lane (Hash.states ..)[i]]
  simp only [lanes, List.getElem_map, List.getElem_range]
  congr 2
  refine List.ext_getElem (by simp; omega) fun t c d => ?_
  have ht : t < 8 := by simpa using d
  have e : (k.1 * j + (8 * i + t)) / k.1 = j ∧ (k.1 * j + (8 * i + t)) % k.1 = 8 * i + t :=
    ⟨by rw [Nat.mul_add_div r, Nat.div_eq_of_lt (by omega)]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range', List.getElem_range, Nat.one_mul, sponge, Keccak.squeeze, e.1, e.2, byte,
    show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact this ▸ (by omega : i < 25))]; rfl

end PQ.Sha3
