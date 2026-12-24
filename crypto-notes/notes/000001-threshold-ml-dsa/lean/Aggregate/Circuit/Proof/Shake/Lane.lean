import Aggregate.Circuit.Statement.Lanes
import Aggregate.Circuit.Proof.Shake.Twin
/-! # SHAKE256 on lanes

This module defines SHAKE256 of a byte string on 64-bit lanes, the form in which the slot circuit computes the hash H
of FIPS 204 (section 2 of specs/aggregate-inner-proof.md). Lane x + 5 y of a state is the word whose bit z is A[x, y,
z], and the bytes of a lane are little-endian. The padded message is the message, then the byte 0x1F and zeros up to a
multiple of 136 bytes, with 0x80 XORed into the last byte. The theorem `shake256_bytes` says that SHAKE256 of FIPS 202
equals absorbing these lanes, 17 to a block, into Keccak-f and squeezing lanes 0 to 16 of each state. The theorem
`shake256_lanes` says that an output of at most 136 bytes is read from lanes 0 to 16 of the state after absorbing. -/

namespace Aggregate.Circuit.Rounds.Shake

open Aggregate.Circuit Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Compact

attribute [local irreducible] keccakF

def stLanes (A : St) (l : ℕ) : W :=
  if h : l < 25 then BitVec.ofFnLE fun z : Fin 64 => A ⟨l % 5, by omega⟩ ⟨l / 5, by omega⟩ z else 0

def nBlocks (m : List Octet) : ℕ := m.length / 136 + 1

def padByte (m : List Octet) (p : ℕ) : ℕ :=
  (if p < m.length then (m.getD p 0).val else if p = m.length then 0x1F else 0) ^^^
    (if p + 1 = 136 * nBlocks m then 0x80 else 0)

def padBytes (m : List Octet) : List Octet :=
  (List.range (136 * nBlocks m)).map fun p => Fin.ofNat 256 (padByte m p)

/-- Lane `l` of the byte string `bs` is the 64-bit word made of bytes 8 l to 8 l + 7, little-endian. Its bit z is bit z
mod 8 of byte 8 l + floor(z / 8). Bytes past the end of `bs` read as zero. -/
def laneOf (bs : List Octet) (l : ℕ) : W :=
  BitVec.ofFnLE fun z : Fin 64 => (bs.getD (8 * l + z.val / 8) 0).val.testBit (z.val % 8)

def padLanes (m : List Octet) : List (Fin 17 → W) :=
  (List.range (nBlocks m)).map fun b l => laneOf (padBytes m) (17 * b + l.val)

def zeroSt : St := fun _ _ _ => false

def absorbBlock (A : St) (blk : Fin 17 → W) : St :=
  keccakF fun x y z => A x y z ^^
    (if h : x.val + 5 * y.val < 17 then (blk ⟨x.val + 5 * y.val, h⟩).getLsbD z.val else false)

def absorbLanes (blocks : List (Fin 17 → W)) : St := blocks.foldl absorbBlock zeroSt

def outBlocks : ℕ → St → List Octet
  | 0, _ => []
  | k + 1, A => lanesBytes (stLanes A) 17 ++ outBlocks k (keccakF A)

def shakeLanes (m : List Octet) (ℓ : ℕ) : List Octet :=
  (outBlocks (ℓ / 136 + 1) (absorbLanes (padLanes m))).take ℓ

theorem list_ext_getD {α : Type} {a b : List α} (d : α) (hl : a.length = b.length)
    (h : ∀ i < a.length, a.getD i d = b.getD i d) : a = b :=
  List.ext_getElem hl fun i h1 h2 => by
    have := h i h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem integerToBits_getD : ∀ (α x i : ℕ),
    (integerToBits x α).getD i false = (decide (i < α) && x.testBit i)
  | 0, x, i => by simp [integerToBits]
  | α + 1, x, 0 => by simp [integerToBits]
  | α + 1, x, i + 1 => by
      rw [integerToBits, List.getD_cons_succ, integerToBits_getD α (x / 2) i, Nat.testBit_div_two]
      simp

theorem bytesToBits_getD : ∀ (z : List Octet) (i : ℕ),
    (bytesToBits z).getD i false = (z.getD (i / 8) 0).val.testBit (i % 8)
  | [], i => by simp [bytesToBits]
  | x :: z, i => by
      rw [show bytesToBits (x :: z) = integerToBits x.val 8 ++ bytesToBits z from bytesToBits_cons ..]
      by_cases hi : i < 8
      · rw [List.getD_append _ _ _ _ (by simpa using hi), integerToBits_getD]
        have : i / 8 = 0 := by omega
        simp [this, hi, Nat.mod_eq_of_lt hi]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega), integerToBits_length, bytesToBits_getD z]
        have e1 : i / 8 = (i - 8) / 8 + 1 := by omega
        have e2 : i % 8 = (i - 8) % 8 := by omega
        rw [e1, e2, List.getD_cons_succ]

theorem ofState_getD (A : St) (i : ℕ) : (ofState A).getD i false =
    if i < 1600 then A (Fin.ofNat 5 (i / 64)) (Fin.ofNat 5 (i / 320)) (Fin.ofNat 64 i) else false := by
  unfold ofState
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem ofState_index (A : St) (x y : Fin 5) (z : Fin 64) :
    (ofState A).getD (64 * (5 * y.val + x.val) + z.val) false = A x y z := by
  rw [ofState_getD, if_pos (by omega)]
  congr 1
  · ext; simp only [Fin.val_ofNat]; omega
  · ext; simp only [Fin.val_ofNat]; omega
  · ext; simp only [Fin.val_ofNat]; omega

theorem toState_ofState (A : St) : toState (ofState A) = A := by
  funext x y z; exact ofState_index A x y z

theorem stLanes_getLsbD (A : St) (l z : ℕ) (hl : l < 25) (hz : z < 64) :
    (stLanes A l).getLsbD z = A ⟨l % 5, by omega⟩ ⟨l / 5, by omega⟩ ⟨z, hz⟩ := by
  rw [stLanes, dif_pos hl, BitVec.getLsbD_ofFnLE, dif_pos hz]

theorem laneOf_getLsbD (bs : List Octet) (l z : ℕ) (hz : z < 64) :
    (laneOf bs l).getLsbD z = (bs.getD (8 * l + z / 8) 0).val.testBit (z % 8) := by
  rw [laneOf, BitVec.getLsbD_ofFnLE, dif_pos hz]

theorem wordBytes_testBit (w : W) (b j : ℕ) (hb : b < 8) (hj : j < 8) :
    ((wordBytes w).getD b 0).val.testBit j = w.getLsbD (8 * b + j) := by
  rw [wordBytes, integerToBytes_getD _ _ _ hb, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat]
  simp [hj, Nat.add_comm]

theorem ofState_take (A : St) : (ofState A).take 1088 = bytesToBits (lanesBytes (stLanes A) 17) := by
  refine list_ext_getD false (by simp [bytesToBits_length, lanesBytes_length]) fun i hi => ?_
  have hi' : i < 1088 := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi', ← List.getD_eq_getElem?_getD,
    ofState_getD, if_pos (by omega), bytesToBits_getD, lanesBytes_getD _ _ _ (by omega),
    wordBytes_testBit _ _ _ (by omega) (by omega), stLanes_getLsbD _ _ _ (by omega) (by omega)]
  congr 1
  · ext; simp only [Fin.val_ofNat]; omega
  · ext; simp only [Fin.val_ofNat]; omega
  · ext; simp only [Fin.val_ofNat]; omega

theorem padByte_lt (m : List Octet) (p : ℕ) : padByte m p < 256 := by
  unfold padByte
  refine Nat.xor_lt_two_pow (n := 8) ?_ ?_
  · split_ifs
    · exact (m.getD p 0).isLt
    · norm_num
    · norm_num
  · split_ifs <;> norm_num

theorem padBytes_length (m : List Octet) : (padBytes m).length = 136 * nBlocks m := by
  simp [padBytes]

theorem padBytes_getD (m : List Octet) (p : ℕ) (hp : p < 136 * nBlocks m) :
    ((padBytes m).getD p 0).val = padByte m p := by
  rw [padBytes, List.getD_eq_getElem?_getD]
  simp [hp, Nat.mod_eq_of_lt (padByte_lt m p)]

theorem padByte_testBit (m : List Octet) (p j : ℕ) (hj : j < 8) :
    (padByte m p).testBit j =
      if p < m.length then (m.getD p 0).val.testBit j
      else (decide (p = m.length ∧ j < 5) ^^ decide (p + 1 = 136 * nBlocks m ∧ j = 7)) := by
  have hlt : m.length < 136 * nBlocks m := by unfold nBlocks; omega
  unfold padByte
  rw [Nat.testBit_xor]
  by_cases h1 : p < m.length
  · rw [if_pos h1, if_pos h1, if_neg (by omega)]
    simp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : p = m.length
    · rw [if_pos h2]
      split_ifs with h3 <;> interval_cases j <;> simp_all <;> decide
    · rw [if_neg h2]
      split_ifs with h3 <;> interval_cases j <;> simp_all <;> decide

theorem pad101_getD (x m k : ℕ) : (pad101 x m).getD k false =
    (decide (k = 0) || decide (k = (x - (m + 2) % x) % x + 1)) := by
  unfold pad101
  rcases k with _ | k
  · simp
  · rw [List.getD_cons_succ]
    by_cases hk : k < (x - (m + 2) % x) % x
    · rw [List.getD_append _ _ _ _ (by simpa using hk), List.getD_replicate _ hk]
      simp; omega
    · rw [List.getD_append_right _ _ _ _ (by simpa using hk)]
      simp only [List.length_replicate]
      by_cases he : k = (x - (m + 2) % x) % x
      · subst he; simp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_singleton, if_neg (by omega)]
        simp; omega

theorem padBits (m : List Octet) :
    (bytesToBits m ++ [true, true, true, true]) ++
      pad101 (1600 - 512) (bytesToBits m ++ [true, true, true, true]).length =
      bytesToBits (padBytes m) := by
  have hL := bytesToBits_length m
  have hk : 136 * nBlocks m = 136 * (m.length / 136 + 1) := rfl
  have e1088 : (1600 - 512 : ℕ) = 1088 := by norm_num
  have hlen : (bytesToBits m ++ [true, true, true, true]).length = m.length * 8 + 4 := by simp [hL]
  have hpl : (pad101 1088 (m.length * 8 + 4)).length =
      (1088 - (m.length * 8 + 4 + 2) % 1088) % 1088 + 2 := by simp [pad101]
  have hall : ((bytesToBits m ++ [true, true, true, true]) ++ pad101 1088 (m.length * 8 + 4)).length =
      136 * nBlocks m * 8 := by
    rw [List.length_append, hlen, hpl, hk]; omega
  rw [e1088, hlen]
  refine list_ext_getD false (by rw [hall, bytesToBits_length, padBytes_length]) fun i hi => ?_
  rw [hall] at hi
  rw [bytesToBits_getD, padBytes_getD _ _ (by omega), padByte_testBit _ _ _ (by omega)]
  by_cases h1 : i < m.length * 8
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega), bytesToBits_getD,
      if_pos (by omega)]
  · rw [if_neg (by omega)]
    have harith : m.length * 8 + 4 + ((1088 - (m.length * 8 + 4 + 2) % 1088) % 1088 + 2) =
        136 * nBlocks m * 8 := by rw [hk]; omega
    by_cases h2 : i < m.length * 8 + 4
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hL,
        show ([true, true, true, true] : List Bool) = List.replicate 4 true from rfl,
        List.getD_replicate _ (by omega),
        decide_eq_true (show i / 8 = m.length ∧ i % 8 < 5 by omega),
        decide_eq_false (show ¬ (i / 8 + 1 = 136 * nBlocks m ∧ i % 8 = 7) by omega)]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by omega), hlen, pad101_getD]
      by_cases hA : i = m.length * 8 + 4
      · rw [decide_eq_true (show i - (m.length * 8 + 4) = 0 by omega),
          decide_eq_true (show i / 8 = m.length ∧ i % 8 < 5 by omega),
          decide_eq_false (show ¬ (i / 8 + 1 = 136 * nBlocks m ∧ i % 8 = 7) by omega)]
        rfl
      · by_cases hB : i + 1 = 136 * nBlocks m * 8
        · rw [decide_eq_false (show ¬ (i - (m.length * 8 + 4) = 0) by omega),
            decide_eq_true (show i - (m.length * 8 + 4) =
              (1088 - (m.length * 8 + 4 + 2) % 1088) % 1088 + 1 by omega),
            decide_eq_false (show ¬ (i / 8 = m.length ∧ i % 8 < 5) by omega),
            decide_eq_true (show i / 8 + 1 = 136 * nBlocks m ∧ i % 8 = 7 by omega)]
          rfl
        · rw [decide_eq_false (show ¬ (i - (m.length * 8 + 4) = 0) by omega),
            decide_eq_false (show ¬ (i - (m.length * 8 + 4) =
              (1088 - (m.length * 8 + 4 + 2) % 1088) % 1088 + 1) by omega),
            decide_eq_false (show ¬ (i / 8 = m.length ∧ i % 8 < 5) by omega),
            decide_eq_false (show ¬ (i / 8 + 1 = 136 * nBlocks m ∧ i % 8 = 7) by omega)]
          rfl

theorem xorBits_getD {a b : List Bool} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    (xorBits a b).getD i false = (a.getD i false ^^ b.getD i false) := by
  rw [xorBits, List.getD_eq_getElem _ _ (by simp [ha, hb]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]

theorem ofState_zero : List.replicate 1600 false = ofState zeroSt :=
  list_ext_getD false (by rw [List.length_replicate, ofState_length]) fun i hi => by
    rw [List.length_replicate] at hi
    rw [ofState_getD, List.getD_replicate _ hi]
    split_ifs <;> rfl

theorem absorb_step (m : List Octet) (A : St) (b : ℕ) (hb : b < nBlocks m) :
    keccakP (xorBits (ofState A) (slice (bytesToBits (padBytes m)) (b * (1600 - 512)) (1600 - 512) ++
      List.replicate (1600 - (1600 - 512)) false)) =
      ofState (absorbBlock A fun l => laneOf (padBytes m) (17 * b + l.val)) := by
  have e1088 : (1600 - 512 : ℕ) = 1088 := by norm_num
  have e512 : (1600 - 1088 : ℕ) = 512 := by norm_num
  rewrite [e1088, e512, keccakP, absorbBlock]
  suffices hst : toState (xorBits (ofState A) (slice (bytesToBits (padBytes m)) (b * 1088) 1088 ++
      List.replicate 512 false)) = fun x y z => A x y z ^^
        (if h : x.val + 5 * y.val < 17 then (laneOf (padBytes m) (17 * b + (x.val + 5 * y.val))).getLsbD z.val
          else false) by
    rewrite [hst]; rfl
  have hP : (bytesToBits (padBytes m)).length = 136 * nBlocks m * 8 := by
    rw [bytesToBits_length, padBytes_length]
  have hsl : (slice (bytesToBits (padBytes m)) (b * 1088) 1088).length = 1088 :=
    slice_length _ _ _ (by rw [hP]; nlinarith)
  funext x y z
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  unfold toState
  rw [xorBits_getD (by rw [ofState_length]; omega)
    (by rw [List.length_append, hsl, List.length_replicate]; omega), ofState_index]
  congr 1
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by rw [hsl]; omega), getD_slice _ _ _ _ (by omega),
      bytesToBits_getD, laneOf_getLsbD _ _ _ hz,
      show (b * 1088 + (64 * (5 * y.val + x.val) + z.val)) / 8 = 8 * (17 * b + (x.val + 5 * y.val)) + z.val / 8
        by omega,
      show (b * 1088 + (64 * (5 * y.val + x.val) + z.val)) % 8 = z.val % 8 by omega]
  · rw [List.getD_append_right _ _ _ _ (by rw [hsl]; omega), List.getD_replicate _ (by omega)]

theorem foldl_ofState {β : Type} (gL : List Bool → β → List Bool) (gS : St → β → St) :
    ∀ (l : List β), (∀ b ∈ l, ∀ A, gL (ofState A) b = ofState (gS A b)) →
      ∀ A, l.foldl gL (ofState A) = ofState (l.foldl gS A)
  | [], _, _ => by simp only [List.foldl_nil]
  | b :: l, h, A => by
      rewrite [List.foldl_cons, List.foldl_cons, h b List.mem_cons_self A]
      exact foldl_ofState gL gS l (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) _

theorem absorb_eq (m : List Octet) :
    absorb keccakP (1600 - 512) (bytesToBits (padBytes m)) (nBlocks m) =
      ofState (absorbLanes (padLanes m)) := by
  have h := foldl_ofState (fun S i => keccakP (xorBits S (slice (bytesToBits (padBytes m))
      (i * (1600 - 512)) (1600 - 512) ++ List.replicate (1600 - (1600 - 512)) false)))
    (fun A b => absorbBlock A fun l => laneOf (padBytes m) (17 * b + l.val)) (List.range (nBlocks m))
    (fun b hb A => absorb_step m A b (List.mem_range.1 hb)) zeroSt
  rewrite [← ofState_zero] at h
  unfold absorb absorbLanes padLanes
  rewrite [List.foldl_map]
  exact h

theorem bytesToBits_append (a b : List Octet) : bytesToBits (a ++ b) = bytesToBits a ++ bytesToBits b := by
  simp only [bytesToBits, List.flatMap_append]

theorem squeeze_eq : ∀ (k : ℕ) (A : St),
    squeeze keccakP (1600 - 512) k (ofState A) = bytesToBits (outBlocks k A)
  | 0, _ => bytesToBits_nil.symm
  | k + 1, A => by
      rw [squeeze, outBlocks, bytesToBits_append, show (1600 - 512 : ℕ) = 1088 by norm_num,
        ofState_take, keccakP, toState_ofState, ← squeeze_eq k]

theorem bytesToBits_take : ∀ (z : List Octet) (ℓ : ℕ), bytesToBits (z.take ℓ) = (bytesToBits z).take (8 * ℓ)
  | [], _ => by simp [bytesToBits]
  | _ :: _, 0 => bytesToBits_nil
  | x :: z, ℓ + 1 => by
      rw [List.take_succ_cons]
      rw [show bytesToBits (x :: List.take ℓ z) = integerToBits x.val 8 ++ bytesToBits (z.take ℓ) from
        bytesToBits_cons .., show bytesToBits (x :: z) = integerToBits x.val 8 ++ bytesToBits z from
        bytesToBits_cons .., bytesToBits_take z ℓ, List.take_append, integerToBits_length,
        List.take_of_length_le (l := integerToBits x.val 8) (by simp),
        show 8 * (ℓ + 1) - 8 = 8 * ℓ by omega]

theorem outBlocks_length : ∀ (k : ℕ) (A : St), (outBlocks k A).length = 136 * k
  | 0, _ => rfl
  | k + 1, A => by rw [outBlocks, List.length_append, lanesBytes_length, outBlocks_length k]; ring

theorem shake256_bytes (m : List Octet) (ℓ : ℕ) : shake256 (bytesToBits m) ℓ = shakeLanes m ℓ := by
  rewrite [shake256]
  unfold shake256Bits keccakC sponge
  simp only
  rw [padBits, show (bytesToBits (padBytes m)).length / (1600 - 512) = nBlocks m by
      rw [bytesToBits_length, padBytes_length]; norm_num; omega,
    absorb_eq, show 8 * ℓ / (1600 - 512) = ℓ / 136 by
      rw [show (1600 - 512 : ℕ) = 8 * 136 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)],
    squeeze_eq, ← bytesToBits_take, bitsToBytes_bytesToBits, shakeLanes]

theorem shake256_lanes (m : List Octet) {ℓ : ℕ} (h : ℓ ≤ 136) :
    shake256 (bytesToBits m) ℓ = (lanesBytes (stLanes (absorbLanes (padLanes m))) 17).take ℓ := by
  rw [shake256_bytes, shakeLanes]
  obtain ⟨k, hk⟩ : ∃ k, ℓ / 136 + 1 = k + 1 := ⟨_, rfl⟩
  rw [hk, outBlocks, List.take_append_of_le_length (by rw [lanesBytes_length]; omega)]

end Aggregate.Circuit.Rounds.Shake
