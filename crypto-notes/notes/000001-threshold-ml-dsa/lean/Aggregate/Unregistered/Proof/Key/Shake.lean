import Aggregate.Circuit.Proof.Shake.Lane
import Aggregate.Unregistered.Statement.Key.Fips

namespace Aggregate.Circuit.Unregistered
open Aggregate.Circuit Aggregate.Circuit.Rounds

def shake128Bits (M : List Bool) (d : ℕ) : List Bool := Shake.keccakC 256 (M ++ [true, true, true, true]) d

theorem shake128_form (M : List Bool) (ℓ : ℕ) : shake128 M ℓ = bitsToBytes (shake128Bits M (8 * ℓ)) := by
  delta shake128; rewrite [Seal.wrap_eq]
  exact (Shake.octets_lib _).trans (congrArg _ (Shake.keccakC_lib 256 _ _ (by decide)).symm)

theorem coeffFromThreeBytes_form (b0 b1 b2 : Octet) : coeffFromThreeBytes b0 b1 b2 =
    let b2' := if b2.val > 127 then b2.val - 128 else b2.val
    let z : ℕ := 2 ^ 16 * b2' + 2 ^ 8 * b1.val + b0.val
    if (z : ℤ) < q then some z else none := by
  have e (z : ℕ) : (if h : z < 8380417 then some (⟨z, h⟩ : Fin 8380417) else none).map (·.val) =
      if (z : ℤ) < q then some z else none := by
    unfold q; split <;> split <;> first | rfl | omega
  delta coeffFromThreeBytes
  simp only [Standards.Fips204.CoeffFromThreeBytes, BitVec.toNat_ofFin]
  split <;> exact e _

attribute [eqns shake128_form] shake128
attribute [eqns coeffFromThreeBytes_form] coeffFromThreeBytes

end Aggregate.Circuit.Unregistered

namespace Aggregate.Circuit.Unregistered.Sh

open Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Rounds.Shake

attribute [local irreducible] keccakF

def padBit (seed : List Octet) (i : ℕ) : Bool :=
  if i < 272 then (seed.getD (i / 8) 0).val.testBit (i % 8) else decide (i < 277 ∨ i = 1343)

def first (seed : List Octet) : St := fun x y s => padBit seed (64 * (5 * y.val + x.val) + s.val)

def stAt (seed : List Octet) (u : ℕ) : St := keccakF^[u + 1] (first seed)

def sbit (seed : List Octet) (i : ℕ) : Bool := (ofState (stAt seed (i / 1344))).getD (i % 1344) false

theorem pad_length : (pad101 1344 276).length = 1068 := by
  rw [pad101, List.length_cons, List.length_append, List.length_replicate, List.length_singleton]

theorem absorb_one (seed : List Octet) (h : seed.length = 34) :
    absorb keccakP 1344 ((bytesToBits seed ++ [true, true, true, true]) ++ pad101 1344 276) 1 =
      ofState (stAt seed 0) := by
  have hL : (bytesToBits seed).length = 272 := by rw [bytesToBits_length, h]
  have hl4 : (bytesToBits seed ++ [true, true, true, true]).length = 276 := by simp [hL]
  have hpl : (pad101 1344 276).length = 1068 := pad_length
  set P := (bytesToBits seed ++ [true, true, true, true]) ++ pad101 1344 276 with hP
  have hPl : P.length = 1344 := by rw [hP, List.length_append, hl4, hpl]
  have hsl : (slice P (0 * 1344) 1344).length = 1344 := slice_length _ _ _ (by omega)
  have hst : toState (xorBits (List.replicate 1600 false) (slice P (0 * 1344) 1344 ++
      List.replicate (1600 - 1344) false)) = first seed := by
    funext x y z
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    unfold toState first
    generalize hi : 64 * (5 * y.val + x.val) + z.val = i
    have hi' : i < 1600 := by omega
    rw [xorBits_getD (by rw [List.length_replicate]; omega)
      (by rw [List.length_append, hsl, List.length_replicate]; omega), List.getD_replicate _ hi', Bool.false_xor]
    unfold padBit
    by_cases h1 : i < 1344
    · rw [List.getD_append _ _ _ _ (by rw [hsl]; omega), getD_slice _ _ _ _ h1, Nat.zero_mul, Nat.zero_add, hP]
      by_cases h2 : i < 272
      · rw [if_pos h2, List.append_assoc, List.getD_append _ _ _ _ (by omega), bytesToBits_getD]
      · rw [if_neg h2]
        by_cases h3 : i < 276
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hL,
            show ([true, true, true, true] : List Bool) = List.replicate 4 true from rfl,
            List.getD_replicate _ (by omega), decide_eq_true (by omega)]
        · rw [List.getD_append_right _ _ _ _ (by omega), hl4, pad101_getD, ← Bool.decide_or]
          exact decide_eq_decide.2 (by omega)
    · rw [List.getD_append_right _ _ _ _ (by rw [hsl]; omega), List.getD_replicate _ (by omega), if_neg (by omega),
        decide_eq_false (by omega)]
  unfold absorb
  rw [show List.range 1 = [0] from rfl, List.foldl_cons, List.foldl_nil, keccakP, hst]
  rfl

theorem squeeze_getD : ∀ (k : ℕ) (A : St) (i : ℕ), i < k * 1344 →
    (squeeze keccakP 1344 k (ofState A)).getD i false = (ofState (keccakF^[i / 1344] A)).getD (i % 1344) false
  | 0, _, i, h => by omega
  | k + 1, A, i, h => by
      have hl : ((ofState A).take 1344).length = 1344 := by rw [List.length_take, ofState_length]; rfl
      rw [squeeze]
      by_cases h1 : i < 1344
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h1,
          ← List.getD_eq_getElem?_getD, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Function.iterate_zero_apply]
      · rw [List.getD_append_right _ _ _ _ (by omega), hl, keccakP, toState_ofState,
          squeeze_getD k _ _ (by omega), show i / 1344 = (i - 1344) / 1344 + 1 by omega,
          show i % 1344 = (i - 1344) % 1344 by omega, Function.iterate_succ_apply]

theorem bits_spec (seed : List Octet) (h : seed.length = 34) (d : ℕ) :
    (shake128Bits (bytesToBits seed) d).length = d ∧
      ∀ i < d, (shake128Bits (bytesToBits seed) d).getD i false = sbit seed i := by
  have hl4 : (bytesToBits seed ++ [true, true, true, true]).length = 276 := by simp [bytesToBits_length, h]
  have hpl : (pad101 1344 276).length = 1068 := pad_length
  have hd := Nat.lt_div_mul_add (a := d) (b := 1344) (by norm_num)
  unfold shake128Bits keccakC sponge
  simp only
  rw [show (1600 - 256 : ℕ) = 1344 by norm_num, hl4, List.length_append, hl4, hpl,
    show (276 + 1068) / 1344 = 1 by norm_num, absorb_one seed h]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [List.length_take, squeeze_length _ (by norm_num) _ _ (ofState_length _), Nat.min_eq_left]
    rw [Nat.succ_mul]; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD,
      squeeze_getD _ _ _ (by rw [Nat.succ_mul]; omega), sbit, stAt, stAt, ← Function.iterate_add_apply]

theorem byte_bit (seed : List Octet) (h : seed.length = 34) (ℓ p j : ℕ) (hp : p < ℓ) (hj : j < 8) :
    ((shake128 (bytesToBits seed) ℓ).getD p 0).val.testBit j = sbit seed (8 * p + j) := by
  obtain ⟨hl, hb⟩ := bits_spec seed h (8 * ℓ)
  have e := bytesToBits_getD (shake128 (bytesToBits seed) ℓ) (8 * p + j)
  rw [show (8 * p + j) / 8 = p by omega, show (8 * p + j) % 8 = j by omega] at e
  rw [← e, shake128, bytesToBits_bitsToBytes _ ℓ (by rw [hl]; ring), hb _ (by omega)]

theorem byte_sum : ∀ b : Octet, b.val = (b.val.testBit 0).toNat + 2 * (b.val.testBit 1).toNat +
    4 * (b.val.testBit 2).toNat + 8 * (b.val.testBit 3).toNat + 16 * (b.val.testBit 4).toNat +
    32 * (b.val.testBit 5).toNat + 64 * (b.val.testBit 6).toNat + 128 * (b.val.testBit 7).toNat := by
  decide +kernel

theorem byte_low : ∀ b : Octet, (if b.val > 127 then b.val - 128 else b.val) = (b.val.testBit 0).toNat +
    2 * (b.val.testBit 1).toNat + 4 * (b.val.testBit 2).toNat + 8 * (b.val.testBit 3).toNat +
    16 * (b.val.testBit 4).toNat + 32 * (b.val.testBit 5).toNat + 64 * (b.val.testBit 6).toNat := by
  decide +kernel

def dnum (f : ℕ → Bool) (a : ℕ) : ℕ := ∑ e ∈ Finset.range 23, (f (24 * a + e)).toNat * 2 ^ e

theorem draw_eq (seed : List Octet) (h : seed.length = 34) (a : ℕ) :
    draw seed a = if 8380417 ≤ dnum (sbit seed) a then none else some (dnum (sbit seed) a) := by
  have hb := fun p j (hp : p < 3) (hj : j < 8) => byte_bit seed h (3 * (a + 1)) (3 * a + p) j (by omega) hj
  unfold draw
  rewrite [coeffFromThreeBytes]
  simp only
  generalize shake128 (bytesToBits seed) (3 * (a + 1)) = s at hb ⊢
  have e : 2 ^ 16 * (if (s.getD (3 * a + 2) 0).val > 127 then (s.getD (3 * a + 2) 0).val - 128
      else (s.getD (3 * a + 2) 0).val) + 2 ^ 8 * (s.getD (3 * a + 1) 0).val + (s.getD (3 * a) 0).val =
      dnum (sbit seed) a := by
    have h0 : ∀ j < 8, (s.getD (3 * a) 0).val.testBit j = sbit seed (24 * a + j) := fun j hj => by
      have := hb 0 j (by omega) hj
      rwa [Nat.add_zero, show 8 * (3 * a) + j = 24 * a + j by omega] at this
    have h1 : ∀ j < 8, (s.getD (3 * a + 1) 0).val.testBit j = sbit seed (24 * a + (8 + j)) := fun j hj => by
      have := hb 1 j (by omega) hj
      rwa [show 8 * (3 * a + 1) + j = 24 * a + (8 + j) by omega] at this
    have h2 : ∀ j < 8, (s.getD (3 * a + 2) 0).val.testBit j = sbit seed (24 * a + (16 + j)) := fun j hj => by
      have := hb 2 j (by omega) hj
      rwa [show 8 * (3 * a + 2) + j = 24 * a + (16 + j) by omega] at this
    rw [byte_low, byte_sum (s.getD (3 * a + 1) 0), byte_sum (s.getD (3 * a) 0)]
    simp only [h0 0 (by omega), h0 1 (by omega), h0 2 (by omega), h0 3 (by omega), h0 4 (by omega), h0 5 (by omega),
      h0 6 (by omega), h0 7 (by omega), h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
      h1 4 (by omega), h1 5 (by omega), h1 6 (by omega), h1 7 (by omega), h2 0 (by omega), h2 1 (by omega),
      h2 2 (by omega), h2 3 (by omega), h2 4 (by omega), h2 5 (by omega), h2 6 (by omega)]
    simp only [dnum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reducePow]
    ring
  rw [e]
  by_cases hq : 8380417 ≤ dnum (sbit seed) a
  · rw [if_pos hq, if_neg (by unfold q; omega)]
  · rw [if_neg hq, if_pos (by unfold q; omega)]

end Aggregate.Circuit.Unregistered.Sh
