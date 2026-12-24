import Aggregate.Circuit.Proof.Encoding.Top
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Nibbles
/-! # Bytes of words and sign multisets of challenges

This module reads 64-bit words as bytes, low byte first, which is the order in which Keccak reads a lane, and it
concatenates the bytes of a run of words. It also defines the multiset of (position, sign) pairs of a challenge
polynomial c, with one entry for each coefficient equal to 1 or -1. Lemmas give the lengths of these byte lists and
each byte in terms of the word's bits. These tools serve the reading of a slot in section 2 of specs/aggregate-inner-proof.md. -/

namespace Aggregate.Circuit.Compact

open Aggregate.Circuit

/-- The eight bytes of the word `w`, low byte first. This is the order in which Keccak reads a lane. -/
def wordBytes (w : W) : List Octet := integerToBytes w.toNat 8
/-- The bytes of the words `f 0` to `f (n - 1)`, taken in order. Each word gives its eight bytes, low byte first. -/
def lanesBytes (f : ℕ → W) (n : ℕ) : List Octet := (List.range n).flatMap fun g => wordBytes (f g)

/-- The multiset that holds `(n, false)` for each position `n` where `a n` is true. It also holds `(n, true)` for each
position `n` where `b n` is true. -/
def pairs (a b : Fin 256 → Bool) : Multiset (Fin 256 × Bool) :=
  (Finset.univ.filter fun n => a n = true).val.map (fun n => (n, false)) +
  (Finset.univ.filter fun n => b n = true).val.map (fun n => (n, true))

/-- The (position, sign) multiset of a challenge polynomial `c`. Each position with coefficient 1 appears with `false`.
Each position with coefficient -1 appears with `true`. -/
def pairsOf (c : Poly) : Multiset (Fin 256 × Bool) := pairs (fun n => decide (c n = 1)) (fun n => decide (c n = -1))

theorem integerToBytes_length (x n : ℕ) : (integerToBytes x n).length = n := by
  induction n generalizing x with
  | zero => rw [integerToBytes]; rfl
  | succ n ih => simp [integerToBytes, ih]

theorem integerToBytes_getD (x n b : ℕ) (hb : b < n) :
    ((integerToBytes x n).getD b 0).val = x / 256 ^ b % 256 := by
  induction n generalizing x b with
  | zero => omega
  | succ n ih =>
    cases b with
    | zero => simp [integerToBytes, Fin.ofNat]
    | succ b =>
      simp only [integerToBytes, List.getD_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem wordBytes_getD (w : W) (b : ℕ) (hb : b < 8) :
    ((wordBytes w).getD b 0).val =
      (w.getLsbD (8 * b)).toNat + 2 * (w.getLsbD (8 * b + 1)).toNat + 4 * (w.getLsbD (8 * b + 2)).toNat +
      8 * (w.getLsbD (8 * b + 3)).toNat + 16 * (w.getLsbD (8 * b + 4)).toNat +
      32 * (w.getLsbD (8 * b + 5)).toNat + 64 * (w.getLsbD (8 * b + 6)).toNat +
      128 * (w.getLsbD (8 * b + 7)).toNat := by
  rw [wordBytes, integerToBytes_getD _ _ _ hb]
  have h : 256 ^ b = 2 ^ (8 * b) := by rw [pow_mul]; norm_num
  simp only [BitVec.getLsbD, Nat.toNat_testBit, h, pow_add, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (8 * b) = m
  omega

theorem lanesBytes_length (f : ℕ → W) (n : ℕ) : (lanesBytes f n).length = n * 8 := by
  rw [lanesBytes, flatMap_length_const _ (fun g => wordBytes (f g)) 8 (fun _ _ => integerToBytes_length _ _)]
  simp

theorem lanesBytes_getD (f : ℕ → W) (n p : ℕ) (hp : p < n * 8) :
    (lanesBytes f n).getD p 0 = (wordBytes (f (p / 8))).getD (p % 8) 0 := by
  have a := slice_flatMap (List.range n) (fun g => wordBytes (f g)) 8
    (fun _ _ => integerToBytes_length _ _) (p / 8) (by simp; omega)
  simp only [List.getElem_range] at a
  rw [← a, getD_slice _ _ _ _ (by omega), lanesBytes]
  congr 1; omega

theorem ext_getD (a b : List Octet) (hl : a.length = b.length)
    (h : ∀ p < a.length, (a.getD p 0).val = (b.getD p 0).val) : a = b := by
  refine List.ext_getElem hl fun p h1 h2 => Fin.ext ?_
  have := h p h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem mem_pairs (a b : Fin 256 → Bool) (n : Fin 256) :
    ((n, false) ∈ pairs a b ↔ a n = true) ∧ ((n, true) ∈ pairs a b ↔ b n = true) := by
  simp [pairs]

end Aggregate.Circuit.Compact
