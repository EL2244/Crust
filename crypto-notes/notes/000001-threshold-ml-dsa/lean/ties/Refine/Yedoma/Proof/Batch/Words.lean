import Refine.Yedoma.Statement.Points
import Refine.SeedEngine.Proof.Wire
/-! # Bits of lists of words -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Rust Refine.Yedoma.Points
open Refine.SeedEngine (bit)
open Refine.SeedEngine.Proof (bit_eq ext_bits)

theorem packed_length (n f) : (packed n f).length = n := by simp [packed]
theorem sum_bits (g : ℕ → Bool) (n : ℕ) : ∑ i ∈ Finset.range n, (g i).toNat * 2 ^ i < 2 ^ n ∧
    ∀ j, (∑ i ∈ Finset.range n, (g i).toNat * 2 ^ i).testBit j = (decide (j < n) && g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hb : (g n).toNat ≤ 1 := Bool.toNat_le _
    refine ⟨by have := Nat.mul_le_mul_right (2 ^ n) hb; have := ih.1; rw [pow_succ]; omega, fun j => ?_⟩
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ ih.1]
    split
    · next h => rw [ih.2]; simp [h, show j < n + 1 by omega]
    · next h =>
      by_cases e : j = n
      · subst e; cases g j <;> simp
      · have : (g n).toNat < 2 ^ (j - n) := lt_of_le_of_lt hb (Nat.one_lt_two_pow (by omega))
        rw [Nat.testBit_lt_two_pow this]; simp [show ¬ j < n + 1 by omega]
theorem bit_past (l : List U64) (i : ℕ) (h : 64 * l.length ≤ i) : bit l i = false := by
  rw [bit_eq, getElem!_neg l _ (by omega)]; simp [show (default : U64).val = 0 from rfl]
theorem bit_packed (n f) (i : ℕ) (h : i < 64 * n) : bit (packed n f) i = f i := by
  have hn : i / 64 < n := by omega
  rw [bit_eq, getElem!_pos _ _ (by rwa [packed_length])]
  simp only [packed, List.getElem_map, List.getElem_range]
  have s := sum_bits (fun j => f (64 * (i / 64) + j)) 64
  show (BitVec.ofNat 64 _).toNat.testBit _ = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.1, s.2]
  simp [Nat.mod_lt, Nat.div_add_mod]
theorem eq_packed {l : List U64} {n f} (hl : l.length = n) (h : ∀ i < 64 * n, bit l i = f i) : l = packed n f :=
  ext_bits (by rw [hl, packed_length]) fun i hi => by rw [hl] at hi; rw [h i hi, bit_packed _ _ _ hi]
theorem bit_zeros (n i : ℕ) : bit (.replicate n 0#u64) i = false := by
  rw [bit_eq]
  by_cases h : i / 64 < n
  · rw [getElem!_pos _ _ (by simpa using h)]; simp
  · rw [getElem!_neg _ _ (by simpa using h)]; simp [show (default : U64).val = 0 from rfl]
theorem bit_slice (l : List U64) (a b i : ℕ) (h : i < 64 * (b - a)) : bit (l.slice a b) i = bit l (64 * a + i) := by
  rw [bit_eq, bit_eq, show (64 * a + i) / 64 = a + i / 64 by omega, show (64 * a + i) % 64 = i % 64 by omega]
  congr 2
  simp [List.slice, List.getElem!_eq_getElem?_getD, show i / 64 < b - a by omega]
theorem bit_setSlice (l s : List U64) (a i : ℕ) (h : a + s.length ≤ l.length) :
    bit (l.setSlice! a s) i = if 64 * a ≤ i ∧ i < 64 * (a + s.length) then bit s (i - 64 * a) else bit l i := by
  rw [bit_eq, bit_eq, bit_eq]
  split
  · next c =>
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, show (i - 64 * a) / 64 = i / 64 - a by omega,
      show (i - 64 * a) % 64 = i % 64 by omega]
  · next c =>
    by_cases d : i / 64 < a
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ d]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
/-- Plane c takes new words. -/
theorem bit_plane (l s : List U64) (A c c' t : ℕ) (h : c * A + A ≤ l.length) (hs : s.length = A) (ht : t < 64 * A) :
    bit (l.setSlice! (c * A) s) (64 * (c' * A) + t) = if c' = c then bit s t else bit l (64 * (c' * A) + t) := by
  rw [bit_setSlice _ _ _ _ (by omega), hs]
  rcases Nat.lt_trichotomy c' c with d | d | d
  · have := Nat.mul_le_mul_right A (show c' + 1 ≤ c from d)
    rw [Nat.succ_mul] at this
    rw [if_neg (by omega), if_neg (by omega)]
  · subst d; rw [if_pos (by omega), if_pos rfl]; congr 1; omega
  · have := Nat.mul_le_mul_right A (show c + 1 ≤ c' from d)
    rw [Nat.succ_mul] at this
    rw [if_neg (by omega), if_neg (by omega)]
/-- One bit joins the word that holds place p. -/
theorem bit_or (l : List U64) (p : ℕ) (x y : U64) (b : Bool) (hp : p / 64 < l.length) (hx : x.val = b.toNat <<< (p % 64) % U64.size)
    (hy : y.val = (l[p / 64]).val ||| x.val) (i : ℕ) : bit (l.set (p / 64) y) i = (bit l i || (decide (i = p) && b)) := by
  rw [SeedEngine.Proof.Copy.bit_set _ _ _ hp]
  split
  · next c =>
    have hb : x.val.testBit (i % 64) = (decide (i = p) && b) := by
      rw [hx, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      have : i % 64 < 64 := Nat.mod_lt _ (by decide)
      by_cases e : i = p
      · subst e; cases b <;> simp [this]
      · by_cases d : p % 64 ≤ i % 64
        · have : b.toNat < 2 ^ (i % 64 - p % 64) := lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega))
          simp [Nat.testBit_lt_two_pow this, e]
        · simp [d, e]
    rw [hy, Nat.testBit_or, hb, bit_eq, c, getElem!_pos l _ hp]
  · next c => have : i ≠ p := fun e => c (e ▸ rfl); simp [this]
/-- A vector is fixed by its lanes, plane by plane. -/
theorem eq_planar {l : List U64} {m n f} (hl : l.length = m * upTo n 64)
    (h : ∀ c < m, ∀ t < 64 * upTo n 64, bit l (64 * (c * upTo n 64) + t) = (decide (t < n) && f c t)) : l = planar m n f := by
  unfold planar
  generalize upTo n 64 = w at *
  refine eq_packed hl fun i hi => ?_
  have hw : 0 < 64 * w := Nat.pos_of_ne_zero fun e => by rw [show w = 0 by omega] at hi; simp at hi
  have := h (i / (64 * w)) (by rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_left_comm]; exact hi) (i % (64 * w)) (Nat.mod_lt _ hw)
  rw [show 64 * (i / (64 * w) * w) + i % (64 * w) = i by rw [Nat.mul_comm (i / _), ← Nat.mul_assoc, Nat.div_add_mod]] at this
  simpa using this

end Refine.Yedoma.Proof.Batch
