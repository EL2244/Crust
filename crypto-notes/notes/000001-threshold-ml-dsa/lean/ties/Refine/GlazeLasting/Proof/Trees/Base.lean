import Refine.Mldsa.Abs
import Rust.Std.Spec
/-! # The order of a level, and numbers in streams -/
namespace Refine.GlazeLasting.Trees
open Rust Finset
open Common (Bytes)
open Mldsa (read)

/-- The index of the node at place p of level l, where the way to the missing leaf takes the side bit l below level l. -/
def ix (bit : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, p => if p < 2 ^ l then 2 * ix bit l p + bit l else 2 * ix bit l (p - 2 ^ l) + (1 - bit l)

variable {bit : ℕ → ℕ}
theorem ix_low {l p} (h : p < 2 ^ l) : ix bit (l + 1) p = 2 * ix bit l p + bit l := by simp [ix, h]
theorem ix_high (l p) : ix bit (l + 1) (p + 2 ^ l) = 2 * ix bit l p + (1 - bit l) := by simp [ix]
theorem ix_lt (hb : ∀ l, bit l ≤ 1) (l p) : ix bit l p < 2 ^ l := by
  induction l generalizing p with
  | zero => simp [ix]
  | succ l ih =>
    have := hb l; have h1 := ih p; have h2 := ih (p - 2 ^ l)
    simp only [ix, pow_succ]; split <;> omega
theorem ix_inj (hb : ∀ l, bit l ≤ 1) {l p q} (hp : p < 2 ^ l) (hq : q < 2 ^ l) (h : ix bit l p = ix bit l q) : p = q := by
  induction l generalizing p q with
  | zero => omega
  | succ l ih =>
    have := hb l
    rw [pow_succ] at hp hq
    simp only [ix] at h
    split at h <;> split at h
    · exact ih ‹_› ‹_› (by omega)
    · omega
    · omega
    · have := ih (p := p - 2 ^ l) (q := q - 2 ^ l) (by omega) (by omega) (by omega); omega
theorem sum_ix {M : Type} [AddCommMonoid M] (hb : ∀ l, bit l ≤ 1) (l) (g : ℕ → M) :
    ∑ p ∈ range (2 ^ l), g (ix bit l p) = ∑ x ∈ range (2 ^ l), g x := by
  refine sum_bij (fun p _ => ix bit l p) (fun p _ => mem_range.2 (ix_lt hb l p))
    (fun p hp q hq h => ix_inj hb (mem_range.1 hp) (mem_range.1 hq) h) (fun x hx => ?_) fun _ _ => rfl
  obtain ⟨p, hp, e⟩ := surj_on_of_inj_on_of_card_le (s := range (2 ^ l)) (t := range (2 ^ l)) (fun p _ => ix bit l p)
    (fun p _ => mem_range.2 (ix_lt hb l p)) (fun p q hp hq h => ix_inj hb (mem_range.1 hp) (mem_range.1 hq) h) le_rfl x hx
  exact ⟨p, hp, e.symm⟩
/-- The bits of a digit of b bits, from the top. -/
def bitOf (b d l : ℕ) : ℕ := d / 2 ^ (b - 1 - l) % 2
theorem bitOf_le (b d l) : bitOf b d l ≤ 1 := by unfold bitOf; omega
theorem ix_zero {b d l} (hd : d < 2 ^ b) (hl : l ≤ b) : ix (bitOf b d) l 0 = d / 2 ^ (b - l) := by
  induction l with
  | zero => simp [ix, Nat.div_eq_of_lt hd]
  | succ l ih =>
    rw [ix_low (by positivity), ih (by omega), bitOf, show b - l = b - (l + 1) + 1 by omega, show b - 1 - l = b - (l + 1) by omega,
      pow_succ, ← Nat.div_div_eq_div_mul]
    omega
theorem xor_one (x b : ℕ) (hb : b ≤ 1) : (2 * x + b) ^^^ 1 = 2 * x + (1 - b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · rw [Nat.xor_one_of_even (by simp)]
  · rw [Nat.xor_one_of_odd (by simp)]; simp
/-- A sum over places, by groups of four. -/
theorem sum_fours {M : Type} [AddCommMonoid M] (t : ℕ) (g : ℕ → M) :
    ∑ l ∈ range 4, ∑ s ∈ range t, g (4 * s + l) = ∑ q ∈ range (4 * t), g q := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sum_range_succ (n := t), sum_add_distrib, ih]
    rw [show 4 * (t + 1) = 4 * t + 4 by ring, sum_range_add]

theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => simp only [List.cons_append, number_cons, ih, List.length_cons]; ring
theorem read_length (f : ℕ → Fin 256) (i n) : (read f i n).length = n := by simp [Mldsa.read]
theorem read_add (f : ℕ → Fin 256) (i m n) : read f i (m + n) = read f i m ++ read f (i + m) n := by
  apply List.ext_getElem (by simp [Mldsa.read])
  intro j h1 h2
  simp only [Mldsa.read, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split
  · rfl
  · congr 1; omega
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp)
theorem le_read (f : ℕ → Fin 256) (i n) : le n (number (read f i n)) = read f i n := by
  conv_lhs => rw [← read_length f i n]
  rw [read_length]; conv_lhs => enter [1]; rw [← read_length f i n]
  exact le_number _
theorem read_four (f : ℕ → Fin 256) (i) : ((List.range 4).flatMap fun w => le 8 (number (read f (i + 8 * w) 8))) = read f i 32 := by
  simp only [le_read, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (32 : ℕ) = 8 + 8 + 8 + 8 from rfl, read_add, read_add, read_add]
  simp
theorem bytes_four (x : Bytes) (h : 32 ≤ x.length) : ((List.range 4).flatMap fun w => le 8 (number ((x.drop (8 * w)).take 8))) = x.take 32 := by
  have e (w) (hw : w < 4) : le 8 (number ((x.drop (8 * w)).take 8)) = (x.drop (8 * w)).take 8 := by
    have := le_number ((x.drop (8 * w)).take 8)
    rwa [List.length_take, List.length_drop, min_eq_left (by omega)] at this
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), show (32 : ℕ) = 8 + 8 + 8 + 8 from rfl, List.take_add, List.take_add, List.take_add]
  simp

/-- The top bit of a word. -/
theorem top_bit {x : ℕ} (h : x < 2 ^ 64) : x.testBit 63 = decide (2 ^ 63 ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; congr 1; apply propext; omega
theorem shr_top {x : ℕ} (h : x < 2 ^ 64) : x >>> 63 = if x.testBit 63 then 1 else 0 := by
  rw [top_bit h, Nat.shiftRight_eq_div_pow]; split <;> simp_all <;> omega
end Refine.GlazeLasting.Trees
