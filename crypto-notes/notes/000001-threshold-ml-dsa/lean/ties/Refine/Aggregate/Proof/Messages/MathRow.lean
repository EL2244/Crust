import Aggregate.Outer.Proof.MessageClaim.Top

open Finset Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Codes

variable {E : Type} [Field E]

def setSum (f : ℕ → E) (x : W) : E := ∑ b ∈ range 64, if x.getLsbD b then f b else 0

def rowBits (r : ℕ → E) (b : ℕ) : E := eqN 6 r b

def rowIdx (r : ℕ → E) (x : ℕ) : E := eqN 7 (fun i => r (13 + i)) 0 * eqN 6 (fun i => r (7 + i)) x

def rowWords (r : ℕ → E) (i : ℕ) : E :=
  if i < 9 then r 6 * rowIdx r (8 + i) else if i < 26 then r 6 * rowIdx r (32 + i - 9)
  else (1 + r 6) * rowIdx r 2

def rowAt (words bits : ℕ → E) (w : ℕ → W) : E := ∑ i ∈ range 27, words i * setSum bits (w i)

@[simp] theorem setSum_zero' (f : ℕ → E) : setSum f 0#64 = 0 := by simp [setSum]

theorem setSum_congr {f g : ℕ → E} (h : ∀ b < 64, f b = g b) (x : W) : setSum f x = setSum g x :=
  sum_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem rowAt_congr {words words' bits bits' : ℕ → E} {w w' : ℕ → W} (h1 : ∀ i < 27, words i = words' i)
    (h2 : ∀ b < 64, bits b = bits' b) (h3 : ∀ i < 27, w i = w' i) :
    rowAt words bits w = rowAt words' bits' w' :=
  sum_congr rfl fun i hi => by rw [h1 i (mem_range.1 hi), h3 i (mem_range.1 hi), setSum_congr h2]

theorem rowAt_zero (words bits : ℕ → E) (w : ℕ → W) (h : ∀ i < 27, w i = 0) : rowAt words bits w = 0 :=
  sum_eq_zero fun i hi => by simp [h i (mem_range.1 hi)]

def Lowest (w : W) (t : ℕ) : Prop := t < 64 ∧ w.getLsbD t = true ∧ ∀ b < t, w.getLsbD b = false

theorem exists_lowest (w : W) (h : w ≠ 0) : ∃ t, Lowest w t := by
  have : ∃ t, w.getLsbD t = true := by
    by_contra hn
    exact h (BitVec.eq_of_getLsbD_eq fun i _ => by simpa using fun hi => hn ⟨i, hi⟩)
  refine ⟨Nat.find this, BitVec.lt_of_getLsbD (Nat.find_spec this), Nat.find_spec this, fun b hb => ?_⟩
  simpa using Nat.find_min this hb

theorem nat_pred_bit (N t b : ℕ) (h1 : N.testBit t = true) (h0 : ∀ b < t, N.testBit b = false) :
    (N.testBit b && (N - 1).testBit b) = (N.testBit b && decide (b ≠ t)) := by
  have hm : N % 2 ^ (t + 1) = 2 ^ t := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i t with h | h | h
    · simp [h0 i h, show t ≠ i by omega]
    · subst h; simp [h1]
    · simp [show ¬ i < t + 1 by omega, show t ≠ i by omega]
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have hs : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; omega
  have hN : N = 2 ^ (t + 1) * (N / 2 ^ (t + 1)) + 2 ^ t := by rw [← hm]; exact (Nat.div_add_mod _ _).symm
  generalize N / 2 ^ (t + 1) = a at hN
  have hN' : N - 1 = 2 ^ (t + 1) * a + (2 ^ t - 1) := by omega
  rcases Nat.lt_trichotomy b t with h | h | h
  · simp [h0 b h]
  · subst h
    rw [hN', Nat.testBit_two_pow_mul_add _ (by omega)]
    simp
  · have e1 : (N - 1).testBit b = a.testBit (b - (t + 1)) := by
      rw [hN', Nat.testBit_two_pow_mul_add _ (by omega), if_neg (by omega)]
    have e2 : N.testBit b = a.testBit (b - (t + 1)) := by
      rw [hN, Nat.testBit_two_pow_mul_add _ (by omega), if_neg (by omega)]
    simp [e1, e2, show b ≠ t by omega]

theorem toNat_pred (w : W) (h : w ≠ 0) : (w - 1).toNat = w.toNat - 1 := by
  have h0 : w.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have := w.isLt
  rw [BitVec.toNat_sub]
  simp
  omega

theorem and_pred_bit {w : W} {t : ℕ} (h : Lowest w t) (b : ℕ) :
    (w &&& (w - 1)).getLsbD b = (w.getLsbD b && decide (b ≠ t)) := by
  have h0 : w ≠ 0 := fun e => by have := h.2.1; simp [e] at this
  rw [BitVec.getLsbD_and, ← BitVec.testBit_toNat, ← BitVec.testBit_toNat, toNat_pred w h0]
  exact nat_pred_bit _ t b h.2.1 h.2.2

theorem setSum_step (f : ℕ → E) {w : W} {t : ℕ} (h : Lowest w t) :
    setSum f w = f t + setSum f (w &&& (w - 1)) := by
  unfold setSum
  rw [← add_sum_erase _ _ (mem_range.2 h.1), ← add_sum_erase (range 64) _ (mem_range.2 h.1)]
  simp only [and_pred_bit h, h.2.1, if_true, ne_eq, not_true, decide_false, Bool.and_false,
    Bool.false_eq_true, if_false, zero_add]
  congr 1
  exact sum_congr rfl fun b hb => by simp [ne_of_mem_erase hb]

theorem and_pred_lt {w : W} (h : w ≠ 0) : (w &&& (w - 1)).toNat < w.toNat := by
  have h0 : w.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have : (w &&& (w - 1)).toNat ≤ (w - 1).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  rw [toNat_pred w h] at this
  omega

def nib (x : ℕ → E) (v : ℕ) : E := ∑ b ∈ range 4, if v.testBit b then x b else 0

@[simp] theorem nib_zero (x : ℕ → E) : nib x 0 = 0 := by simp [nib]

theorem nib_step (x : ℕ → E) (b v : ℕ) (hb : b < 4) (hv : v < 2 ^ b) :
    nib x (2 ^ b + v) = nib x v + x b := by
  interval_cases b <;> simp only [Nat.reducePow] at hv ⊢ <;> interval_cases v <;>
    simp [nib, sum_range_succ, Nat.testBit]

def nibble (w : W) (p : ℕ) : ℕ := ((w >>> (4 * p)) &&& 15).toNat

theorem nibble_lt (w : W) (p : ℕ) : nibble w p < 16 := by
  unfold nibble
  rw [BitVec.toNat_and]
  exact Nat.lt_succ_of_le Nat.and_le_right

theorem nibble_bit (w : W) (p b : ℕ) (hb : b < 4) : (nibble w p).testBit b = w.getLsbD (4 * p + b) := by
  unfold nibble
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have : (15 : W).getLsbD b = true := by interval_cases b <;> rfl
  rw [this, Bool.and_true]

theorem sum_range_mul' (f : ℕ → E) (a n : ℕ) :
    ∑ j ∈ range (a * n), f j = ∑ p ∈ range n, ∑ b ∈ range a, f (a * p + b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

def nibTab (c : E) (bits : ℕ → E) (p v : ℕ) : E := nib (fun b => c * bits (4 * p + b)) v

theorem sum_nibTab (c : E) (bits : ℕ → E) (w : W) :
    ∑ p ∈ range 16, nibTab c bits p (nibble w p) = c * setSum bits w := by
  rw [setSum, show range 64 = range (4 * 16) from rfl, sum_range_mul', mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [nibTab, nib, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [nibble_bit w p b (mem_range.1 hb)]
  split_ifs <;> simp

variable [CharP E 2]

theorem setSum_xor (f : ℕ → E) (x y : W) : setSum f (x ^^^ y) = setSum f x + setSum f y := by
  unfold setSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [BitVec.getLsbD_xor]
  cases x.getLsbD b <;> cases y.getLsbD b <;> simp [CharTwo.add_self_eq_zero]

theorem rowAt_xor (words bits : ℕ → E) (v w : ℕ → W) :
    rowAt words bits (fun i => v i ^^^ w i) = rowAt words bits v + rowAt words bits w := by
  simp only [rowAt, setSum_xor, mul_add, sum_add_distrib]

theorem eqN_row (r : ℕ → E) (i b : ℕ) (hi : i < 27) (hb : b < 64) :
    eqN 20 r (b + 64 * crOf i + 128 * idxOf i) = rowWords r i * rowBits r b := by
  have hc : crOf i < 2 ^ 1 := by unfold crOf; split_ifs <;> omega
  have hx : idxOf i < 2 ^ 6 := by unfold idxOf; split_ifs <;> omega
  have e1 := eqN_add 6 14 r b (crOf i + 2 ^ 1 * idxOf i) hb
  have e2 := eqN_add 1 13 (fun k => r (6 + k)) (crOf i) (idxOf i) hc
  have e3 := eqN_add 6 7 (fun k => r (6 + (1 + k))) (idxOf i) 0 hx
  have c1 : eqN 6 (fun k => r (6 + (1 + k))) (idxOf i) = eqN 6 (fun k => r (7 + k)) (idxOf i) :=
    eqN_congr (fun k _ => by rw [show 6 + (1 + k) = 7 + k by omega]) _
  have c2 : eqN 7 (fun k => r (6 + (1 + (6 + k)))) 0 = eqN 7 (fun k => r (13 + k)) 0 :=
    eqN_congr (fun k _ => by rw [show 6 + (1 + (6 + k)) = 13 + k by omega]) _
  rw [show b + 64 * crOf i + 128 * idxOf i = b + 2 ^ 6 * (crOf i + 2 ^ 1 * idxOf i) by ring]
  rw [mul_zero, add_zero, c1, c2] at e3
  refine e1.trans ?_
  rw [show (14 : ℕ) = 1 + 13 from rfl, e2, show (13 : ℕ) = 6 + 7 from rfl, e3]
  unfold rowWords rowIdx rowBits crOf idxOf
  split_ifs with h1 h2 h2
  · simp [eqN]; ring
  · rw [show 32 + i - 9 = 23 + i by omega]; simp [eqN]; ring
  · omega
  · simp [eqN, CharTwo.sub_eq_add]; ring

theorem msgAt_eq (w : ℕ → W) (r : ℕ → E) : msgAt w r = rowAt (rowWords r) (rowBits r) w := by
  unfold msgAt rowAt setSum
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  split_ifs
  · exact eqN_row r i b (mem_range.1 hi) (mem_range.1 hb)
  · simp

end Refine.Aggregate.Codes
