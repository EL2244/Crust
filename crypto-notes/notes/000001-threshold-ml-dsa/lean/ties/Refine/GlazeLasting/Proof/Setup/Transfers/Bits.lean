import Refine.GlazeLasting.Statement.SetupBits
import Rust.Std.Spec
/-! # Words and bytes as bits -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset
open Common (Bytes)

theorem two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
theorem add_self2 (x : ZMod 2) : x + x = 0 := by revert x; decide
theorem bit_xor (a b e : ℕ) : bit (a ^^^ b) e = bit a e + bit b e := by
  unfold bit; rw [Nat.testBit_xor]; cases a.testBit e <;> cases b.testBit e <;> decide
theorem bit_and (a b e : ℕ) : bit (a &&& b) e = bit a e * bit b e := by
  unfold bit; rw [Nat.testBit_and]; cases a.testBit e <;> cases b.testBit e <;> decide
theorem bit_or (a b e : ℕ) (h : bit a e = 0 ∨ bit b e = 0) : bit (a ||| b) e = bit a e + bit b e := by
  revert h; unfold bit; rw [Nat.testBit_or]; cases a.testBit e <;> cases b.testBit e <;> decide
@[simp] theorem bit_zero (e : ℕ) : bit 0 e = 0 := by simp [bit]
theorem bit_shr (a k e : ℕ) : bit (a >>> k) e = bit a (k + e) := by unfold bit; rw [Nat.testBit_shiftRight]
theorem bit_shl (a k e : ℕ) : bit (a <<< k) e = if k ≤ e then bit a (e - k) else 0 := by
  unfold bit; rw [Nat.testBit_shiftLeft]; by_cases h : k ≤ e <;> simp [h]
theorem bit_mod (a k e : ℕ) : bit (a % 2 ^ k) e = if e < k then bit a e else 0 := by
  unfold bit; rw [Nat.testBit_mod_two_pow]; by_cases h : e < k <;> simp [h]
theorem bit_high {a k e : ℕ} (h : a < 2 ^ k) (he : k ≤ e) : bit a e = 0 := by
  unfold bit; rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) he))]; rfl
theorem bit_pow (k e : ℕ) : bit (2 ^ k) e = if e = k then 1 else 0 := by
  unfold bit; rw [Nat.testBit_two_pow]; by_cases h : e = k
  · simp [h]
  · simp [h, Ne.symm h]
theorem bit_one (e : ℕ) : bit 1 e = if e = 0 then 1 else 0 := bit_pow 0 e
theorem bit_ones (k e : ℕ) : bit (2 ^ k - 1) e = if e < k then 1 else 0 := by
  unfold bit; rw [Nat.testBit_two_pow_sub_one]; by_cases h : e < k <;> simp [h]
theorem bit_val (a e : ℕ) : (bit a e).val = a / 2 ^ e % 2 := by
  unfold bit; rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : a / 2 ^ e % 2 = 1
  · simp [h]; rfl
  · simp [h]; omega
theorem eq_of_bits {a b : ℕ} (h : ∀ e, bit a e = bit b e) : a = b :=
  Nat.eq_of_testBit_eq fun e => by
    have := h e; revert this; unfold bit; cases a.testBit e <;> cases b.testBit e <;> decide
theorem eq_of_bits_below {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : ∀ e < k, bit a e = bit b e) : a = b :=
  eq_of_bits fun e => if he : e < k then h e he else by rw [bit_high ha (by omega), bit_high hb (by omega)]
/-- The low bit of a shifted word, as a number. -/
theorem low_bit (a k : ℕ) : a >>> k &&& 1 = (bit a k).val := by
  rw [bit_val, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
theorem bit_of_val (x : ZMod 2) (e : ℕ) : bit x.val e = if e = 0 then x else 0 := by
  rcases two_cases x with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2).val = 1 from rfl, bit_one]
theorem byte_sum (x : ℕ) (h : x < 256) : ∑ e ∈ range 8, 2 ^ e * (bit x e).val = x := by
  simp only [bit_val, sum_range_succ, range_zero, sum_empty]; omega

/-- The words l hold the bits x from place 0 on, ty.numBits in each word. -/
def Has {ty : UScalarTy} (l : List (UScalar ty)) (x : Bits) : Prop := ∀ i < l.length, ∀ e < ty.numBits, bit l[i]!.val e = x (ty.numBits * i + e)
theorem Has.congr {ty} {l : List (UScalar ty)} {x y : Bits} (h : Has l x) (e : ∀ j < ty.numBits * l.length, x j = y j) : Has l y :=
  fun i hi k hk => (h i hi k hk).trans (e _ (by nlinarith))
theorem Has.bytes {l : List U8} {x : Bits} (h : Has l x) : bytes l = bytesOf l.length x := by
  refine List.ext_getElem (by simp [bytesOf]) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp only [Rust.bytes, bytesOf, List.getElem_map, List.getElem_range]
  have : ∀ e ∈ range 8, 2 ^ e * (x (8 * i + e)).val = 2 ^ e * (bit l[i].val e).val := fun e he => by
    have := h i hi e (mem_range.1 he); rw [getElem!_pos l i hi] at this; rw [this]; rfl
  rw [sum_congr rfl this, byte_sum _ (by scalar_tac)]
  exact Fin.ext (Nat.mod_eq_of_lt (by scalar_tac)).symm
theorem has_flow {l : List U8} {f : Glaze.Flow} (h : ∀ i < l.length, byte l[i]! = f i) : Has l (flowBits f) := fun i hi e he => by
  have he : e < 8 := he
  show _ = bit _ _
  rw [show (UScalarTy.U8.numBits * i + e) / 8 = i by show (8 * i + e) / 8 = i; omega,
    show (UScalarTy.U8.numBits * i + e) % 8 = e by show (8 * i + e) % 8 = e; omega, ← h i hi]; rfl
theorem has_bits (l : List U8) : Has l (bitsOf (bytes l)) := has_flow fun i hi => by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), getElem!_pos l i hi]; simp [Rust.bytes]
theorem bitsOf_high (b : Bytes) {j : ℕ} (h : 8 * b.length ≤ j) : bitsOf b j = 0 := by
  show bit (List.getD b (j / 8) 0).val _ = 0
  rw [List.getD_eq_default _ _ (by omega)]; exact bit_zero _
theorem Has.take {ty} {l : List (UScalar ty)} {x : Bits} (h : Has l x) (n : ℕ) : Has (l.take n) x := fun i hi e he => by
  have hi' : i < l.length := by simp at hi; omega
  rw [← h i hi' e he, getElem!_pos _ i hi, getElem!_pos l i hi', List.getElem_take]
theorem Has.drop {ty} {l : List (UScalar ty)} {x : Bits} (h : Has l x) (n : ℕ) : Has (l.drop n) fun j => x (ty.numBits * n + j) := fun i hi e he => by
  have hi' : n + i < l.length := by simp at hi; omega
  show _ = x _
  rw [getElem!_pos _ i hi, List.getElem_drop, ← getElem!_pos l _ hi', h _ hi' e he]; congr 1; ring
theorem has_zero {ty} (n : ℕ) {z : UScalar ty} (hz : z.val = 0) : Has (List.replicate n z) 0 := fun i hi e he => by
  rw [getElem!_pos _ i hi, List.getElem_replicate, hz, bit_zero]; rfl

/-! ## Products -/
theorem timesX_add (a b : Bits) : timesX (a + b) = timesX a + timesX b := by
  funext j; simp only [timesX, Pi.add_apply]; split_ifs <;> ring
theorem timesX_smul (c : ZMod 2) (a : Bits) : timesX (c • a) = c • timesX a := by
  funext j; simp only [timesX, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
def byX : Bits →ₗ[ZMod 2] Bits := ⟨⟨timesX, timesX_add⟩, timesX_smul⟩
theorem iter_eq (e : ℕ) (s : Bits) : timesX^[e] s = (byX ^ e) s := by rw [Module.End.pow_apply]; rfl
/-- Horner's rule, from the top bit down. -/
def horner (c : ℕ → Bits) : ℕ → Bits | 0 => 0 | k + 1 => timesX (horner c k) + c (7 - k)
theorem horner_eq (c : ℕ → Bits) : horner c 8 = ∑ e ∈ range 8, timesX^[e] (c e) := by
  simp only [horner, timesX_add, sum_range_succ, range_zero, sum_empty, Function.iterate_succ', Function.comp, Function.iterate_zero, id,
    show timesX 0 = 0 from byX.map_zero]
  abel
/-- The weighted bytes of a tree, bit by bit. -/
theorem weighed_eq (n : ℕ) (col : ℕ → Bits) (chi : ℕ → Bits) (d more : Bits) :
    horner (fun e => ∑ ν ∈ range n, col e ν • chi ν + d e • more) 8 = ∑ ν ∈ range n, times (col · ν) (chi ν) + times d more := by
  rw [horner_eq]
  simp only [times, iter_eq, map_add, map_sum, map_smul, sum_add_distrib]
  rw [sum_comm]
/-- No bit from 160 on is set. -/
def Low (x : Bits) : Prop := ∀ j, 160 ≤ j → x j = 0
theorem Low.add {x y} (h : Low x) (h' : Low y) : Low (x + y) := fun j hj => by simp [h j hj, h' j hj]
theorem Low.smul {x} (c : ZMod 2) (h : Low x) : Low (c • x) := fun j hj => by simp [h j hj]
theorem Low.sum {s : Finset ℕ} {f : ℕ → Bits} (h : ∀ i ∈ s, Low (f i)) : Low (∑ i ∈ s, f i) := fun j hj => by
  rw [Finset.sum_apply]; exact sum_eq_zero fun i hi => h i hi j hj
theorem Low.timesX {x} (h : Low x) : Low (timesX x) := fun j hj => by
  simp only [Setup.timesX]
  rw [h (8 * (j / 8) + 7) (by omega)]
  split_ifs with a b b
  · simp
  · simp
  · rw [h (j - 1) (by omega)]; simp
  · rw [h (j - 1) (by omega)]; simp
theorem Low.times {x} (t : Bits) (h : Low x) : Low (times t x) := Low.sum fun e _ => Low.smul _ <| by
  induction e with
  | zero => exact h
  | succ e ih => rw [Function.iterate_succ_apply']; exact (ih (mem_range.2 (by have := mem_range.1 ‹_›; omega))).timesX
theorem low_bits {b : Bytes} (h : b.length ≤ 20) : Low (bitsOf b) := fun j hj => bitsOf_high b (by omega)
end Refine.GlazeLasting.Setup.Turns
