import Refine.Gauss.Statement
import Rust.Std.Spec
/-! # Words as columns of bits

The sampler holds one bit of 64 strings in a word, and four lanes side by side. A column is a lane's place among the
four and a string's number. -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

abbrev Four := Array U64 4#usize
abbrev Number := Array Four 24#usize
abbrev Planes := Array U64 7616#usize
abbrev Col := Fin 4 × Fin 64
/-- The bit of a column. -/
def fb (a : Four) (z : Col) : Bool := (a.val[z.1.val]!).val.testBit z.2
/-- Bit p of string i. -/
def plane (planes : Planes) (i p : ℕ) : Bool := (planes.val[p]!).val.testBit i
/-- The number with the bits f 0 to f (n - 1). -/
def num (f : ℕ → Bool) (n : ℕ) : ℕ := ∑ t ∈ range n, if f t then 2 ^ t else 0
/-- The number that an array holds in a column. -/
def col {N : Usize} (y : Array Four N) (z : Col) : ℕ := num (fun b => fb y.val[b]! z) N.val
/-- Entry c of a table: the threshold, and the alias above its 96 bits. -/
def entryOf (B : Blk) (c : ℕ) : ℕ := (B.thr.getD c 0).toNat + 2 ^ 96 * B.al.getD c 0
/-- What the sampler needs of a table. -/
structure Narrow (B : Blk) : Prop where
  few : B.m.length ≤ 12
  small : ∀ l, B.m.getD l 0 ≤ 14
  cells : ∀ c < 256, 0 ≤ B.thr.getD c 0 ∧ B.thr.getD c 0 < 2 ^ 96 ∧ B.al.getD c 0 < 256
/-- A width holds a table and its ladder. -/
structure WidthIs (w : width.Width) (B : Blk) : Prop where
  fit : Narrow B
  levels : w.levels.val = B.m.length
  ladder : ∀ l < 12, (w.ladder.val[l]!).val = B.m.getD l 0
  bits : w.bits.val = B.m.sum
  offset : (w.offset.val : ℤ) = 2 ^ 23 - half B.m
  pattern : ∀ b < 104, ∀ c < 256,
    (((w.pattern.val[b]!).val[c / 4]!).val % 16).testBit (c % 4) = (entryOf B c).testBit b
/-- A shape holds the tables of two variances that fit l and k polynomials. -/
structure IsShape (s : Shape) (v₁ v₂ : ℕ × ℕ) (l k : ℕ) : Prop where
  fits : Fits v₁ v₂ l k
  one : WidthIs s.one (blk v₁.1 v₁.2)
  two : WidthIs s.two (blk v₂.1 v₂.2)
  l_eq : s.l.val = l
  k_eq : s.k.val = k
/-- The counters hold the number n i of ties of each string. -/
def TiesIs (t : sampler.Ties) (n : ℕ → ℕ) : Prop := ∀ i < 64, t.low.val.testBit i = decide (n i % 2 = 1) ∧
  t.high.val.testBit i = decide (n i / 2 % 2 = 1) ∧ t.four.val.testBit i = decide (4 ≤ n i)

/-! ## Numbers -/
@[simp] theorem num_zero (f : ℕ → Bool) : num f 0 = 0 := rfl
theorem num_succ (f : ℕ → Bool) (n : ℕ) : num f (n + 1) = num f n + if f n then 2 ^ n else 0 := sum_range_succ _ _
theorem num_lt (f : ℕ → Bool) (n : ℕ) : num f n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [num_succ, pow_succ]; split_ifs <;> omega
theorem num_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ t < n, f t = g t) : num f n = num g n :=
  sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht)]
theorem num_testBit (x n : ℕ) : num x.testBit n = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [num_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]
theorem testBit_num (f : ℕ → Bool) (n b : ℕ) : (num f n).testBit b = (decide (b < n) && f b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [num_succ]
    have hl := num_lt f n
    rcases lt_trichotomy b n with h | rfl | h
    · have : decide (b < n + 1) = decide (b < n) := by simp; omega
      rw [this, ← ih]; split_ifs
      · rw [add_comm, Nat.testBit_two_pow_add_gt h]
      · rfl
    · cases e : f b
      · simp [Nat.testBit_lt_two_pow hl]
      · simp [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]
    · have : num f n + (if f n then 2 ^ n else 0) < 2 ^ b :=
        lt_of_lt_of_le (num_succ f n ▸ num_lt f (n + 1)) (Nat.pow_le_pow_right (by decide) h)
      rw [Nat.testBit_lt_two_pow this]; simp; omega
theorem num_add (f : ℕ → Bool) (m n : ℕ) : num f (m + n) = num f m + 2 ^ m * num (fun t => f (m + t)) n := by
  unfold num; rw [sum_range_add, mul_sum]
  congr 1; exact sum_congr rfl fun t _ => by split_ifs <;> simp [pow_add]
theorem num_false {f : ℕ → Bool} {n : ℕ} (h : ∀ t < n, f t = false) : num f n = 0 :=
  sum_eq_zero fun t ht => by simp [h t (mem_range.1 ht)]
theorem bitsNat_eq (X : ℕ → Bool) (pos : ℕ → ℕ) (k : ℕ) : bitsNat X pos k = num (fun t => X (pos t)) k := by
  unfold bitsNat num
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-! ## Arrays -/
theorem at_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem put_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (x : T) (h : i.val < N.val) :
    a.update i x ⦃ r => ∀ j, r.val[j]! = if j = i.val then x else a.val[j]! ⦄ := by
  refine spec_mono (Array.update_spec a i x (by simpa using h)) fun r hr j => ?_
  rw [hr, Array.set_val_eq]
  by_cases e : j = i.val
  · subst e; simp [h]
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem repeat_at {T : Type} [Inhabited T] (N : Usize) (x : T) (j : ℕ) (h : j < N.val) : (Array.repeat N x).val[j]! = x := by
  rw [getElem!_pos _ j (by simpa using h)]; simp only [Array.repeat_val, List.getElem_replicate]
theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => by simp
theorem wipe_array {Z : Type} {N : Usize} (d : zeroize.Zeroize Z) (h : ∀ x, d.zeroize x ⦃ _ => True ⦄) (a : Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize d a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (wipe_each _ h _) fun _ _ => by simp
theorem wipe_words {N : Usize} (a : Array U64 N) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ :=
  wipe_array _ (fun _ => by show ok _ ⦃ _ => True ⦄; simp) a
theorem wipe_fours {N : Usize} (a : Array Four N) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ :=
  wipe_array _ wipe_words a

/-! ## Four words at once -/
theorem not_bit (x : U64) (i : Fin 64) : (~~~x).val.testBit i = !x.val.testBit i := by
  show (~~~x.bv).toNat.testBit i = !x.bv.toNat.testBit i
  have : (~~~x.bv).getLsbD i = (decide (i.val < 64) && !x.bv.getLsbD i) := BitVec.getLsbD_not
  simpa [BitVec.getLsbD, i.isLt] using this
@[simp] theorem fb_zero (z : Col) : fb sampler.ZERO z = false := by
  unfold fb sampler.ZERO; rw [repeat_at _ _ _ z.1.isLt]; exact Nat.zero_testBit _
@[simp] theorem fb_ones (z : Col) : fb sampler.ONES z = true := by
  unfold fb sampler.ONES; rw [repeat_at _ _ _ z.1.isLt]
  show (2 ^ 64 - 1).testBit _ = _
  rw [Nat.testBit_two_pow_sub_one]; simp
theorem fb_make (a b c d : U64) (z : Col) : fb (Array.make 4#usize [a, b, c, d]) z =
    (![a, b, c, d] z.1).val.testBit z.2 := by
  obtain ⟨l, i⟩ := z; fin_cases l <;> rfl
@[step] theorem xor_spec (a b : Four) : sampler.xor a b ⦃ r => ∀ z, fb r z = (fb a z ^^ fb b z) ⦄ := by
  unfold sampler.xor
  simp only [Std.lift, bind_tc_ok]
  iterate 8 (step with at_spec as ⟨_, h⟩; subst h)
  rintro ⟨l, i⟩; rw [fb_make]; fin_cases l <;> exact Nat.testBit_xor _ _ _
@[step] theorem and_spec (a b : Four) : sampler.and a b ⦃ r => ∀ z, fb r z = (fb a z && fb b z) ⦄ := by
  unfold sampler.and
  simp only [Std.lift, bind_tc_ok]
  iterate 8 (step with at_spec as ⟨_, h⟩; subst h)
  rintro ⟨l, i⟩; rw [fb_make]; fin_cases l <;> exact Nat.testBit_and _ _ _
@[step] theorem or_spec (a b : Four) : sampler.or a b ⦃ r => ∀ z, fb r z = (fb a z || fb b z) ⦄ := by
  unfold sampler.or
  simp only [Std.lift, bind_tc_ok]
  iterate 8 (step with at_spec as ⟨_, h⟩; subst h)
  rintro ⟨l, i⟩; rw [fb_make]; fin_cases l <;> exact Nat.testBit_or _ _ _
@[step] theorem not_spec (a : Four) : sampler.not a ⦃ r => ∀ z, fb r z = !fb a z ⦄ := by
  unfold sampler.not
  simp only [Std.lift, bind_tc_ok]
  iterate 4 (step with at_spec as ⟨_, h⟩; subst h)
  rintro ⟨l, i⟩; rw [fb_make]; fin_cases l <;> exact not_bit _ _
@[step] theorem read_spec (planes : Planes) (p step : Usize) (h : p.val + 3 * step.val < 7616) :
    sampler.read planes p step ⦃ r => ∀ z, fb r z = plane planes z.2 (p.val + z.1 * step.val) ⦄ := by
  unfold sampler.read
  step with at_spec as ⟨a, ha⟩
  step as ⟨i1, h1⟩
  step with at_spec as ⟨b, hb⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with at_spec as ⟨c, hc⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with at_spec as ⟨d, hd⟩
  rintro ⟨l, i⟩; rw [fb_make]; unfold plane
  fin_cases l <;> simp [ha, hb, hc, hd, h1, h2, h3, h4, h5]
end Refine.Gauss
