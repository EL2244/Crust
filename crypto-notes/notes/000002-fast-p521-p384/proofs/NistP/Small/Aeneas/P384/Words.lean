import NistP.Small.Aeneas.Numbers
/-! # Lists of words as numbers, for p384.rs -/
namespace NistP.Small.Aeneas.F384
open _root_.Aeneas _root_.Aeneas.Std WP fastp
set_option exponentiation.threshold 1000

/-- Word i. -/
def z (l : List U64) (i : ℕ) : ℕ := (l[i]!).val

theorem z_lt (l i) : z l i < 2 ^ 64 := by unfold z; scalar_tac
theorem z_get (l : List U64) (i) (h : i < l.length) : (l[i]).val = z l i := by simp [z, h]
@[simp] theorem z_zero (a l) : z (a :: l) 0 = a.val := rfl
@[simp] theorem z_succ (a l i) : z (a :: l) (i + 1) = z l i := by simp [z]
@[simp] theorem num_nil : num [] = 0 := rfl
@[simp] theorem num_cons (a l) : num (a :: l) = a.val + 2 ^ 64 * num l := rfl

theorem num_take : ∀ (l : List U64) (n), n < l.length → num (l.take (n + 1)) = num (l.take n) + 2 ^ (64 * n) * z l n
  | a :: l, 0, _ => by simp
  | a :: l, n + 1, h => by simp only [List.take_succ_cons, num_cons, num_take l n (by simpa using h), z_succ]; ring
theorem num_set : ∀ (l : List U64) (i v), i < l.length → num (l.set i v) + 2 ^ (64 * i) * z l i = num l + 2 ^ (64 * i) * v.val
  | a :: l, 0, v, _ => by simp; omega
  | a :: l, i + 1, v, h => by
    have := num_set l i v (by simpa using h)
    simp only [List.set_cons_succ, num_cons, z_succ, show 64 * (i + 1) = 64 + 64 * i by ring, pow_add, mul_assoc, add_assoc, ← mul_add, this]
theorem z_set (l : List U64) (i v j) (h : i < l.length) : z (l.set i v) j = if j = i then v.val else z l j := by
  split
  · subst j; simp [z, h]
  · simp [z, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem num_lt (l : List U64) : num l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih => have := z_lt [a] 0; rw [num_cons, List.length_cons, Nat.mul_succ, pow_add]; simp at this; nlinarith

/-- The first n words, written out. -/
def upto (l : List U64) : ℕ → ℕ
  | 0 => 0
  | n + 1 => upto l n + 2 ^ (64 * n) * z l n
theorem num_upto (l : List U64) : ∀ n ≤ l.length, num (l.take n) = upto l n
  | 0, _ => rfl
  | n + 1, h => by rw [num_take l n h, num_upto l n (by omega), upto]
theorem num_all {n : Usize} (a : Std.Array U64 n) : num a.val = upto a.val n.val := by
  rw [← num_upto _ _ (by simp), List.take_of_length_le (by simp)]

@[step] theorem index_z {n : Usize} (a : Std.Array U64 n) (i : Usize) (h : i.val < n.val) : a.index_usize i ⦃ x => x.val = z a.val i.val ⦄ := by
  apply spec_mono (Array.index_usize_spec a i (by simpa using h)); rintro x rfl; exact z_get _ _ _
@[step] theorem slice_z (a : Slice U64) (i : Usize) (h : i.val < a.length) : a.index_usize i ⦃ x => x.val = z a.val i.val ⦄ := by
  apply spec_mono (Slice.index_usize_spec a i h); rintro x rfl; exact z_get _ _ _

theorem val_ofNat (n) : (⟨.ofNat 64 n⟩ : U64).val = n % 2 ^ 64 := BitVec.toNat_ofNat ..
@[step] theorem adc_spec (x y c : U64) (h : c.val ≤ 1) : arch.adc x y c ⦃ r => r.2.val ≤ 1 ∧ r.1.val + 2 ^ 64 * r.2.val = x.val + y.val + c.val ⦄ := by
  have := z_lt [x] 0; have := z_lt [y] 0
  rw [arch.adc, if_pos h, spec_ok, val_ofNat, val_ofNat]
  rw [z_zero] at *
  omega
@[step] theorem sbb_spec (x y c : U64) (h : c.val ≤ 1) : arch.sbb x y c ⦃ r => r.2.val ≤ 1 ∧ r.1.val + y.val + c.val = x.val + 2 ^ 64 * r.2.val ⦄ := by
  have := z_lt [x] 0; have := z_lt [y] 0
  rw [arch.sbb, if_pos h, spec_ok, val_ofNat, val_ofNat]
  rw [z_zero] at *
  split <;> omega

abbrev Six := Std.Array U64 6#usize
theorem p_eq : params384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by decide

theorem rep_iff (c) (a : Six) (u) : format384.rep c (wl a.val) u ↔ num a.val < params384.p ∧ (num a.val : ZMod params384.p) = u := by
  have := a.property
  generalize a.val = l at this
  match l, this with
  | [a, b, c, d, e, f], _ =>
    have w : wsum ((List.range 6).map (64 * ·)) (wl [a, b, c, d, e, f]) = num [a, b, c, d, e, f] := by
      simp only [wsum, wl, List.range, List.range.loop, List.map, List.zip_cons_cons, List.zip_nil_right, List.sum_cons, List.sum_nil, num_cons, num_nil, UScalar.val]; ring
    simp only [format384, limbFormat, class384, Class.Fits, w, Option.mem_def, Option.some.injEq, forall_eq']
    refine and_congr_left fun _ => and_iff_right (by simp [wl]) |>.trans (and_iff_right fun e he => ?_)
    have := e.1.isLt
    rw [List.eq_of_mem_replicate (List.of_mem_zip he).2]; omega

end NistP.Small.Aeneas.F384
