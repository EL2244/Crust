import Refine.Ogive.Proof.Chain.Local
/-! # One bit of the flags, and the slots -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext]

omit X in
theorem shl8 (x : U8) (j : Usize) (hj : j.val < 8) (hx : x.val ≤ 1) : x <<< j ⦃ r => r.val = x.val * 2 ^ j.val ⦄ := by
  step as ⟨r, hr⟩
  have : 2 ^ j.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hr, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simp only [U8.size, U8.numBits, UScalarTy.numBits]; nlinarith)
omit X in
theorem shr7 (x : U8) : x >>> 7#i32 ⦃ r => r.val = x.val / 2 ^ 7 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]
omit X in
theorem sub8 (x y : U8) : (core.num.U8.wrapping_sub x y).val = (x.val + (256 - y.val)) % 256 := by
  rw [core.num.U8.wrapping_sub_val_eq, size_eq]; rfl
omit X in
theorem cast8 (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
omit X in
theorem bit_write (old bit one m : U8) {j : ℕ} (hj : j < 8) (v : Bool) {c : Prop} [Decidable c] (hm : Mask m c)
    (hbit : bit.val = v.toNat * 2 ^ j) (hone : one.val = 2 ^ j) : byte (old ^^^ ((m &&& one) &&& (old ^^^ bit))) =
      if c then (if (byte old).val.testBit j = v then byte old else .ofNat 256 ((byte old).val ^^^ 2 ^ j)) else byte old := by
  refine Fin.ext ?_
  rw [byte_val, UScalar.val_xor, UScalar.val_and, UScalar.val_and, UScalar.val_xor, hm.val, hbit, hone]
  by_cases h : c
  · rw [if_pos h, if_pos h]
    have := bit_cases (byte old) ⟨j, hj⟩ ⟨v.toNat, by cases v <;> decide⟩
    rw [show decide ((⟨v.toNat, by cases v <;> decide⟩ : Fin 2).val = 1) = v by cases v <;> rfl] at this
    refine this.trans ?_
    dsimp only
    split_ifs <;> rfl
  · rw [if_neg h, if_neg h]; simp
omit X in
theorem index_set (v : alloc.vec.Vec U8) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U8) v i ⦃ x back =>
      x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], fun y => by rw [h2]; simp⟩
theorem slots_loop (w a : Usize) (hw : w.val ≤ 8) (out : alloc.vec.Vec U8) (hl : a.val + 1600 * w.val ≤ out.val.length)
    (small : out.val.length < 2 ^ 32) (used : Array U8 1#usize) {u : ℕ} (hu : (used.val[0]!).val = u) (h8 : u ≤ 8) (b : U8) (flag : Bool)
    (hb : b.val = flag.toNat) (slot : alloc.vec.Vec U8) (hs : slot.val.length = 1600) :
    chain.bodies_loop1_loop0 { start := 0#usize, «end» := w } a out used b slot ⦃ r =>
      bytes r.val = if u < w.val ∧ flag then put (bytes out.val) (a.val + 1600 * u) (bytes slot.val) else bytes out.val ⦄ := by
  unfold chain.bodies_loop1_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec U8) => r.val.length = out.val.length ∧
    bytes r.val = if u < t ∧ flag then put (bytes out.val) (a.val + 1600 * u) (bytes slot.val) else bytes out.val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro t it it' r ht e ⟨h1, h2⟩
    unfold chain.bodies_loop1_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index _ _ (by simp)) fun x hx => spec_bind (shr7 _) fun here hh => ?_
    have ex : x.val = u := by rw [hx]; exact hu
    rw [sub8, UScalar.val_xor, ex, cast8 _ (by omega)] at hh
    replace hh := hh.trans (here_cases ⟨u, by omega⟩ ⟨t.val, by omega⟩)
    have ec : (here &&& b).val = if u = t.val ∧ flag then 1 else 0 := by
      rw [UScalar.val_and, hh, hb]; dsimp only; cases flag <;> split_ifs <;> simp_all
    refine spec_bind (spread_spec _ ec) fun m hm => spec_bind part_len_spec fun n1 e1 => spec_bind (umul _ _ (by rw [e1]; omega))
      fun i1 k1 => spec_bind (uadd _ _ (by rw [k1, e1]; omega)) fun i2 k2 => spec_bind (uadd _ _ (by simp; omega)) fun i3 k3 =>
      spec_bind part_len_spec fun n2 e2 => spec_bind (umul _ _ (by rw [e2, k3]; simp; omega)) fun i4 k4 =>
      spec_bind (uadd _ _ (by rw [k4, e2, k3]; simp; omega)) fun i5 k5 => ?_
    rw [k1, e1] at k2; rw [k4, e2, k3] at k5
    replace k5 : i5.val = a.val + 1600 * (t.val + 1) := by simpa using k5
    refine spec_bind (window r i2 i5 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨hs1, hs2⟩
    have ls : s.val.length = i5.val - i2.val := by rw [hs1]; simp; omega
    refine spec_bind (choose_spec m hm _ s (by rw [deref_val]; omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ls' : s'.val.length = i5.val - i2.val := by rw [hs', deref_val]; split_ifs <;> omega
    have := hs2 s' ls'
    refine ⟨by rw [this]; simp [ls']; omega, ?_⟩
    rw [hs', hs1, deref_val] at this
    rw [chosen (by omega) (by omega) (by omega) this, h2, k2]
    by_cases c : u = t.val
    · subst c; cases flag <;> simp
    · have : u < t.val + 1 ↔ u < t.val := by omega
      simp [c, this]
  · rintro it it' r e h
    unfold chain.bodies_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩
end Refine.Ogive.Chain
