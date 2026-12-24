import Rust.MoulinMajorityFull.Models.Ring
import Rust.MoulinMajorityFullRing.Funs
/-! # The crate's Held meets HeldLaws

ring/integer.rs keeps a value mod P as a 64-bit integer. centred estimates the quotient by P from the top bits and a
reciprocal, and corrects by one step either way. It gives the centred residue of each x with |x| < 2^95, so times
gives it for products of that size and least for each word. Sums and differences are exact below 2^63. The fields of
the class are functions on all integers, so outside the range of the code they are the centred residue by definition.

*Left out.* One theorem on the main translation with this code in the place of the model, the derived Default, and
time. -/
open Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result
namespace moulin_majority_full_ring.ring.integer

@[step] theorem P_spec : moulin_majority_full_ring.field.P ⦃ r => r.val = 16476570255361 ⦄ := by
  unfold moulin_majority_full_ring.field.P moulin_majority_full_ring.field.Q
  step*
@[step] theorem R_spec : RECIPROCAL ⦃ r => r.val = 4923939700873696147 ⦄ := by
  unfold RECIPROCAL
  step*
  rw [UScalar.hcast_val_eq, i3_post, i_post, i2_post, UScalar.cast_val_eq, i1_post]
  norm_num [Int.bmod_def, U128.size, U128.numBits, Nat.shiftLeft_eq]
@[step] theorem H_spec : HALF ⦃ r => r.val = 8238285127680 ⦄ := by
  unfold HALF
  step*
  · rw [i1_post, UScalar.hcast_val_eq, i_post]; norm_num [Int.bmod_def, I64.min, I64.numBits]
  · rw [r_post, i2_post, i1_post, UScalar.hcast_val_eq, i_post]; norm_num [Int.bmod_def]

theorem estimate {x y q : ℤ} (hx : |x| < 2 ^ 95) (hy : y = x / 2 ^ 40)
    (hq : q = (y * 4923939700873696147 + 2 ^ 65) / 2 ^ 66) :
    -16476570255361 < x - q * 16476570255361 ∧ x - q * 16476570255361 < 16476570255361 := by
  have ha := abs_lt.1 hx
  have h1 : y * 2 ^ 40 ≤ x := by rw [hy]; omega
  have h2 : x < y * 2 ^ 40 + 2 ^ 40 := by rw [hy]; omega
  have h3 : q * 2 ^ 66 ≤ y * 4923939700873696147 + 2 ^ 65 := by rw [hq]; omega
  have h4 : y * 4923939700873696147 + 2 ^ 65 < q * 2 ^ 66 + 2 ^ 66 := by rw [hq]; omega
  have hy1 : -2 ^ 55 ≤ y := by omega
  have hy2 : y < 2 ^ 55 := by omega
  have h5 := mul_le_mul_of_nonneg_right h3 (show (0 : ℤ) ≤ 16476570255361 by norm_num)
  have h6 := mul_lt_mul_of_pos_right h4 (show (0 : ℤ) < 16476570255361 by norm_num)
  constructor <;> linarith

theorem bm {a t : ℤ} {m : ℕ} (hm : 0 < m) (h : a = t.bmod m) : a % m = t % m ∧ -((m : ℤ) / 2) ≤ a ∧ a < ((m : ℤ) + 1) / 2 :=
  h ▸ ⟨Int.bmod_emod, Int.le_bmod hm, Int.bmod_lt hm⟩

theorem cast64 (a : I128) : (IScalar.cast .I64 a).val = a.val.bmod (2 ^ 64) := by
  rw [← IScalar.bv_toInt_eq, IScalar.cast_bv_eq, BitVec.toInt_signExtend, IScalar.bv_toInt_eq]; rfl

theorem cast128 (a : I64) : (IScalar.cast .I128 a).val = a.val := by
  rw [← IScalar.bv_toInt_eq, IScalar.cast_bv_eq, BitVec.toInt_signExtend_of_le (by decide), IScalar.bv_toInt_eq]

theorem and_sign (a b : I64) (h : b.val = 0 ∨ b.val = -1) : (a &&& b).val = if b.val = 0 then 0 else a.val := by
  rcases h with h | h
  · have hb : b.bv = (0 : BitVec IScalarTy.I64.numBits) := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    rw [if_pos h, ← IScalar.bv_toInt_eq, IScalar.bv_and]; simp [hb]
  · have hb : b.bv = BitVec.allOnes IScalarTy.I64.numBits := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    rw [if_neg (by omega), ← IScalar.bv_toInt_eq, IScalar.bv_and]; simp only [hb, BitVec.and_allOnes]; exact IScalar.bv_toInt_eq a

theorem sign63 (a : I64) : (a.val >>> (63 : ℕ) = 0 ∧ 0 ≤ a.val) ∨ (a.val >>> (63 : ℕ) = -1 ∧ a.val < 0) := by
  have h1 : -2 ^ 63 ≤ a.val := by scalar_tac
  have h2 : a.val < 2 ^ 63 := by scalar_tac
  rw [Int.shiftRight_eq_div_pow]; push_cast; omega

@[step] theorem centred_spec (x : I128) (hx : |x.val| < 2 ^ 95) : centred x ⦃ r => r.val = moulin_majority_full.ring.center x.val ⦄ := by
  unfold centred
  step*
  have hP : ∀ u : U64, u.val = 16476570255361 → (UScalar.hcast .I64 u).val = 16476570255361 := by
    intro u hu; rw [UScalar.hcast_val_eq, hu]; norm_num [Int.bmod_def]
  have e10 : i10.val = 16476570255361 := by rw [i10_post]; exact hP _ i9_post
  have e13 : i13.val = 16476570255361 := by rw [i13_post]; exact hP _ i12_post
  have e19 : i19.val = 16476570255361 := by rw [i19_post]; exact hP _ i18_post
  have ha := abs_lt.1 hx
  have e0 : i.val = x.val / 2 ^ 40 := by rw [i_post, Int.shiftRight_eq_div_pow]; norm_num
  have e1 : i1.val = x.val / 2 ^ 40 := by
    have := bm (m := 2 ^ 64) (by norm_num) (show i1.val = i.val.bmod (2 ^ 64) by rw [i1_post]; exact cast64 i)
    push_cast at this; omega
  have e2 : i2.val = x.val / 2 ^ 40 := by rw [i2_post, cast128, e1]
  have e4 : i4.val = 4923939700873696147 := by rw [i4_post, cast128, i3_post]
  have es : scaled.val = x.val / 2 ^ 40 * 4923939700873696147 := by
    have := bm (m := 2 ^ 128) (by norm_num) (show scaled.val = (i2.val * i4.val).bmod (2 ^ 128) by
      rw [scaled_post]; exact core.num.I128.wrapping_mul_val_eq _ _)
    rw [e2, e4] at this; push_cast at this; omega
  have e5 : i5.val = 2 ^ 65 := by rw [i5_post]; simp [Int.shiftLeft_eq, I128.size, I128.numBits, Int.bmod_def]
  have e6 : i6.val = x.val / 2 ^ 40 * 4923939700873696147 + 2 ^ 65 := by
    have := bm (m := 2 ^ 128) (by norm_num) (show i6.val = (scaled.val + i5.val).bmod (2 ^ 128) by
      rw [i6_post]; exact core.num.I128.wrapping_add_val_eq _ _)
    rw [es, e5] at this; push_cast at this; omega
  have e7 : i7.val = (x.val / 2 ^ 40 * 4923939700873696147 + 2 ^ 65) / 2 ^ 66 := by
    rw [i7_post, Int.shiftRight_eq_div_pow, e6]; norm_num
  have est : -16476570255361 < x.val - i7.val * 16476570255361 ∧ x.val - i7.val * 16476570255361 < 16476570255361 := by
    rw [e7]; exact estimate hx rfl rfl
  have eq : quotient.val = i7.val := by
    have := bm (m := 2 ^ 64) (by norm_num) (show quotient.val = i7.val.bmod (2 ^ 64) by rw [quotient_post]; exact cast64 i7)
    push_cast at this; omega
  have e8 := bm (m := 2 ^ 64) (by norm_num) (show i8.val = x.val.bmod (2 ^ 64) by rw [i8_post]; exact cast64 x)
  have e11 := bm (m := 2 ^ 64) (by norm_num) (show i11.val = (quotient.val * i10.val).bmod (2 ^ 64) by
    rw [i11_post]; exact core.num.I64.wrapping_mul_val_eq _ _)
  have en := bm (m := 2 ^ 64) (by norm_num) (show near.val = (i8.val - i11.val).bmod (2 ^ 64) by
    rw [near_post]; exact core.num.I64.wrapping_sub_val_eq _ _)
  rw [e10, eq] at e11
  push_cast at e8 e11 en
  have e_near : near.val = x.val - i7.val * 16476570255361 := by
    obtain ⟨a1, a2, a3⟩ := e8; obtain ⟨b1, b2, b3⟩ := e11; obtain ⟨c1, c2, c3⟩ := en
    obtain ⟨d1, d2⟩ := est
    omega
  have e15 : i15.val = 8238285127680 - near.val := by
    have := bm (m := 2 ^ 64) (by norm_num) (show i15.val = (i14.val - near.val).bmod (2 ^ 64) by
      rw [i15_post]; exact core.num.I64.wrapping_sub_val_eq _ _)
    rw [i14_post] at this; push_cast at this; omega
  have e17 : i17.val = if near.val > 8238285127680 then 16476570255361 else 0 := by
    rw [i17_post]
    rcases sign63 i15 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [and_sign _ _ (Or.inl (i16_post.trans h)), if_pos (i16_post.trans h), if_neg (by omega)]
    · rw [and_sign _ _ (Or.inr (i16_post.trans h)), if_neg (by rw [i16_post, h]; omega), if_pos (by omega), e13]
  have e_n1 : near1.val = near.val - i17.val := by
    have := bm (m := 2 ^ 64) (by norm_num) (show near1.val = (near.val - i17.val).bmod (2 ^ 64) by
      rw [near1_post]; exact core.num.I64.wrapping_sub_val_eq _ _)
    push_cast at this; split_ifs at e17 <;> omega
  have e21 : i21.val = near1.val + 8238285127680 := by
    have := bm (m := 2 ^ 64) (by norm_num) (show i21.val = (near1.val + i20.val).bmod (2 ^ 64) by
      rw [i21_post]; exact core.num.I64.wrapping_add_val_eq _ _)
    rw [i20_post] at this; push_cast at this; split_ifs at e17 <;> omega
  have e23 : i23.val = if near1.val + 8238285127680 < 0 then 16476570255361 else 0 := by
    rw [i23_post]
    rcases sign63 i21 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [and_sign _ _ (Or.inl (i22_post.trans h)), if_pos (i22_post.trans h), if_neg (by omega)]
    · rw [and_sign _ _ (Or.inr (i22_post.trans h)), if_neg (by rw [i22_post, h]; omega), if_pos (by omega), e19]
  have := bm (m := 2 ^ 64) (by norm_num) (show (core.num.I64.wrapping_add near1 i23).val = (near1.val + i23.val).bmod (2 ^ 64) from
    core.num.I64.wrapping_add_val_eq _ _)
  push_cast at this
  unfold moulin_majority_full.ring.center moulin_majority_full.ring.P
  split_ifs at e17 e23 <;> omega

theorem mul128 (a b : I64) (h : |a.val * b.val| < 2 ^ 95) :
    (core.num.I128.wrapping_mul (IScalar.cast .I128 a) (IScalar.cast .I128 b)).val = a.val * b.val := by
  have := bm (m := 2 ^ 128) (by norm_num) (core.num.I128.wrapping_mul_val_eq (IScalar.cast .I128 a) (IScalar.cast .I128 b))
  rw [cast128, cast128] at this; push_cast at this
  have := abs_lt.1 h
  omega

@[step] theorem times_spec (a b : Held) (h : |a.val * b.val| < 2 ^ 95) :
    Held.times a b ⦃ r => r.val = moulin_majority_full.ring.center (a.val * b.val) ⦄ := by
  unfold Held.times
  step*
  · subst_vars; rw [mul128 a b h]; exact h
  · subst_vars; rw [i3_post, mul128 a b h]

@[step] theorem least_spec (a : Held) : Held.least a ⦃ r => r.val = moulin_majority_full.ring.center a.val ⦄ := by
  unfold Held.least
  step*
  have hv : i.val = a.val := by rw [i_post, cast128]
  have h' : |i.val| < 2 ^ 95 := by
    rw [hv]; have h1 : -2 ^ 63 ≤ a.val := by scalar_tac
    have h2 : a.val < 2 ^ 63 := by scalar_tac
    exact abs_lt.2 ⟨by omega, by omega⟩
  step*

theorem add_spec (a b : Held) (h : |a.val + b.val| < 2 ^ 63) :
    Held.Insts.CoreOpsArithAddHeldHeld.add a b ⦃ r => r.val = a.val + b.val ⦄ := by
  unfold Held.Insts.CoreOpsArithAddHeldHeld.add
  step*
  have := bm (m := 2 ^ 64) (by norm_num) (show i.val = (a.val + b.val).bmod (2 ^ 64) by
    rw [i_post]; exact core.num.I64.wrapping_add_val_eq _ _)
  have := abs_lt.1 h
  push_cast at this; omega

theorem sub_spec (a b : Held) (h : |a.val - b.val| < 2 ^ 63) :
    Held.Insts.CoreOpsArithSubHeldHeld.sub a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold Held.Insts.CoreOpsArithSubHeldHeld.sub
  step*
  have := bm (m := 2 ^ 64) (by norm_num) (show i.val = (a.val - b.val).bmod (2 ^ 64) by
    rw [i_post]; exact core.num.I64.wrapping_sub_val_eq _ _)
  have := abs_lt.1 h
  push_cast at this; omega
end moulin_majority_full_ring.ring.integer

namespace moulin_majority_full.ring
open moulin_majority_full_ring.ring.integer (times_spec least_spec add_spec sub_spec)

/-- Two integers that fit 64-bit words, with a product of size below 2^51 P. -/
abbrev TimesIn (a b : ℤ) : Prop := (-2 ^ 63 ≤ a ∧ a < 2 ^ 63) ∧ (-2 ^ 63 ≤ b ∧ b < 2 ^ 63) ∧ |a * b| < 2 ^ 51 * P

/-- The crate's Held of an integer that fits its word. -/
def word (a : ℤ) (h : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) : moulin_majority_full_ring.ring.integer.Held := IScalar.ofIntCore a (by simpa using h)

theorem word_val (a : ℤ) (h : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) : (word a h).val = a := IScalar.ofInt_val_eq _

theorem times_runs {a b : ℤ} (h : TimesIn a b) : ∃ r, moulin_majority_full_ring.ring.integer.Held.times (word a h.1) (word b h.2.1) = ok r ∧
    r.val = center (a * b) := by
  have hb : |(word a h.1).val * (word b h.2.1).val| < 2 ^ 95 := by
    rw [word_val, word_val]; have := h.2.2; unfold P at this; omega
  obtain ⟨y, hy, hv⟩ := spec_imp_exists (times_spec _ _ hb)
  exact ⟨y, hy, by rw [hv, word_val, word_val]⟩

theorem least_runs {a : ℤ} (h : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) : ∃ r, moulin_majority_full_ring.ring.integer.Held.least (word a h) = ok r ∧
    r.val = center a := by
  obtain ⟨y, hy, hv⟩ := spec_imp_exists (least_spec (word a h))
  exact ⟨y, hy, by rw [hv, word_val]⟩

/-- What the crate's times returns on two integers in TimesIn, and elsewhere the centred residue of the product. -/
noncomputable def codeTimes (a b : ℤ) : ℤ :=
  if h : TimesIn a b then (Classical.choose (times_runs h)).val else center (a * b)

/-- What the crate's least returns on an integer that fits a word, and elsewhere the centred residue. -/
noncomputable def codeLeast (a : ℤ) : ℤ :=
  if h : -2 ^ 63 ≤ a ∧ a < 2 ^ 63 then (Classical.choose (least_runs h)).val else center a

theorem codeTimes_eq (a b : ℤ) : codeTimes a b = center (a * b) := by
  unfold codeTimes; split_ifs with h
  · exact (Classical.choose_spec (times_runs h)).2
  · rfl

theorem codeLeast_eq (a : ℤ) : codeLeast a = center a := by
  unfold codeLeast; split_ifs with h
  · exact (Classical.choose_spec (least_runs h)).2
  · rfl

theorem HeldLaws.of_code (X : MoulinMajority.Rust.Ext) (ht : X.heldTimes = codeTimes) (hl : X.heldLeast = codeLeast) :
    HeldLaws X :=
  .of_center X (fun a b => by rw [ht]; exact codeTimes_eq a b) fun a => by rw [hl]; exact codeLeast_eq a

/-- The class of outside functions at a table: that table, the given calls, and the values of the crate's reductions mod
P. -/
@[reducible] noncomputable def heldExt (C : ∀ g, Calls g) (g : Tables) : MoulinMajority.Rust.Ext :=
  { toTables := g, heldTimes := codeTimes, heldLeast := codeLeast, calls := C g }

theorem heldExt_tables (C : ∀ g, Calls g) (g : Tables) : (heldExt C g).toTables = g := rfl

theorem heldExt_laws (C : ∀ g, Calls g) (g : Tables) : HeldLaws (heldExt C g) := .of_code _ rfl rfl

section
variable [X : MoulinMajority.Rust.Ext]

theorem model_times (ht : X.heldTimes = codeTimes) (a b : moulin_majority_full_ring.ring.integer.Held)
    (h : |a.val * b.val| < 2 ^ 51 * P) : ∃ r, moulin_majority_full_ring.ring.integer.Held.times a b = ok r ∧
      ring.integer.Held.times ⟨a.val⟩ ⟨b.val⟩ = ok ⟨r.val⟩ := by
  have hb : |a.val * b.val| < 2 ^ 95 := by unfold P at h; omega
  obtain ⟨y, hy, hv⟩ := spec_imp_exists (times_spec _ _ hb)
  exact ⟨y, hy, by rw [ring.integer.Held.times, if_pos h, ht, codeTimes_eq, hv]⟩

theorem model_least (hl : X.heldLeast = codeLeast) (a : moulin_majority_full_ring.ring.integer.Held) (h : |a.val| < 2 ^ 53) :
    ∃ r, moulin_majority_full_ring.ring.integer.Held.least a = ok r ∧ ring.integer.Held.least ⟨a.val⟩ = ok ⟨r.val⟩ := by
  obtain ⟨y, hy, hv⟩ := spec_imp_exists (least_spec a)
  exact ⟨y, hy, by rw [ring.integer.Held.least, if_pos h, hl, codeLeast_eq, hv]⟩

omit X in
theorem model_add (a b : moulin_majority_full_ring.ring.integer.Held) (h : |a.val + b.val| < 2 ^ 53) :
    ∃ r, moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add a b = ok r ∧
      ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add ⟨a.val⟩ ⟨b.val⟩ = ok ⟨r.val⟩ := by
  obtain ⟨y, hy, hv⟩ := spec_imp_exists (add_spec a b (by omega))
  exact ⟨y, hy, by rw [ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add, if_pos h, hv]⟩

omit X in
theorem model_sub (a b : moulin_majority_full_ring.ring.integer.Held) (h : |a.val - b.val| < 2 ^ 53) :
    ∃ r, moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub a b = ok r ∧
      ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub ⟨a.val⟩ ⟨b.val⟩ = ok ⟨r.val⟩ := by
  obtain ⟨y, hy, hv⟩ := spec_imp_exists (sub_spec a b (by omega))
  exact ⟨y, hy, by rw [ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub, if_pos h, hv]⟩
end

/-- Each call of the model of Held that gives a value, on values that words hold, gives what the translated call gives on
those words. -/
structure Follows (X : MoulinMajority.Rust.Ext) : Prop where
  zero : ring.integer.Held.ZERO = ok ⟨moulin_majority_full_ring.ring.integer.Held.ZERO.val⟩
  «of» : ∀ x h, ring.integer.Held.of x = ok h → ∃ r, moulin_majority_full_ring.ring.integer.Held.of x = ok r ∧ h = ⟨r.val⟩
  integer : ∀ (a : I64) y, ring.integer.Held.integer ⟨a.val⟩ = ok y → moulin_majority_full_ring.ring.integer.Held.integer a = ok y
  times : ∀ (a b : I64) h, ring.integer.Held.times (X := X) ⟨a.val⟩ ⟨b.val⟩ = ok h →
    ∃ r, moulin_majority_full_ring.ring.integer.Held.times a b = ok r ∧ h = ⟨r.val⟩
  least : ∀ (a : I64) h, ring.integer.Held.least (X := X) ⟨a.val⟩ = ok h →
    ∃ r, moulin_majority_full_ring.ring.integer.Held.least a = ok r ∧ h = ⟨r.val⟩
  clone : ∀ (a : I64) h, ring.integer.Held.Insts.CoreCloneClone.clone ⟨a.val⟩ = ok h →
    ∃ r, moulin_majority_full_ring.ring.integer.Held.Insts.CoreCloneClone.clone a = ok r ∧ h = ⟨r.val⟩
  add : ∀ (a b : I64) h, ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add ⟨a.val⟩ ⟨b.val⟩ = ok h →
    ∃ r, moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add a b = ok r ∧ h = ⟨r.val⟩
  sub : ∀ (a b : I64) h, ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub ⟨a.val⟩ ⟨b.val⟩ = ok h →
    ∃ r, moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub a b = ok r ∧ h = ⟨r.val⟩

theorem ok_eq {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem of_ite {α : Type} {c : Prop} [Decidable c] {a b : α} (h : (if c then ok a else fail .panic : Result α) = ok b) :
    c := by
  by_contra hc; rw [if_neg hc] at h; simp at h

theorem follows (X : MoulinMajority.Rust.Ext) (ht : X.heldTimes = codeTimes) (hl : X.heldLeast = codeLeast) : Follows X where
  zero := by unfold ring.integer.Held.ZERO moulin_majority_full_ring.ring.integer.Held.ZERO; rfl
  «of» x h e := by
    have c := of_ite e
    rw [ring.integer.Held.of, if_pos c] at e
    exact ⟨x, rfl, (ok_eq e).symm⟩
  integer a y e := by
    unfold ring.integer.Held.integer at e
    split at e
    · rw [← ok_eq e]; unfold moulin_majority_full_ring.ring.integer.Held.integer
      congr 1; exact IScalar.eq_of_val_eq (by simp)
    · simp at e
  times a b h e := by
    obtain ⟨r, hr, hm⟩ := model_times ht a b (of_ite e)
    exact ⟨r, hr, ok_eq (e.symm.trans hm)⟩
  least a h e := by
    obtain ⟨r, hr, hm⟩ := model_least hl a (of_ite e)
    exact ⟨r, hr, ok_eq (e.symm.trans hm)⟩
  clone a h e := ⟨a, rfl, (ok_eq e).symm⟩
  add a b h e := by
    obtain ⟨r, hr, hm⟩ := model_add a b (of_ite e)
    exact ⟨r, hr, ok_eq (e.symm.trans hm)⟩
  sub a b h e := by
    obtain ⟨r, hr, hm⟩ := model_sub a b (of_ite e)
    exact ⟨r, hr, ok_eq (e.symm.trans hm)⟩

theorem heldExt_follows (C : ∀ g, Calls g) (g : Tables) : Follows (heldExt C g) := follows _ rfl rfl
end moulin_majority_full.ring
