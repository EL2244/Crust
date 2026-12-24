import Refine.MoulinUnaided.Statement.Ring
import Rust.Std.Spec
/-! # src/ring/int192.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open ring.int192
set_option maxRecDepth 4000
set_option exponentiation.threshold 400

/-- All ones if p holds, and else 0. -/
def Mask (w : U64) (p : Prop) : Prop := (p → w.val = 2 ^ 64 - 1) ∧ (¬ p → w.val = 0)
/-- A word read with its sign. -/
def signed (w : U64) : ℤ := Int.bmod w.val (2 ^ 64)
/-- The value modulo 2^192, with a sign. -/
abbrev wrap (x : ℤ) : ℤ := Int.bmod x (2 ^ 192)
theorem wrap_def (x : ℤ) : wrap x = if x % 2 ^ 192 < 2 ^ 191 then x % 2 ^ 192 else x % 2 ^ 192 - 2 ^ 192 := by
  simp only [wrap, Int.bmod_def]; norm_num
theorem wrap_eq {x : ℤ} (h : |x| < 2 ^ 191) : wrap x = x := by rw [wrap_def]; rw [abs_lt] at h; split <;> omega
theorem wrap_congr {x y : ℤ} (h : x % 2 ^ 192 = y % 2 ^ 192) : wrap x = wrap y := by rw [wrap_def, wrap_def, h]
theorem wrap_mod (x : ℤ) : ∃ t, wrap x = x + 2 ^ 192 * t := by
  rw [wrap_def]; split
  · exact ⟨-(x / 2 ^ 192), by omega⟩
  · exact ⟨-(x / 2 ^ 192) - 1, by omega⟩
theorem big_range (x : I192) : -2 ^ 191 ≤ big x ∧ big x < 2 ^ 191 := by
  have := wrap_def ((x.val[0]!).val + 2 ^ 64 * (x.val[1]!).val + 2 ^ 128 * (x.val[2]!).val)
  unfold big; unfold wrap at this; rw [this]; split <;> omega
theorem big_make (a b c : U64) : big (Array.make 3#usize [a, b, c]) = wrap (a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val) := by
  have : (Array.make 3#usize [a, b, c]).val = [a, b, c] := by simp
  unfold big; rw [this]; rfl
theorem three (x : I192) : ∃ a b c : U64, x = Array.make 3#usize [a, b, c] := by
  have h := x.property
  match e : x.val, h with
  | [a, b, c], _ => exact ⟨a, b, c, Std.Array.ext _ _ (by simp [e])⟩
theorem lt64 (a : U64) : a.val < 2 ^ 64 := by scalar_tac
/-- The value of three words. -/
theorem big_three (a b c : U64) : big (Array.make 3#usize [a, b, c]) =
    a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val - if c.val < 2 ^ 63 then 0 else 2 ^ 192 := by
  have := lt64 a; have := lt64 b; have := lt64 c
  rw [big_make, wrap_def]; split <;> split <;> omega
theorem big_word (x : I192) : ((x.val[0]!).val : ℤ) = big x % 2 ^ 64 := by
  obtain ⟨a, b, c, rfl⟩ := three x
  have := lt64 a; rw [big_three]; simp only [Array.make_val, List.getElem!_cons_zero]; split <;> omega
theorem big_zero : big I192.ZERO = 0 := by
  have : I192.ZERO = Array.make 3#usize [0#u64, 0#u64, 0#u64] := by unfold I192.ZERO; exact Std.Array.ext _ _ (by simp)
  rw [this, big_three]; simp
theorem big_one : big I192.ONE = 1 := by unfold I192.ONE; rw [big_three]; simp
theorem signed_def (w : U64) : signed w = if w.val < 2 ^ 63 then (w.val : ℤ) else w.val - 2 ^ 64 := by
  have := lt64 w; unfold signed; rw [Int.bmod_def]; norm_num; split <;> split <;> omega
theorem hcast64 {ty} (x : IScalar ty) : ((IScalar.hcast .U64 x).val : ℤ) = x.val % 2 ^ 64 := by
  rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
theorem not64 (a : U64) : (~~~a).val = 2 ^ 64 - 1 - a.val := by
  show (~~~a.bv).toNat = _; rw [BitVec.toNat_not]; rfl
@[step] theorem carried_spec (a b c : U64) :
    carried a b c ⦃ r => r.1.val + 2 ^ 64 * r.2.val = a.val + b.val + c.val ∧ r.2.val ≤ 2 ⦄ := by
  unfold carried
  step*
  have := lt64 a; have := lt64 b; have := lt64 c
  simp only [*, UScalar.cast_val_eq, core.num.U128.wrapping_add_val_eq, UScalarTy.numBits, UScalar.size, Nat.shiftRight_eq_div_pow]
  omega
variable (a b : I192)
theorem from_i64_spec (x : I64) : I192.from_i64 x ⦃ r => big r = x.val ⦄ := by
  unfold I192.from_i64
  step*
  have h1 := hcast64 i; have h2 := hcast64 x
  rw [big_three]; rw [Scalar.shr_eq] at i_post; subst_vars
  have : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by scalar_tac
  split <;> omega
theorem from_i128_spec (x : I128) : I192.from_i128 x ⦃ r => big r = x.val ⦄ := by
  unfold I192.from_i128
  step*
  have h1 := hcast64 i1; have h2 := hcast64 x; have h3 := hcast64 i3
  rw [big_three]; rw [Scalar.shr_eq] at i1_post i3_post; subst_vars
  have : -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 := by scalar_tac
  split <;> omega
theorem low_i64_spec : I192.low_i64 a ⦃ r => r.val = Int.bmod (big a) (2 ^ 64) ⦄ := by
  have := big_word a
  unfold I192.low_i64
  step*
  rw [UScalar.hcast_val_eq, i_post, ← getElem!_pos a.val 0 (by simp), this]
  simp only [IScalarTy.numBits, Int.bmod_def]; push_cast; split <;> split <;> omega
theorem low_i128_spec : I192.low_i128 a ⦃ r => r.val = Int.bmod (big a) (2 ^ 128) ⦄ := by
  obtain ⟨x, y, z, rfl⟩ := three a
  unfold I192.low_i128
  step*
  have := lt64 x; have := lt64 y
  have e0 : i1.val = x.val := by simp [*]
  have e1 : i4.val = y.val * 2 ^ 64 := by
    have : i3.val = y.val := by simp [*]
    rw [i4_post, this, Nat.shiftLeft_eq, U128.size_eq]; omega
  have e : i5.val = x.val + y.val * 2 ^ 64 := by rw [i5_post, Scalar.or_high (k := 64) (by omega) e1, e0]
  rw [UScalar.hcast_val_eq, e, big_three]
  simp only [IScalarTy.numBits, Int.bmod_def]; push_cast; split <;> split <;> split <;> omega
theorem big_add : I192.add a b ⦃ r => big r = wrap (big a + big b) ⦄ := by
  obtain ⟨a0, a1, a2, rfl⟩ := three a
  obtain ⟨b0, b1, b2, rfl⟩ := three b
  unfold I192.add
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  rw [big_make, big_three, big_three]; apply wrap_congr; split <;> split <;> omega
theorem big_sub : I192.sub a b ⦃ r => big r = wrap (big a - big b) ⦄ := by
  obtain ⟨a0, a1, a2, rfl⟩ := three a
  obtain ⟨b0, b1, b2, rfl⟩ := three b
  unfold I192.sub
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have := lt64 b0; have := lt64 b1; have := lt64 b2
  subst_vars
  simp only [not64] at *
  rw [big_make, big_three, big_three]; apply wrap_congr; split <;> split <;> omega
theorem big_negate : I192.negate a ⦃ r => big r = wrap (-big a) ⦄ := by
  unfold I192.negate
  exact spec_mono (big_sub _ _) fun r h => by rw [h, big_zero, zero_sub]
theorem pow2_spec (k : U32) (h : k.val < 191) : I192.pow2 k ⦃ r => big r = 2 ^ k.val ⦄ := by
  unfold I192.pow2
  step*
  have e2 : i2.val = k.val / 64 := by rw [i2_post, ← i1_post]; simp
  have e3 : i3.val = 2 ^ (k.val % 64) := by
    rw [i3_post, i_post, Nat.shiftLeft_eq, U64.size_eq]; simp only [one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ _ < 2 ^ 64)
  have hk : (2 : ℤ) ^ k.val = 2 ^ (64 * (k.val / 64)) * i3.val := by rw [e3]; push_cast; rw [← pow_add]; congr 1; omega
  have small : k.val / 64 = 2 → i3.val < 2 ^ 63 := fun _ => e3 ▸ Nat.pow_lt_pow_right (by norm_num) (by omega)
  have w : words1.val = [0#u64, 0#u64, 0#u64].set (k.val / 64) i3 := by rw [words1_post]; simp [e2]
  have c : k.val / 64 = 0 ∨ k.val / 64 = 1 ∨ k.val / 64 = 2 := by omega
  have := lt64 i3
  rw [hk]; unfold big; rw [w]
  rcases c with c | c | c <;> rw [c] <;> simp only [List.set_cons_zero, List.set_cons_succ] <;>
    refine (wrap_eq ?_).trans ?_ <;> simp <;> omega
theorem mul_u64_spec (k : U64) : I192.mul_u64 a k ⦃ r => big r = wrap (big a * k.val) ⦄ := by
  obtain ⟨x, y, z, rfl⟩ := three a
  have b (u : U64) : u.val * k.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := lt64 u; omega) (by have := lt64 k; omega)
  have c (u : U64) : (UScalar.cast .U128 u).val = u.val := by simp
  have bx := b x; have bz := b y; have bw := b z
  unfold I192.mul_u64
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have e : big (Array.make 3#usize [x, y, z]) * k.val = (x.val * k.val : ℕ) + 2 ^ 64 * (y.val * k.val : ℕ) +
      2 ^ 128 * (z.val * k.val : ℕ) - 2 ^ 192 * if z.val < 2 ^ 63 then 0 else (k.val : ℤ) := by
    rw [big_three]; push_cast; split <;> ring
  rw [e, big_make]; apply wrap_congr
  simp only [*, UScalar.cast_val_eq, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq, UScalarTy.numBits,
    UScalar.size, Nat.shiftRight_eq_div_pow]
  clear * - bx bz bw
  generalize x.val * k.val = p at *; generalize y.val * k.val = q at *; generalize z.val * k.val = r at *
  generalize (if z.val < 2 ^ 63 then 0 else (k.val : ℤ)) = t
  omega
theorem ones_and {m : U64} (h : m.val = 2 ^ 64 - 1) (x : U64) : (x &&& m).val = x.val := by
  rw [Scalar.and_low (k := 64) h]; exact Nat.mod_eq_of_lt (lt64 x)
theorem zero_and {m : U64} (h : m.val = 0) (x : U64) : (x &&& m).val = 0 := by rw [UScalar.val_and, h]; simp
/-- Words 0 and 1 moved up by one word. -/
theorem big_up (x : I192) (u v : U64) (hu : u.val = (x.val[0]!).val) (hv : v.val = (x.val[1]!).val) :
    ∃ t, big (Array.make 3#usize [0#u64, u, v]) = 2 ^ 64 * big x + 2 ^ 192 * t := by
  obtain ⟨p, q, r, rfl⟩ := three x
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hu hv
  rw [big_three, big_three, hu, hv]
  refine ⟨-r.val + (if r.val < 2 ^ 63 then 0 else 2 ^ 64) - if q.val < 2 ^ 63 then 0 else 1, ?_⟩
  split <;> split <;> simp <;> ring
theorem mul_i64_spec (k : I64) : I192.mul_i64 a k ⦃ r => big r = wrap (big a * k.val) ⦄ := by
  unfold I192.mul_i64
  step
  refine spec_bind (mul_u64_spec _ _) fun whole hw => ?_
  step*
  refine spec_mono (big_sub _ _) fun r hr => ?_
  have h1 := hcast64 i1; have h2 := hcast64 k
  rw [← i2_post, ← mask_post] at h1; rw [← i_post] at h2
  have : -2 ^ 63 ≤ k.val ∧ k.val < 2 ^ 63 := by scalar_tac
  rw [Scalar.shr_eq] at i1_post
  obtain ⟨s, hs⟩ := wrap_mod (big a * i.val)
  rw [hr, hw, hs]; apply wrap_congr
  by_cases neg : k.val < 0
  · have m : mask.val = 2 ^ 64 - 1 := by clear * - h1 i1_post neg this; omega
    obtain ⟨t, ht⟩ := big_up a i4 i6 (by rw [i4_post, ones_and m, i3_post]; simp) (by rw [i6_post, ones_and m, i5_post]; simp)
    have : (i.val : ℤ) = k.val + 2 ^ 64 := by clear * - h2 neg this; omega
    rw [ht, this, mul_add]; clear * -; generalize big a * k.val = p; generalize big a = q; omega
  · have m : mask.val = 0 := by clear * - h1 i1_post neg this; omega
    have : (i.val : ℤ) = k.val := by clear * - h2 neg this; omega
    rw [big_three, i4_post, i6_post, zero_and m, zero_and m, this]; generalize big a * k.val = p; simp
theorem mul_i128_spec (k : I128) : I192.mul_i128 a k ⦃ r => big r = wrap (big a * k.val) ⦄ := by
  unfold I192.mul_i128
  step
  refine spec_bind (mul_u64_spec _ _) fun low hl => ?_
  step; step
  refine spec_bind (mul_i64_spec _ _) fun high hh => ?_
  step*
  refine spec_mono (big_add _ _) fun r hr => ?_
  have h2 := hcast64 k
  rw [← i_post] at h2
  have : -2 ^ 127 ≤ k.val ∧ k.val < 2 ^ 127 := by scalar_tac
  rw [Scalar.shr_eq] at i1_post
  have e2 : i2.val = k.val / 2 ^ 64 := by
    rw [i2_post, IScalar.cast_val_eq, i1_post]; simp only [IScalarTy.numBits, Int.bmod_def]; norm_num; split <;> omega
  obtain ⟨t, ht⟩ := big_up high i3 i4 (by simp [i3_post]) (by simp [i4_post])
  obtain ⟨s, hs⟩ := wrap_mod (big a * i.val); obtain ⟨s', hs'⟩ := wrap_mod (big a * i2.val)
  have e : big a * k.val = big a * i.val + 2 ^ 64 * (big a * i2.val) := by
    have : k.val = i.val + 2 ^ 64 * i2.val := by clear * - h2 e2; omega
    conv_lhs => rw [this]
    ring
  rw [hr, ht, hl, hh, hs, hs', e]; apply wrap_congr
  generalize big a * i.val = p; generalize big a * i2.val = q; omega
theorem or_add {v lo k : ℕ} (h : lo < 2 ^ k) : v * 2 ^ k ||| lo = v * 2 ^ k + lo := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h]
theorem up_mod (m : ℕ) {s : ℕ} (h : s ≤ 64) : m * 2 ^ s % 2 ^ 64 = m % 2 ^ (64 - s) * 2 ^ s := by
  conv_lhs => rw [show 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s by rw [← pow_add]; congr 1; omega]
  exact Nat.mul_mod_mul_right _ _ _
theorem down_lt {m s : ℕ} (hm : m < 2 ^ 64) (h : s ≤ 64) : m / 2 ^ (64 - s) < 2 ^ s := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rwa [show s + (64 - s) = 64 by omega]
theorem shl_spec (k : U32) (h : k.val < 192) : I192.shl a k ⦃ r => big r = wrap (big a * 2 ^ k.val) ⦄ := by
  obtain ⟨x, y, z, rfl⟩ := three a
  unfold I192.shl
  step; step; step; step; step
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  refine spec_bind (Pₘ := fun m : Array U64 3#usize => ∃ p q r : U64, m = Array.make 3#usize [p, q, r] ∧
      ∃ t : ℤ, (p.val : ℤ) + 2 ^ 64 * q.val + 2 ^ 128 * r.val =
        big (Array.make 3#usize [a, b, c]) * 2 ^ (64 * (k.val / 64)) + 2 ^ 192 * t) ?_ ?_
  · rw [big_three]; split <;> rw [spec_ok]
    · have : k.val / 64 = 0 := by rw [← words_post]; rfl
      refine ⟨_, _, _, rfl, if c.val < 2 ^ 63 then 0 else 1, ?_⟩; rw [this]; split <;> ring
    · have : k.val / 64 = 1 := by rw [← words_post]; rfl
      refine ⟨_, _, _, rfl, -c.val + if c.val < 2 ^ 63 then 0 else 2 ^ 64, ?_⟩; rw [this]; split <;> simp <;> ring
    · rename_i h0 h1
      have : k.val / 64 = 2 := by
        have h0 : words.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        have h1 : words.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq e)
        omega
      refine ⟨_, _, _, rfl, -b.val - 2 ^ 64 * c.val + if c.val < 2 ^ 63 then 0 else 2 ^ 128, ?_⟩
      rw [this]; split <;> simp <;> ring
  rintro _ ⟨p, q, r, rfl, t, ht⟩
  have hk : (2 : ℤ) ^ k.val = 2 ^ (64 * (k.val / 64)) * 2 ^ bits.val := by rw [← pow_add]; congr 1; omega
  rw [hk, ← mul_assoc]; generalize big (Array.make 3#usize [a, b, c]) * 2 ^ (64 * (k.val / 64)) = V at *
  split
  · have : bits.val = 0 := by scalar_tac
    simp only [spec_ok, big_make, this, ht]; apply wrap_congr; omega
  have hb : 0 < bits.val ∧ bits.val < 64 := by scalar_tac
  clear bits_post hk
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have up (m : U64) : m.val <<< bits.val % U64.size = m.val % 2 ^ (64 - bits.val) * 2 ^ bits.val := by
    rw [Nat.shiftLeft_eq, U64.size_eq]; exact up_mod _ hb.2.le
  have whole (m : ℕ) : (m : ℤ) * 2 ^ bits.val =
      (m % 2 ^ (64 - bits.val) * 2 ^ bits.val : ℕ) + 2 ^ 64 * (m / 2 ^ (64 - bits.val) : ℕ) := by
    have : 2 ^ 64 = 2 ^ (64 - bits.val) * 2 ^ bits.val := by rw [← pow_add]; congr 1; omega
    have e := Nat.mod_add_div m (2 ^ (64 - bits.val))
    have : m * 2 ^ bits.val = m % 2 ^ (64 - bits.val) * 2 ^ bits.val + 2 ^ 64 * (m / 2 ^ (64 - bits.val)) := by
      rw [this]; conv_lhs => rw [← e]
      ring
    exact_mod_cast this
  have e1 : i1.val = p.val % 2 ^ (64 - bits.val) * 2 ^ bits.val := by simp only [*]
  have e7 : i7.val = q.val % 2 ^ (64 - bits.val) * 2 ^ bits.val + p.val / 2 ^ (64 - bits.val) := by
    simp only [*, UScalar.val_or, Nat.shiftRight_eq_div_pow]; exact or_add (down_lt (lt64 p) hb.2.le)
  have e13 : i13.val = r.val % 2 ^ (64 - bits.val) * 2 ^ bits.val + q.val / 2 ^ (64 - bits.val) := by
    simp only [*, UScalar.val_or, Nat.shiftRight_eq_div_pow]; exact or_add (down_lt (lt64 q) hb.2.le)
  have hV : V * 2 ^ bits.val = p.val * 2 ^ bits.val + 2 ^ 64 * (q.val * 2 ^ bits.val) + 2 ^ 128 * (r.val * 2 ^ bits.val) -
      2 ^ 192 * (t * 2 ^ bits.val) := by rw [show V = _ - 2 ^ 192 * t from eq_sub_of_add_eq ht.symm]; ring
  rw [big_make, hV, whole, whole, whole, e1, e7, e13]; apply wrap_congr
  generalize t * 2 ^ bits.val = t'; generalize 2 ^ (64 - bits.val) = C; generalize 2 ^ bits.val = B
  generalize p.val % C * B = p1; generalize q.val % C * B = q1; generalize r.val % C * B = r1
  generalize p.val / C = p2; generalize q.val / C = q2; generalize r.val / C = r2
  omega
theorem shr_spec (k : U32) (h : k.val < 192) : I192.shr a k ⦃ r => big r = big a / 2 ^ k.val ⦄ := by
  obtain ⟨x, y, z, rfl⟩ := three a
  unfold I192.shr
  step; step; step; step; step; step; step; step
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst a_post b_post c_post
  have sg : sign.val = if c.val < 2 ^ 63 then 0 else 2 ^ 64 - 1 := by
    have h1 := hcast64 i1; have h2 := signed_def c; have := lt64 c
    have : i.val = signed c := by rw [i_post, UScalar.hcast_val_eq]; rfl
    rw [← sign_post] at h1; rw [Scalar.shr_eq] at i1_post
    rw [this] at i1_post; rw [i1_post] at h1
    clear * - h1 h2; have := lt64 c; split at h2 <;> simp only [*, if_true, if_false] <;> omega
  have := lt64 a; have := lt64 b; have := lt64 c
  refine spec_bind (Pₘ := fun m : Array U64 3#usize => ∃ p q r : U64, m = Array.make 3#usize [p, q, r] ∧
      big m = big (Array.make 3#usize [a, b, c]) / 2 ^ (64 * (k.val / 64))) ?_ ?_
  · split <;> rw [spec_ok] <;> refine ⟨_, _, _, rfl, ?_⟩
    · have : k.val / 64 = 0 := by rw [← words_post]; rfl
      simp [this]
    · have : k.val / 64 = 1 := by rw [← words_post]; rfl
      rw [this, big_three, big_three, sg]; clear * - this; have := lt64 a; have := lt64 b; have := lt64 c
      split <;> simp <;> omega
    · rename_i h0 h1
      have : k.val / 64 = 2 := by
        have h0 : words.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        have h1 : words.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq e)
        omega
      rw [this, big_three, big_three, sg]; clear * - this; have := lt64 a; have := lt64 b; have := lt64 c
      split <;> simp <;> omega
  rintro _ ⟨p, q, r, rfl, ht⟩
  have hk : (2 : ℤ) ^ k.val = 2 ^ (64 * (k.val / 64)) * 2 ^ bits.val := by
    rw [← pow_add, show 64 * (k.val / 64) + bits.val = k.val by clear * - bits_post; omega]
  have nn : (0 : ℤ) ≤ 2 ^ (64 * (k.val / 64)) := by clear * -; exact pow_nonneg zero_le_two _
  rw [hk, ← Int.ediv_ediv_of_nonneg nn, ← ht]
  split
  · have : bits.val = 0 := by scalar_tac
    simp only [spec_ok, this, pow_zero, Int.ediv_one]
  have hb : 0 < bits.val ∧ bits.val < 64 := by scalar_tac
  clear bits_post hk ht sg
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have up (m : U64) : m.val <<< (64 - bits.val) % U64.size = m.val % 2 ^ bits.val * 2 ^ (64 - bits.val) := by
    rw [Nat.shiftLeft_eq, U64.size_eq]
    have := up_mod m.val (s := 64 - bits.val) (by omega); rwa [show 64 - (64 - bits.val) = bits.val by omega] at this
  have down (m : U64) : m.val / 2 ^ bits.val < 2 ^ (64 - bits.val) := by
    have := down_lt (lt64 m) (s := 64 - bits.val) (by omega); rwa [show 64 - (64 - bits.val) = bits.val by omega] at this
  have e10 : i10.val = q.val % 2 ^ bits.val * 2 ^ (64 - bits.val) + p.val / 2 ^ bits.val := by
    simp only [*, UScalar.val_or, Nat.shiftRight_eq_div_pow]; rw [Nat.lor_comm]; exact or_add (down p)
  have e16 : i16.val = r.val % 2 ^ bits.val * 2 ^ (64 - bits.val) + q.val / 2 ^ bits.val := by
    simp only [*, UScalar.val_or, Nat.shiftRight_eq_div_pow]; rw [Nat.lor_comm]; exact or_add (down q)
  have e3 : i3.val = signed r := by rw [i3_post, UScalar.hcast_val_eq, i2_post]; rfl
  have et := hcast64 i4
  rw [← top_post, i4_post, Scalar.shr_eq, e3] at et
  have BC : (2 : ℤ) ^ bits.val * 2 ^ (64 - bits.val) = 2 ^ 64 := by rw [← pow_add, show bits.val + (64 - bits.val) = 64 by omega]
  have sr := signed_def r
  have pos : (0 : ℤ) < 2 ^ bits.val := pow_pos (by norm_num) _
  have rng : -2 ^ 63 ≤ signed r / 2 ^ bits.val ∧ signed r / 2 ^ bits.val < 2 ^ 63 := by
    have : -2 ^ 63 ≤ signed r ∧ signed r < 2 ^ 63 := by clear * - sr; have := lt64 r; split at sr <;> omega
    clear * - this pos; generalize (2 : ℤ) ^ bits.val = B at *; generalize signed r = s at *
    constructor
    · apply Int.le_ediv_of_mul_le pos; omega
    · apply Int.ediv_lt_of_lt_mul pos; omega
  have hr : (r.val : ℤ) % 2 ^ bits.val = signed r % 2 ^ bits.val := by
    rw [sr]; split
    · rfl
    · rw [← BC, Int.sub_mul_emod_self_left]
  have M : big (Array.make 3#usize [p, q, r]) = p.val + 2 ^ 64 * q.val + 2 ^ 128 * signed r := by
    rw [big_three, sr]; split <;> ring
  have R : big (Array.make 3#usize [i10, i16, top]) = i10.val + 2 ^ 64 * i16.val + 2 ^ 128 * (signed r / 2 ^ bits.val) := by
    rw [big_three]; clear * - et rng; split <;> omega
  rw [M, R, e10, e16]; push_cast; rw [hr]
  clear * - pos BC; generalize (2 : ℤ) ^ (64 - bits.val) = C at *; generalize (2 : ℤ) ^ bits.val = B at *
  generalize signed r = s; generalize (p.val : ℤ) = x; generalize (q.val : ℤ) = y
  refine ((Int.ediv_emod_unique (r := x % B) pos).2 ⟨?_, Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩).1.symm
  linear_combination Int.emod_add_mul_ediv x B + 2 ^ 64 * Int.emod_add_mul_ediv y B + 2 ^ 128 * Int.emod_add_mul_ediv s B +
    (y % B + 2 ^ 64 * (s % B)) * BC
theorem rounded_spec (k : U32) (h : 1 ≤ k.val ∧ k.val < 192) :
    I192.rounded a k ⦃ r => big r = wrap (big a + 2 ^ (k.val - 1)) / 2 ^ k.val ⦄ := by
  unfold I192.rounded
  step
  refine spec_bind (pow2_spec _ (by omega)) fun p hp => spec_bind (big_add _ _) fun s hs => ?_
  exact spec_mono (shr_spec _ _ h.2) fun r hr => by rw [hr, hs, hp, i_post]
theorem sign_spec : I192.sign a ⦃ r => Mask r (big a < 0) ⦄ := by
  obtain ⟨x, y, c, rfl⟩ := three a
  unfold I192.sign
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have h1 := hcast64 i2; have h2 := signed_def c
  have : i1.val = signed c := by rw [i1_post, UScalar.hcast_val_eq, i_post]; rfl
  rw [Scalar.shr_eq] at i2_post
  generalize IScalar.hcast .U64 i2 = w at *
  rw [this] at i2_post; rw [i2_post] at h1
  rw [big_three]; clear * - h1 h2
  have := lt64 x; have := lt64 y; have := lt64 c
  constructor <;> split at h2 <;> simp only [*, if_true, if_false] <;> omega
theorem Mask.bv {w : U64} {p : Prop} (h : Mask w p) : (p → w.bv = BitVec.allOnes 64) ∧ (¬ p → w.bv = 0) :=
  ⟨fun x => BitVec.eq_of_toNat_eq (h.1 x), fun x => BitVec.eq_of_toNat_eq (h.2 x)⟩
theorem select_spec {w : U64} {p : Prop} (h : Mask w p) :
    I192.select w a b ⦃ r => (p → r = a) ∧ (¬ p → r = b) ⦄ := by
  obtain ⟨a0, a1, a2, rfl⟩ := three a
  obtain ⟨b0, b1, b2, rfl⟩ := three b
  have on (x y : U64) (hp : p) : y ^^^ (w &&& (x ^^^ y)) = x := Scalar.ueq (by
    simp only [UScalar.bv_xor, UScalar.bv_and, h.bv.1 hp, BitVec.allOnes_and]; ext i; simp)
  have off (x y : U64) (hp : ¬ p) : y ^^^ (w &&& (x ^^^ y)) = y := Scalar.ueq (by
    simp only [UScalar.bv_xor, UScalar.bv_and, h.bv.2 hp]; ext i; simp)
  unfold I192.select
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have e := @UScalar.eq_of_val_eq .U64
  obtain rfl := e i3_post; obtain rfl := e i4_post; obtain rfl := e i5_post; obtain rfl := e i9_post
  obtain rfl := e i10_post; obtain rfl := e i11_post; obtain rfl := e i15_post; obtain rfl := e i16_post
  obtain rfl := e i17_post
  subst_vars
  exact ⟨fun hp => Std.Array.ext _ _ (by simp [on _ _ hp]), fun hp => Std.Array.ext _ _ (by simp [off _ _ hp])⟩
theorem Mask.or {v w : U64} {p q : Prop} (hv : Mask v p) (hw : Mask w q) : Mask (v ||| w) (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [Mask, hp, hq, hv.1, hv.2, hw.1, hw.2]
theorem Mask.congr {v : U64} {p q : Prop} (hv : Mask v p) (e : p ↔ q) : Mask v q := by rwa [← propext e]
theorem Mask.not {v : U64} {p : Prop} (hv : Mask v p) : Mask (~~~ v) (¬ p) :=
  ⟨fun h => by rw [not64, hv.2 h]; rfl, fun h => by rw [not64, hv.1 (not_not.1 h)]; rfl⟩
theorem Mask.zero : Mask 0#u64 False := ⟨False.elim, fun _ => rfl⟩
theorem Mask.eq_zero {v : U64} {p : Prop} (hv : Mask v p) : v = 0#u64 ↔ ¬ p :=
  ⟨fun e hp => by have := hv.1 hp; rw [e] at this; simp at this, fun h => UScalar.eq_of_val_eq (hv.2 h)⟩
theorem above_spec (ha : |big a| < 2 ^ 190) (hb : 0 ≤ big b ∧ big b < 2 ^ 190) :
    I192.above a b ⦃ r => Mask r (big b < |big a|) ⦄ := by
  unfold I192.above
  rw [abs_lt] at ha
  refine spec_bind (big_sub _ _) fun s hs => spec_bind (sign_spec _) fun u hu => spec_bind (big_add _ _) fun t ht =>
    spec_bind (sign_spec _) fun v hv => (spec_ok _).2 ((hu.or hv).congr ?_)
  rw [hs, ht, wrap_eq (by rw [abs_lt]; omega), wrap_eq (by rw [abs_lt]; omega), lt_abs]; omega
theorem less_spec (h : |big a - big b| < 2 ^ 191) : I192.less a b ⦃ r => Mask r (big a < big b) ⦄ := by
  unfold I192.less
  exact spec_bind (big_sub _ _) fun s hs => spec_mono (sign_spec _) fun u hu => hu.congr (by rw [hs, wrap_eq h]; omega)
theorem size_eq {n k : ℕ} (h : 2 ^ k ≤ n) (h' : n < 2 ^ (k + 1)) : n.size = k + 1 :=
  le_antisymm (Nat.size_le.2 h') (Nat.lt_size.2 h)
theorem zeros (x : U64) : (core.num.U64.leading_zeros x).val + Nat.size x.val = 64 := by
  have : (core.num.U64.leading_zeros x).val = if x.bv = 0 then 64 else 64 - Nat.log 2 x.val - 1 := by
    unfold core.num.U64.leading_zeros BitVec.leadingZeros
    simp only [UScalar.val, UScalarTy.numBits, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by split <;> omega)
  rw [this]
  split
  · rename_i h; have : x.val = 0 := congrArg BitVec.toNat h
    simp [this]
  · rename_i h
    have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have : Nat.log 2 x.val < 64 := Nat.log_lt_of_lt_pow h0 (lt64 x)
    rw [size_eq (Nat.pow_log_le_self 2 h0) (Nat.lt_pow_succ_log_self one_lt_two _)]; omega
theorem size_shift {lo x : ℕ} (k : ℕ) (h : lo < 2 ^ k) (hx : x ≠ 0) : (lo + 2 ^ k * x).size = k + x.size := by
  obtain ⟨s, hs⟩ : ∃ s, x.size = s + 1 := ⟨x.size - 1, by have := Nat.size_pos.2 (Nat.pos_of_ne_zero hx); omega⟩
  have h1 : 2 ^ s ≤ x := Nat.lt_size.1 (by omega)
  have h2 : x + 1 ≤ 2 ^ (s + 1) := Nat.size_le.1 hs.le
  rw [hs, ← add_assoc]; apply size_eq
  · rw [pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ k) h1]
  · rw [add_assoc, pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ k) h2]
theorem bits_spec (h : 0 ≤ big a) : I192.bits a ⦃ r => r.val = Nat.size (big a).toNat ⦄ := by
  obtain ⟨x, y, z, rfl⟩ := three a
  have := lt64 x; have := lt64 y; have := lt64 z
  have e : (big (Array.make 3#usize [x, y, z])).toNat = x.val + 2 ^ 64 * y.val + 2 ^ 128 * z.val := by
    rw [big_three] at h ⊢; split at h <;> simp only [*, if_true, if_false] <;> omega
  have zx := zeros x; have zy := zeros y; have zz := zeros z
  rw [e]; unfold I192.bits
  have ix0 : (Array.make 3#usize [x, y, z]).index_usize 0#usize = ok x := rfl
  have ix1 : (Array.make 3#usize [x, y, z]).index_usize 1#usize = ok y := rfl
  have ix2 : (Array.make 3#usize [x, y, z]).index_usize 2#usize = ok z := rfl
  simp only [ix0, ix1, ix2, bind_tc_ok, lift]
  clear e h ix0 ix1 ix2
  split
  · have nz : z.val ≠ 0 := by scalar_tac
    rw [size_shift 128 (by omega) nz]; step; step; omega
  have z0 : z.val = 0 := by scalar_tac
  split
  · have nz : y.val ≠ 0 := by scalar_tac
    rw [z0, mul_zero, add_zero, size_shift 64 (by omega) nz]; step; step; omega
  have y0 : y.val = 0 := by scalar_tac
  rw [z0, y0, mul_zero, mul_zero, add_zero, add_zero]; step; omega
end Refine.MoulinUnaided.Ring
