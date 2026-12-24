import Refine.Glaze.Proof.Base
import Refine.Glaze.Statement.Parts.Ranges
/-! # Fixed-point products -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow
namespace Fx
theorem c64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
theorem c128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
theorem lt128 (x : U128) : x.val < 2 ^ 128 := x.hBounds
theorem max128 : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
theorem size128 : UScalar.size .U128 = 2 ^ 128 := by rw [size_eq]; rfl
theorem oadd (x y : U128) : (core.num.U128.overflowing_add x y).1.val = (x.val + y.val) % 2 ^ 128 ∧
    ((core.num.U128.overflowing_add x y).2 = true ↔ 2 ^ 128 ≤ x.val + y.val) := by
  refine ⟨BitVec.toNat_add x.bv y.bv, ?_⟩
  show BitVec.uaddOverflow x.bv y.bv = true ↔ _
  simp [BitVec.uaddOverflow]
theorem osub (x y : U128) : (core.num.U128.overflowing_sub x y).1.val = (x.val + (2 ^ 128 - y.val)) % 2 ^ 128 ∧
    ((core.num.U128.overflowing_sub x y).2 = true ↔ x.val < y.val) := by
  refine ⟨?_, ?_⟩
  · show (x.bv - y.bv).toNat = _
    rw [BitVec.toNat_sub, Nat.add_comm]; rfl
  · show BitVec.usubOverflow x.bv y.bv = true ↔ _
    simp [BitVec.usubOverflow]
theorem fromBool128 (b : Bool) : (UScalar.cast_fromBool .U128 b).val = if b then 1 else 0 := by cases b <;> simp
theorem fromBool64 (b : Bool) : (UScalar.cast_fromBool .U64 b).val = if b then 1 else 0 := by cases b <;> simp
theorem mul_lt {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)
end Fx
open Fx

@[step] theorem wide_mul_spec (a b : U128) : fixed.wide_mul a b ⦃ hi lo => hi.val * 2 ^ 128 + lo.val = a.val * b.val ⦄ := by
  unfold fixed.wide_mul
  have ha := lt128 a; have hb := lt128 b
  have hm := max128
  simp only [lift, bind_tc_ok]
  step as ⟨a1, e1⟩
  step as ⟨b1, e2⟩
  rw [Nat.shiftRight_eq_div_pow] at e1 e2
  have x0 : (UScalar.cast .U128 (UScalar.cast .U64 a)).val = a.val % 2 ^ 64 := by rw [c128, c64]
  have y0 : (UScalar.cast .U128 (UScalar.cast .U64 b)).val = b.val % 2 ^ 64 := by rw [c128, c64]
  generalize UScalar.cast .U128 (UScalar.cast .U64 a) = a0 at x0 ⊢
  generalize UScalar.cast .U128 (UScalar.cast .U64 b) = b0 at y0 ⊢
  have l00 := mul_lt (a := a0.val) (b := b0.val) (by omega) (by omega)
  have l01 := mul_lt (a := a0.val) (b := b1.val) (by omega) (by omega)
  have l10 := mul_lt (a := a1.val) (b := b0.val) (by omega) (by omega)
  have l11 := mul_lt (a := a1.val) (b := b1.val) (by omega) (by omega)
  have whole : a.val * b.val = a0.val * b0.val + 2 ^ 64 * (a0.val * b1.val) + 2 ^ 64 * (a1.val * b0.val) + 2 ^ 128 * (a1.val * b1.val) := by
    have ea : a.val = a0.val + 2 ^ 64 * a1.val := by omega
    have eb : b.val = b0.val + 2 ^ 64 * b1.val := by omega
    rw [ea, eb]; ring
  step as ⟨p00, q00⟩
  step as ⟨p01, q01⟩
  step as ⟨p10, q10⟩
  step as ⟨p11, q11⟩
  rw [whole, ← q00, ← q01, ← q10, ← q11]
  rw [← q00] at l00; rw [← q01] at l01; rw [← q10] at l10; rw [← q11] at l11
  step as ⟨i2, f2⟩
  have f4 : (UScalar.cast .U128 (UScalar.cast .U64 p01)).val = p01.val % 2 ^ 64 := by rw [c128, c64]
  have f7 : (UScalar.cast .U128 (UScalar.cast .U64 p10)).val = p10.val % 2 ^ 64 := by rw [c128, c64]
  have f9 : (UScalar.cast .U128 (UScalar.cast .U64 p00)).val = p00.val % 2 ^ 64 := by rw [c128, c64]
  rw [Nat.shiftRight_eq_div_pow] at f2
  step as ⟨i5, f5⟩
  step as ⟨mid, fm⟩
  step as ⟨i10, f10⟩
  step as ⟨i11, f11⟩
  rw [Nat.shiftRight_eq_div_pow] at f11
  step as ⟨i12, f12⟩
  step as ⟨i13, f13⟩
  rw [Nat.shiftRight_eq_div_pow] at f13
  step as ⟨i14, f14⟩
  step as ⟨i15, f15⟩
  rw [Nat.shiftRight_eq_div_pow] at f15
  step as ⟨hi, fh⟩
  have g10 : i10.val = mid.val % 2 ^ 64 * 2 ^ 64 := by
    rw [f10, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  rw [or_high (k := 64) (by omega) g10]
  omega

namespace Fx
@[step] theorem mask_spec (b : Bool) : fixed.mask b ⦃ m => Mask m (b = true) ⦄ := by
  unfold fixed.mask
  simp only [lift, bind_tc_ok, core.hint.black_box, spec_ok]
  exact mask_of_neg rfl (by rw [c128, fromBool64])
theorem hcastU (x : I128) : ((IScalar.hcast .U128 x).val : ℤ) = x.val % 2 ^ 128 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
theorem hcastI (x : U128) : (UScalar.hcast .I128 x).val = (x.val : ℤ).bmod (2 ^ 128) := by
  rw [UScalar.hcast_val_eq]; rfl
theorem bnd (x : I128) : -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 := x.hBounds
theorem wsub (x y : U128) : (core.num.U128.wrapping_sub x y).val = (x.val + (2 ^ 128 - y.val)) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_sub_val_eq, size128]
@[step] theorem split_spec (x : I128) : fixed.split x ⦃ m s => (m.val : ℤ) = |x.val| ∧ Mask s (x.val < 0) ⦄ := by
  unfold fixed.split
  step as ⟨s, hs⟩
  have hs : Mask s (x.val < 0) := hs.congr (by simp)
  simp only [lift, bind_tc_ok, spec_ok]
  refine ⟨?_, hs⟩
  have h1 := hs.xor_val (IScalar.hcast .U128 x)
  have h2 := hs.val
  have h3 := hcastU x
  have h4 := bnd x
  rw [wsub, h1, h2]
  simp only [UScalarTy.numBits]
  split
  · rw [abs_of_neg ‹_›]; omega
  · rw [abs_of_nonneg (by omega)]; omega
theorem bmod_congr {x y : ℤ} (h : x % 2 ^ 128 = y % 2 ^ 128) : x.bmod (2 ^ 128) = y.bmod (2 ^ 128) := by
  have e : ((2 ^ 128 : ℕ) : ℤ) = 2 ^ 128 := by norm_cast
  simp only [Int.bmod, e, h]
theorem join_spec (m s : U128) {c : Prop} [Decidable c] (hs : Mask s c) :
    fixed.join m s ⦃ r => r.val = (if c then -(m.val : ℤ) else m.val).bmod (2 ^ 128) ⦄ := by
  unfold fixed.join
  simp only [lift, bind_tc_ok, spec_ok]
  have h1 := hs.xor_val m
  have h2 := hs.val
  have h3 := lt128 m
  rw [hcastI, wsub, h1, h2]
  simp only [UScalarTy.numBits]
  split
  · apply bmod_congr; omega
  · apply bmod_congr; omega
theorem bmod128 {x : ℤ} (h : |x| < 2 ^ 127) : x.bmod (2 ^ 128) = x := by
  have := abs_lt.1 h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem signed (a b m : ℤ) (hm : a * b = 0 → m = 0) : (if ¬ (a < 0 ↔ b < 0) then -m else m) = (a * b).sign * m := by
  rcases lt_trichotomy a 0 with h | h | h <;> rcases lt_trichotomy b 0 with k | k | k <;>
    simp [h, k, Int.sign_mul, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h.not_gt, k.not_gt] <;> simp_all
/-- The shifted sum of two words. -/
theorem shifted (hi lo s : ℕ) (h1 : 1 ≤ s) (h2 : s < 128) (hlo : lo < 2 ^ 128) (c : ℕ)
    (hc : c = if 2 ^ 128 ≤ lo + 2 ^ (s - 1) then 1 else 0) :
    (lo + 2 ^ (s - 1)) % 2 ^ 128 / 2 ^ s + (hi + c) % 2 ^ s * 2 ^ (128 - s) = (hi * 2 ^ 128 + lo + 2 ^ (s - 1)) / 2 ^ s % 2 ^ 128 ∧
    (lo + 2 ^ (s - 1)) % 2 ^ 128 / 2 ^ s < 2 ^ (128 - s) := by
  have e : 2 ^ 128 = 2 ^ s * 2 ^ (128 - s) := by rw [← pow_add]; congr 1; omega
  have p : 2 ^ (s - 1) < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have ps : 0 < 2 ^ s := by positivity
  have l : (lo + 2 ^ (s - 1)) % 2 ^ 128 / 2 ^ s < 2 ^ (128 - s) := by
    rw [Nat.div_lt_iff_lt_mul ps, Nat.mul_comm, ← e]; exact Nat.mod_lt _ (by positivity)
  refine ⟨?_, l⟩
  have w : hi * 2 ^ 128 + lo + 2 ^ (s - 1) = (lo + 2 ^ (s - 1)) % 2 ^ 128 + 2 ^ s * ((hi + c) * 2 ^ (128 - s)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc, ← e]
    generalize 2 ^ (s - 1) = u at *
    split at hc <;> omega
  rw [w, Nat.add_mul_div_left _ _ ps]
  generalize (lo + 2 ^ (s - 1)) % 2 ^ 128 / 2 ^ s = z at *
  generalize hi + c = y
  conv_rhs => rw [← Nat.div_add_mod y (2 ^ s), Nat.add_mul, Nat.mul_right_comm, ← e, ← Nat.add_assoc, Nat.add_right_comm,
    Nat.add_mul_mod_self_left]
  refine (Nat.mod_eq_of_lt ?_).symm
  have : y % 2 ^ s + 1 ≤ 2 ^ s := Nat.mod_lt _ ps
  calc z + y % 2 ^ s * 2 ^ (128 - s) < (y % 2 ^ s + 1) * 2 ^ (128 - s) := by rw [Nat.add_mul]; omega
    _ ≤ 2 ^ s * 2 ^ (128 - s) := Nat.mul_le_mul_right _ this
    _ = _ := e.symm
theorem shl_mod (y s : ℕ) (h : s ≤ 128) : y * 2 ^ (128 - s) % 2 ^ 128 = y % 2 ^ s * 2 ^ (128 - s) := by
  have e : 2 ^ 128 = 2 ^ s * 2 ^ (128 - s) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right]
theorem finish (a b : ℤ) (s M : ℕ) (hs : 1 ≤ s) (P : ℕ) (hP : (P : ℤ) = |a| * |b|) (hM : M = (P + 2 ^ (s - 1)) / 2 ^ s % 2 ^ 128) :
    (if ¬ (a < 0 ↔ b < 0) then -(M : ℤ) else M).bmod (2 ^ 128) = (rounded (a * b) s).bmod (2 ^ 128) := by
  have z : a * b = 0 → (M : ℤ) = 0 := fun h => by
    have : P = 0 := by rw [← abs_mul, h] at hP; exact_mod_cast hP
    rw [hM, this, Nat.zero_add, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), Nat.zero_mod]; rfl
  have cast (k : ℕ) : (((P + 2 ^ (s - 1)) / 2 ^ s % 2 ^ k : ℕ) : ℤ) = (P + 2 ^ (s - 1)) / 2 ^ s % 2 ^ k := by push_cast; rfl
  rw [signed a b M z, rounded, abs_mul, ← hP, hM, cast]
  apply bmod_congr
  exact Int.ModEq.mul_left _ (Int.mod_modEq _ _)
theorem hi_lt {hi lo : U128} {a b : I128} {m n : U128} (hm : (m.val : ℤ) = |a.val|) (hn : (n.val : ℤ) = |b.val|)
    (h : hi.val * 2 ^ 128 + lo.val = m.val * n.val) : hi.val ≤ 2 ^ 126 := by
  have h1 := bnd a; have h2 := bnd b
  have : m.val ≤ 2 ^ 127 := by have := abs_le.2 ⟨h1.1, h1.2.le⟩; omega
  have : n.val ≤ 2 ^ 127 := by have := abs_le.2 ⟨h2.1, h2.2.le⟩; omega
  have : m.val * n.val ≤ 2 ^ 127 * 2 ^ 127 := Nat.mul_le_mul ‹_› ‹_›
  omega
end Fx

@[step] theorem times_spec (a b : I128) (h : |a.val * b.val| < 2 ^ 127) : fixed.times a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold fixed.times
  simp only [spec_ok]
  rw [core.num.I128.wrapping_mul_val_eq]
  exact bmod128 h
theorem mul_shift_any (a b : I128) (s : U32) (h1 : 64 ≤ s.val) (h2 : s.val < 128) :
    fixed.mul_shift a b s ⦃ r => r.val = (rounded (a.val * b.val) s.val).bmod (2 ^ 128) ⦄ := by
  unfold fixed.mul_shift
  step as ⟨ma, na, a1, a2⟩
  step as ⟨mb, nb, b1, b2⟩
  step as ⟨hi, lo, e⟩
  have hh := hi_lt a1 b1 e
  have hm := max128
  step as ⟨i, hi0⟩
  step as ⟨i1, hi1⟩
  have v1 : i1.val = 2 ^ (s.val - 1) := by
    rw [hi1, hi0, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]
    rw [one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have o := oadd lo i1
  simp only [lift, bind_tc_ok]
  generalize core.num.U128.overflowing_add lo i1 = p at o
  obtain ⟨lo1, carry⟩ := p
  have c := fromBool128 carry
  simp only [uncurry_apply_pair]
  have c' : (UScalar.cast_fromBool .U128 carry).val ≤ 1 := by split at c <;> omega
  step as ⟨hi2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have sh := shifted hi.val lo.val s.val (by omega) h2 (lt128 lo) (UScalar.cast_fromBool .U128 carry).val
    (by rw [c, ← v1]; exact if_congr o.2 rfl rfl)
  have v4 : i4.val = hi2.val % 2 ^ s.val * 2 ^ (128 - s.val) := by
    rw [e4, e3, Nat.shiftLeft_eq, ← shl_mod _ _ h2.le]; simp only [U128.size, U128.numBits, UScalarTy.numBits]
  have v5 : i5.val = (lo.val + 2 ^ (s.val - 1)) % 2 ^ 128 / 2 ^ s.val := by rw [e5, Nat.shiftRight_eq_div_pow, o.1, v1]
  refine spec_mono (join_spec _ _ (a2.xor b2)) fun r hr => ?_
  rw [hr]
  refine finish _ _ s.val _ (by omega) (ma.val * mb.val) (by push_cast; rw [a1, b1]) ?_
  rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (by rw [v5]; exact sh.2) v4, v5, e2, sh.1, e]
theorem mul_any (a b : I128) : fixed.mul a b ⦃ r => r.val = (rounded (a.val * b.val) 64).bmod (2 ^ 128) ⦄ := by
  unfold fixed.mul
  step as ⟨ma, na, a1, a2⟩
  step as ⟨mb, nb, b1, b2⟩
  step as ⟨hi, lo, e⟩
  have hh := hi_lt a1 b1 e
  have hm := max128
  step as ⟨i1, hi1⟩
  have v1 : i1.val = 2 ^ (64 - 1) := by rw [hi1]; simp [U128.size, U128.numBits]
  have o := oadd lo i1
  simp only [lift, bind_tc_ok]
  generalize core.num.U128.overflowing_add lo i1 = p at o
  obtain ⟨lo1, carry⟩ := p
  have c := fromBool128 carry
  simp only [uncurry_apply_pair]
  have c' : (UScalar.cast_fromBool .U128 carry).val ≤ 1 := by split at c <;> omega
  step as ⟨hi2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have sh := shifted hi.val lo.val 64 (by omega) (by omega) (lt128 lo) (UScalar.cast_fromBool .U128 carry).val
    (by rw [c, ← v1]; exact if_congr o.2 rfl rfl)
  have v4 : i4.val = hi2.val % 2 ^ 64 * 2 ^ (128 - 64) := by
    rw [e4, Nat.shiftLeft_eq, ← shl_mod _ _ (by omega)]; simp only [U128.size, U128.numBits, UScalarTy.numBits]
  have v5 : i5.val = (lo.val + 2 ^ (64 - 1)) % 2 ^ 128 / 2 ^ 64 := by rw [e5, Nat.shiftRight_eq_div_pow, o.1, v1]
  refine spec_mono (join_spec _ _ (a2.xor b2)) fun r hr => ?_
  rw [hr]
  refine finish _ _ 64 _ (by omega) (ma.val * mb.val) (by push_cast; rw [a1, b1]) ?_
  rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (by rw [v5]; exact sh.2) v4, v5, e2, sh.1, e]
@[step] theorem mul_spec' (a b : I128) (h : |rounded (a.val * b.val) 64| < 2 ^ 127) :
    fixed.mul a b ⦃ r => r.val = rounded (a.val * b.val) 64 ⦄ := spec_mono (mul_any a b) fun _ e => e.trans (bmod128 h)
@[step] theorem mul_shift_spec (a b : I128) (s : U32) (h1 : 64 ≤ s.val) (h2 : s.val < 128)
    (h : |rounded (a.val * b.val) s.val| < 2 ^ 127) : fixed.mul_shift a b s ⦃ r => r.val = rounded (a.val * b.val) s.val ⦄ :=
  spec_mono (mul_shift_any a b s h1 h2) fun _ e => e.trans (bmod128 h)

namespace Fx
abbrev Down := core.iter.adapters.rev.Rev (core.ops.range.Range I32)
abbrev down (it : Down) := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) it
/-- A loop from 127 down to 0. I k s holds when k turns are left. -/
theorem down_loop {σ β : Type} (body : Down × σ → Result (ControlFlow (Down × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (s : σ)
    (h0 : I 128 s)
    (hs : ∀ (i : I32) (k : ℕ) it it' s, i.val = k → k < 128 → down it = ok (some i, it') → I (k + 1) s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I k s' ⦄)
    (hd : ∀ it it' s, down it = ok (none, it') → I 0 s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨⟨0#i32, 128#i32⟩⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => s.1.iter.end.val.toNat)
    (fun s => s.1.iter.start.val = 0 ∧ 0 ≤ s.1.iter.end.val ∧ s.1.iter.end.val ≤ 128 ∧ I s.1.iter.end.val.toNat s.2) _ _ _ ?_
    ⟨rfl, by simp, by simp, h0⟩
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  by_cases h : a.val < b.val
  · have one : ((1#usize).val : ℤ) ≤ b.val := by simp; omega
    have e : ∃ i : I32, i.val = b.val - 1 ∧ down ⟨⟨a, b⟩⟩ = ok (some i, ⟨⟨a, i⟩⟩) := by
      simp only [down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.iter.range.IScalarStep.backward_checked, core.cmp.impls.PartialOrdI32.lt, bind_tc_ok, h, decide_true, if_true,
        dif_pos one]
      exact ⟨_, by simp, rfl⟩
    obtain ⟨i, e1, e2⟩ := e
    refine spec_mono (hs i i.val.toNat _ _ r (by omega) (by omega) e2 (by rwa [show i.val.toNat + 1 = b.val.toNat by omega])) ?_
    rintro _ ⟨s', rfl, h5⟩
    exact ⟨⟨h1, by show 0 ≤ i.val; omega, by show i.val ≤ 128; omega, h5⟩, by show i.val.toNat < b.val.toNat; omega⟩
  · have e : down ⟨⟨a, b⟩⟩ = ok (none, ⟨⟨a, b⟩⟩) := by
      simp [down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.cmp.impls.PartialOrdI32.lt, h]
    refine spec_mono (hd _ _ r e (by rwa [show b.val.toNat = 0 by omega] at h4)) ?_
    rintro _ ⟨y, rfl, h5⟩
    exact h5
end Fx

end Refine.Glaze
