import Refine.Rime87.Abs.Poly
import Rust.Rime.Funs
import Rust.Std.Spec
/-! # arith.rs: the steps on single words

The masks of positive, below, pick, magnitude, clamp and least, the integer square root, and the inner products of
polynomials. -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime

namespace Arith
theorem ieq {x y : I64} (h : x.bv = y.bv) : x = y := by cases x; cases y; cases h; rfl
/-- The shift by 63 spreads the sign. -/
theorem sign_spec (x : I64) : (x >>> 63#i32 : Result I64) ⦃ s => s.val = if x.val < 0 then -1 else 0 ⦄ := by
  step as ⟨s, e, _⟩
  rw [e]; exact Scalar.shr_sign x (k := 63) rfl
theorem neg_iff (x : I64) : x.val < 0 ↔ x.bv.msb = true := by
  rw [BitVec.msb_eq_toInt, decide_eq_true_eq]; rfl
theorem below_spec (x y : I64) : arith.below x y ⦃ r => r.val = if x.val < y.val then -1 else 0 ⦄ := by
  unfold arith.below
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (sign_spec _) fun r hr => hr.trans (if_congr ?_ rfl rfl)
  have hd : (core.num.I64.wrapping_sub x y).val = Int.bmod (x.val - y.val) (2 ^ 64) := core.num.I64.wrapping_sub_val_eq x y
  generalize core.num.I64.wrapping_sub x y = d at hd
  have e : ((x &&& ~~~y) ||| (~~~(x ^^^ y) &&& d)).val < 0 ↔
      (x.val < 0 ∧ ¬ y.val < 0) ∨ ((x.val < 0 ↔ y.val < 0) ∧ d.val < 0) := by
    simp only [neg_iff]
    show ((x.bv &&& ~~~y.bv) ||| (~~~(x.bv ^^^ y.bv) &&& d.bv)).msb = true ↔ _
    simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
    cases x.bv.msb <;> cases y.bv.msb <;> cases d.bv.msb <;> decide
  have hx : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by scalar_tac
  have hy : -2 ^ 63 ≤ y.val ∧ y.val < 2 ^ 63 := by scalar_tac
  rw [e, hd, Int.bmod_def]
  split_ifs <;> omega
theorem pick_spec {c : Prop} [Decidable c] (m a b : I64) (h : m.val = if c then -1 else 0) :
    arith.pick m a b ⦃ r => r.val = if c then a.val else b.val ⦄ := by
  unfold arith.pick core.hint.black_box
  simp only [Std.lift, bind_tc_ok, spec_ok]
  have hm : I64.bv m = if c then BitVec.allOnes 64 else 0 := Scalar.bv_of_sign h
  show (b.bv ^^^ (m.bv &&& (a.bv ^^^ b.bv))).toInt = _
  rw [hm]
  by_cases hc : c
  · simp only [hc, if_true]
    rw [BitVec.allOnes_and, BitVec.xor_comm a.bv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]; rfl
  · simp [hc]
/-- The trial value of a step of isqrt lies below 2^63. -/
theorem trial_lt {y p : ℕ} (hy : y * y < 2 ^ 63) (hp : p ≤ 2 ^ 31) (h : y = 0 ∨ p ≤ 2 ^ 30) : y * (2 * p) + p * p < 2 ^ 63 := by
  rcases h with rfl | h
  · nlinarith
  · have : y ≤ 3037000500 := by nlinarith
    nlinarith
theorem take_sum {y p x z z' : ℕ} (h : z + y * y = x) (e : z' + (y * (2 * p) + p * p) = z) : z' + (y + p) * (y + p) = x := by
  rw [← h, ← e]; ring
theorem skip_lt {y p x z : ℕ} (h : z + y * y = x) (e : z < y * (2 * p) + p * p) : x < (y + p) ^ 2 :=
  h ▸ (Nat.add_lt_add_right e _).trans_eq (by ring)
end Arith
open Arith

@[step] theorem positive_spec (x : I64) : arith.positive x ⦃ r => r.val = max x.val 0 ⦄ := by
  unfold arith.positive core.hint.black_box
  refine spec_bind (sign_spec x) fun s hs => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  have hm : I64.bv s = if x.val < 0 then BitVec.allOnes 64 else 0 := Scalar.bv_of_sign hs
  show (x.bv &&& ~~~(I64.bv s)).toInt = _
  rw [hm]
  split_ifs with c
  · simp [max_eq_right c.le]
  · rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.not_zero, BitVec.and_allOnes, max_eq_left (not_lt.1 c)]; rfl
@[step] theorem magnitude_spec (x : I64) (h : x.val.natAbs < 2 ^ 63) : arith.magnitude x ⦃ r => r.val = |x.val| ⦄ := by
  unfold arith.magnitude core.hint.black_box
  refine spec_bind (sign_spec x) fun s hs => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  rw [core.num.I64.wrapping_sub_val_eq, Scalar.sign_xor hs, hs]
  refine (Int.bmod_eq_of_le ?_ ?_).trans ?_ <;> split_ifs with c <;> first | omega | skip
  · rw [abs_of_neg c]; omega
  · rw [abs_of_nonneg (not_lt.1 c)]; omega
@[step] theorem clamp_spec (x lo hi : I64) (h : lo.val ≤ hi.val) : arith.clamp x lo hi ⦃ r => r.val = max lo.val (min x.val hi.val) ⦄ := by
  unfold arith.clamp
  refine spec_bind (below_spec _ _) fun _ h1 => spec_bind (pick_spec _ _ _ h1) fun y hy =>
    spec_bind (below_spec _ _) fun _ h2 => spec_mono (pick_spec _ _ _ h2) fun r hr => ?_
  split_ifs at hy hr <;> omega
@[step] theorem least_spec (x y : I64) : arith.least x y ⦃ r => r.val = min x.val y.val ⦄ := by
  unfold arith.least
  refine spec_bind (below_spec _ _) fun _ h1 => spec_mono (pick_spec _ _ _ h1) fun r hr => ?_
  split_ifs at hr <;> omega
@[step] theorem isqrt_spec (x : U64) (h : x.val < 2 ^ 63) : arith.isqrt x ⦃ r => r.val = x.val.sqrt ⦄ := by
  unfold arith.isqrt arith.isqrt_loop
  refine loop.spec_decr_nat (fun s => 32 - s.1.start.val) (fun s => s.1.end.val = 32 ∧ s.1.start.val ≤ 32 ∧ ∃ y, (s.1.start.val = 0 → y = 0) ∧
    s.2.1.val = y * 2 ^ (32 - s.1.start.val) ∧ s.2.2.val + y * y = x.val ∧ x.val < (y + 2 ^ (32 - s.1.start.val)) ^ 2) _ _ _ ?_
    ⟨rfl, by simp, 0, fun _ => rfl, by simp, by simp, by simp; omega⟩
  rintro ⟨it, r, z⟩ ⟨h1, h2, y, h0, hr, hz, hx⟩
  dsimp only at h1 h2 h0 hr hz hx ⊢
  unfold arith.isqrt_loop.body core.hint.black_box
  by_cases hi : it.start.val < 32
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U32_some_spec it (by omega))
    rw [e]; simp only [bind_tc_ok, Std.lift]
    have hk : 32 - it'.start.val = 31 - it.start.val := by omega
    have hp : 2 ^ (31 - it.start.val) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp' : y = 0 ∨ 2 ^ (31 - it.start.val) ≤ 2 ^ 30 := by
      by_cases c : it.start.val = 0
      · exact .inl (h0 c)
      · exact .inr (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 32 - it.start.val = 31 - it.start.val + 1 by omega, pow_succ' 2] at hr hx
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨bit, hbit, _⟩
    have hbit : bit.val = 2 ^ (31 - it.start.val) * 2 ^ (31 - it.start.val) := by
      have e : b.val = 31 - it.start.val + (31 - it.start.val) := by omega
      rw [hbit, e, Nat.shiftLeft_eq, one_mul, pow_add]
      refine Nat.mod_eq_of_lt ?_
      have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      exact this ▸ (Nat.mul_le_mul hp hp).trans_lt (by norm_num)
    replace hk := congrArg (2 ^ ·) hk
    generalize 2 ^ (31 - it.start.val) = p at *
    have ht := trial_lt (y := y) (by omega) hp hp'
    step as ⟨t, et⟩
    have top := Scalar.top_of_sub (x := z) (y := t) (k := 63) rfl (by omega) (by omega)
    step as ⟨u, eu, _⟩
    have hm : Scalar.Mask (core.num.U64.wrapping_sub 0#u64 (u ^^^ 1#u64)) (t.val ≤ z.val) := by
      refine Scalar.mask_of_neg rfl ?_
      have eu : u.val = if z.val < t.val then 1 else 0 := eu.trans top
      rw [UScalar.val_xor, eu]
      split_ifs <;> first | rfl | omega
    generalize core.num.U64.wrapping_sub 0#u64 (u ^^^ 1#u64) = m at hm
    have m1 := hm.and_right t
    have m2 := hm.and_right bit
    generalize t &&& m = t' at m1
    generalize bit &&& m = bit' at m2
    have b1 : t'.val ≤ z.val := by split_ifs at m1 <;> omega
    have b2 : bit'.val ≤ p * p := by split_ifs at m2 <;> omega
    step as ⟨z', ez⟩
    step as ⟨v, ev, _⟩
    have ev : v.val = y * p := by rw [ev, hr, Nat.shiftRight_eq_div_pow, mul_left_comm]; omega
    have : y * p ≤ y * (2 * p) := Nat.mul_le_mul_left _ (by omega)
    refine spec_bind (U64.add_spec (by scalar_tac)) fun r' er => (spec_ok _).2 
      ⟨by rw [← h1, ← e2], by dsimp only; omega, ?_, by dsimp only; omega⟩
    dsimp only at hk ⊢
    rw [hk]
    rw [hr, hbit] at et
    split_ifs at m1 m2 with c
    · exact ⟨y + p, fun c => absurd (e1 ▸ c) (Nat.succ_ne_zero _), by rw [er, ev, m2, hbit, add_mul],
        take_sum hz (by rw [ez, m1, ← et]; exact Nat.sub_add_cancel c), hx.trans_eq (by ring)⟩
    · exact ⟨y, fun c => absurd (e1 ▸ c) (Nat.succ_ne_zero _), by rw [er, ev, m2]; rfl, by rw [ez, m1]; exact hz,
        skip_lt hz (et ▸ not_le.1 c)⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
    rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 (?_ : r.val = _)
    rw [show 32 - it'.start.val = 0 by omega, pow_zero] at hr hx
    rw [hr, mul_one]
    exact Nat.eq_sqrt'.2 ⟨by nlinarith, hx⟩
end Rime.Mldsa87.MaskedForm.Tie
