import Refine.Pingo.Statement.Draws
import Refine.Pingo.Proof.Base
import Refine.Pingo.Proof.Draws.Words
/-! # Integers of 256 bits: sums, products and shifts up -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open wide Rust.Scalar Wd
open Refine.Pingo.Fd (low low_four lt64 c64 c128 bang)

/-- The signed value of four words. -/
def wv (x : Wide) : ℤ := Int.bmod (Nat.ofDigits (2 ^ 64) (nats (show Std.Array U64 4#usize from x).val) : ℕ) (2 ^ 256)
/-- The unsigned value. -/
abbrev un (x : Wide) : ℕ := low x.val 4
theorem wv_eq (x : Wide) : wv x = Int.bmod (un x) (2 ^ 256) := 
  congrArg (fun n : ℕ => Int.bmod n (2 ^ 256)) (Fd.whole_eq x)
theorem un_lt (x : Wide) : un x < 2 ^ 256 := Fd.low_lt _ 4
theorem wv_mod (x : Wide) : wv x % 2 ^ 256 = un x := by
  have := un_lt x
  rw [wv_eq, show (2 : ℤ) ^ 256 = ((2 ^ 256 : ℕ) : ℤ) by norm_num, Int.bmod_emod]; omega
theorem wv_in (x : Wide) : -2 ^ 255 ≤ wv x ∧ wv x < 2 ^ 255 := by
  have := un_lt x
  rw [wv_eq, Int.bmod_def]; split <;> omega
theorem wv_of {r : Wide} {z : ℤ} (h : (un r : ℤ) % 2 ^ 256 = z % 2 ^ 256) : wv r = Int.bmod z (2 ^ 256) := by
  rw [wv_eq, ← Int.emod_bmod, ← Int.emod_bmod (x := z)]; exact congrArg (Int.bmod · _) (by exact_mod_cast h)
theorem bmod_small {z : ℤ} (h : |z| < 2 ^ 255) : Int.bmod z (2 ^ 256) = z := bmod_of (k := 255) rfl (abs_lt.1 h).1.le (abs_lt.1 h).2
theorem un_make (a b c d : U64) (h) : un (Array.make 4#usize [a, b, c, d] h) = a.val + b.val * 2 ^ 64 + c.val * 2 ^ 128 + d.val * 2 ^ 192 := by
  rw [un, low_four]; rfl
theorem zero_wv : wv Wide.ZERO = 0 := by rw [wv_eq, un, Wide.ZERO, Fd.low_zeros]; rfl
@[step] theorem negative_spec (x : I128) : negative x ⦃ r => r.val = if x.val < 0 then 2 ^ 64 - 1 else 0 ⦄ := by
  unfold negative
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr]; exact (mask_of_sign (hi.trans (shr_sign x rfl)) .U64).val
theorem halves_join (x i : I128) (hi : i.val = x.val >>> (64 : ℕ)) (j : U128) (hj : j.val = (UScalar.cast .U128 (IScalar.hcast .U64 i)).val <<< 64 % U128.size) :
    UScalar.hcast .I128 (j ||| UScalar.cast .U128 (IScalar.hcast .U64 x)) = x := by
  have := in128 x
  refine ieq ?_
  rw [s128, join _ _ _ hj]
  refine bmod_of (k := 127) ?_ this.1 this.2
  push_cast
  rw [h64, h64, hi, shr_eq]; omega
theorem pick_spec (m : U64) (a b : I128) (c : Prop) [Decidable c] (h : m.val = if c then 2 ^ 64 - 1 else 0) :
    pick m a b ⦃ r => r = if c then a else b ⦄ := by
  have hm : Mask m c := Mask.of_val h
  have sw (x y : U64) : y ^^^ (m &&& (x ^^^ y)) = if c then x else y := by
    rw [← hm.swap_right]; exact congrArg (y ^^^ ·) (ueq (BitVec.and_comm _ _))
  unfold pick
  simp only [lift, bind_tc_ok]
  step as ⟨i5, h5⟩
  step as ⟨i7, h7⟩
  step as ⟨i9, h9⟩
  obtain rfl : i9 = i5 := ieq (h9.trans h5.symm)
  rw [sw, sw]
  step as ⟨j, hj⟩
  split_ifs at hj ⊢
  exacts [halves_join a i7 h7 j hj, halves_join b i9 h9 j hj]
@[step] theorem of_spec (x : I128) : Wide.of x ⦃ r => wv r = x.val ⦄ := by
  have := in128 x
  unfold Wide.of
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  have s := (mask_of_sign (hi.trans (shr_sign x rfl)) .U64).val
  rw [wv_of (z := x.val), bmod_small (by rw [abs_lt]; omega)]
  rw [un_make, s]; push_cast
  rw [h64, h64, hj, shr_eq]
  split_ifs <;> (try simp only [UScalarTy.numBits]) <;> omega
theorem product_math {a b A B H L h : ℤ} (a0 : -2 ^ 127 ≤ a ∧ a < 2 ^ 127) (b0 : -2 ^ 127 ≤ b ∧ b < 2 ^ 127) (hA : A = a % 2 ^ 128) (hB : B = b % 2 ^ 128)
    (e : H * 2 ^ 128 + L = A * B) (hh : h = ((H - (if a < 0 then b else 0) % 2 ^ 128) % 2 ^ 128 - (if b < 0 then a else 0) % 2 ^ 128) % 2 ^ 128) :
    (L + h * 2 ^ 128) % 2 ^ 256 = a * b % 2 ^ 256 := by
  have eA : A = a + if a < 0 then 2 ^ 128 else 0 := by split_ifs <;> omega
  have eB : B = b + if b < 0 then 2 ^ 128 else 0 := by split_ifs <;> omega
  have : A * B = a * b + 2 ^ 128 * ((if a < 0 then b else 0) + if b < 0 then a else 0) + 2 ^ 256 * (if a < 0 ∧ b < 0 then 1 else 0) := by
    rw [eA, eB]; by_cases c : a < 0 <;> by_cases d : b < 0 <;> simp only [c, d, if_true, if_false, and_self, and_true, and_false] <;> ring
  generalize a * b = p at *
  generalize (if a < 0 then b else 0) = x at *
  generalize (if b < 0 then a else 0) = y at *
  omega
@[step] theorem product_spec (a b : I128) : Wide.product a b ⦃ r => wv r = a.val * b.val ⦄ := by
  have a0 := in128 a; have b0 := in128 b
  unfold Wide.product
  simp only [lift, bind_tc_ok]
  step as ⟨hi, lo, e⟩
  step as ⟨m, hm⟩
  step with pick_spec m b 0#i128 _ hm as ⟨x, hx⟩
  step as ⟨n, hn⟩
  step with pick_spec n a 0#i128 _ hn as ⟨y, hy⟩
  step as ⟨p, hp⟩
  step as ⟨q, hq⟩
  have lt : |a.val * b.val| < 2 ^ 255 := by
    rw [abs_mul]
    calc _ ≤ (2 : ℤ) ^ 127 * 2 ^ 127 := mul_le_mul (abs_le.2 ⟨a0.1, a0.2.le⟩) (abs_le.2 ⟨b0.1, b0.2.le⟩) (abs_nonneg _) (by positivity)
      _ < _ := by norm_num
  rw [wv_of (z := a.val * b.val), bmod_small lt]
  rw [← product_math a0 b0 (h128 a) (h128 b) (H := hi.val) (L := lo.val) (by exact_mod_cast e)
    (h := (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub hi (IScalar.hcast .U128 x)) (IScalar.hcast .U128 y)).val)
    (by rw [wsub128, wsub128, h128, h128, hx, hy]; split_ifs <;> rfl), un_make, c64, c64, c64, c64, hp, hq]
  have := Glaze.Fx.lt128 lo
  have := Glaze.Fx.lt128 (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub hi (IScalar.hcast .U128 x)) (IScalar.hcast .U128 y))
  simp only [Nat.shiftRight_eq_div_pow]
  congr 1; omega
theorem plus_un (a b : Wide) : Wide.plus a b ⦃ r => un r % 2 ^ 256 = (un a + un b) % 2 ^ 256 ⦄ := by
  unfold Wide.plus Wide.plus_loop
  refine spec_bind (Pₘ := fun r : Wide => un r % 2 ^ 256 = (un a + un b) % 2 ^ 256) ?_ fun _ h => (spec_ok _).2 h
  refine index_loop _ (fun k (s : Wide × Wide × Std.Array U64 4#usize × U128) => s.1 = a ∧ s.2.1 = b ∧ s.2.2.2.val ≤ 1 ∧
    low s.2.2.1.val k + 2 ^ (64 * k) * s.2.2.2.val = low a.val k + low b.val k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a', b', o, c⟩ hi e ⟨rfl, rfl, h1, h2⟩
    have hi : i.val < 4 := by simpa using hi
    have := Fd.max128
    simp only [Wide.plus_loop.body, e, lift, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have := lt64 u; have := lt64 v
    dsimp only at h1 h2
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    step as ⟨o', ho⟩
    step as ⟨c', hc⟩
    rw [c128, c128] at hs
    rw [Nat.shiftRight_eq_div_pow] at hc
    refine ⟨_, rfl, rfl, rfl, by dsimp only; omega, ?_⟩
    rw [bang] at hu hv
    dsimp only
    rw [ho, Array.set_val_eq, Fd.low_set_succ _ _ (by simpa using hi), Fd.low_succ, Fd.low_succ, Fd.pow_next, ← hu, ← hv]
    exact Fd.carry_step (by rw [c64]; omega) h2
  · rintro it it' ⟨a', b', o, c⟩ e ⟨rfl, rfl, h1, h2⟩
    simp only [Wide.plus_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at h2
    show low _ 4 % _ = (low _ 4 + low _ 4) % _
    rw [show (4#usize).val = 4 from rfl] at h2
    omega
theorem plus_mod (a b : Wide) : Wide.plus a b ⦃ r => wv r = Int.bmod (wv a + wv b) (2 ^ 256) ⦄ :=
  spec_mono (plus_un a b) fun r h => wv_of (by have := wv_mod a; have := wv_mod b; omega)
theorem not64 (x : U64) : (~~~x).val + x.val + 1 = 2 ^ 64 := by
  have := lt64 x
  have : (~~~x).val = 2 ^ 64 - 1 - x.val := BitVec.toNat_not
  omega
theorem minus_math {r w a b n : ℕ} {x y : ℤ} (h : r % 2 ^ 256 = (w + 1) % 2 ^ 256) (hw : w % 2 ^ 256 = (a + n) % 2 ^ 256)
    (e : n + b + 1 = 2 ^ 256) (ha : x % 2 ^ 256 = a) (hb : y % 2 ^ 256 = b) : (r : ℤ) % 2 ^ 256 = (x - y) % 2 ^ 256 := by omega
theorem minus_mod (a b : Wide) : Wide.minus a b ⦃ r => wv r = Int.bmod (wv a - wv b) (2 ^ 256) ⦄ := by
  unfold Wide.minus
  simp only [lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step with plus_un as ⟨w, hw⟩
  refine spec_mono (plus_un _ _) fun r h => wv_of ?_
  have e : un b = x0.val + x1.val * 2 ^ 64 + x2.val * 2 ^ 128 + x3.val * 2 ^ 192 := by
    rw [un, low_four, h0, h1, h2, h3, bang, bang, bang, bang]
  have e1 : un (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) = 1 := by rw [un_make]; rfl
  have e2 : un (Array.make 4#usize [~~~x0, ~~~x1, ~~~x2, ~~~x3]) + un b + 1 = 2 ^ 256 := by
    have := not64 x0; have := not64 x1; have := not64 x2; have := not64 x3
    rw [un_make, e]; omega
  rw [e1] at h
  exact minus_math h hw e2 (wv_mod a) (wv_mod b)
@[step] theorem plus_spec (a b : Wide) (h : |wv a + wv b| < 2 ^ 255) : Wide.plus a b ⦃ r => wv r = wv a + wv b ⦄ :=
  spec_mono (plus_mod a b) fun _ e => e.trans (bmod_small h)
@[step] theorem minus_spec (a b : Wide) (h : |wv a - wv b| < 2 ^ 255) : Wide.minus a b ⦃ r => wv r = wv a - wv b ⦄ :=
  spec_mono (minus_mod a b) fun _ e => e.trans (bmod_small h)
@[step] theorem halves_spec (a : Wide) : Wide.halves a ⦃ hi lo => (hi.val * 2 ^ 128 + lo.val : ℤ) = wv a % 2 ^ 256 ⦄ := by
  unfold Wide.halves
  simp only [lift, bind_tc_ok]
  step as ⟨x3, h3⟩
  step as ⟨i, hi⟩
  step as ⟨x2, h2⟩
  step as ⟨x1, h1⟩
  step as ⟨j, hj⟩
  step as ⟨x0, h0⟩
  rw [join _ _ _ hi, join _ _ _ hj, wv_mod, un, low_four, h0, h1, h2, h3, bang, bang, bang, bang]
  push_cast; ring_nf
@[step] theorem root_spec (a : Wide) (h0 : 0 ≤ wv a) (h : wv a < 2 ^ 254) : Wide.root a ⦃ r => r.val = Squares.isqrt (wv a) ⦄ := by
  unfold Wide.root
  step as ⟨hi, lo, e⟩
  step as ⟨r, hr⟩
  have e' : hi.val * 2 ^ 128 + lo.val = (wv a).toNat := by omega
  have lt : r.val < 2 ^ 127 := by rw [hr, Nat.sqrt_lt']; omega
  rw [s128, bmod_of (k := 127) rfl (by omega) (by omega), hr, e', Squares.isqrt, Int.sqrt]
theorem up_math {a0 a1 a2 a3 P Q w : ℕ} (o : ℕ → ℕ) (a : ℕ → ℕ) (hw : w < 4) (e : P * Q = 2 ^ 64)
    (h0 : a 0 = a0) (h1 : a 1 = a1) (h2 : a 2 = a2) (h3 : a 3 = a3)
    (ho : ∀ i < 4, o i = if w ≤ i then a (i - w) % Q * P + (if w < i then a (i - w - 1) / Q else 0) else 0) :
    (o 0 + o 1 * 2 ^ 64 + o 2 * 2 ^ 128 + o 3 * 2 ^ 192) % 2 ^ 256 =
      (a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192) * (P * 2 ^ (64 * w)) % 2 ^ 256 := by
  have s (x : ℕ) : x * P = x / Q * 2 ^ 64 + x % Q * P := by
    conv_lhs => rw [← Nat.div_add_mod x Q]
    rw [← e]; ring
  have f : (a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192) * (P * 2 ^ (64 * w)) =
      (a0 * P + a1 * P * 2 ^ 64 + a2 * P * 2 ^ 128 + a3 * P * 2 ^ 192) * 2 ^ (64 * w) := by ring
  rw [f, s a0, s a1, s a2, s a3, ho 0 (by omega), ho 1 (by omega), ho 2 (by omega), ho 3 (by omega)]
  interval_cases w <;> simp only [Nat.reduceLeDiff, Nat.reduceLT, Nat.lt_irrefl, Nat.le_refl, if_true, if_false, Nat.reduceSub, h0, h1, h2, h3,
    Nat.reduceMul, Nat.zero_le, Nat.ofNat_pos, Nat.lt_one_iff, Nat.sub_zero, Nat.sub_self] <;> omega
theorem up_mod (a : Wide) (n : U32) (h : n.val < 256) : Wide.up a n ⦃ r => wv r = Int.bmod (wv a * 2 ^ n.val) (2 ^ 256) ⦄ := by
  unfold Wide.up Wide.up_loop
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  generalize hw : UScalar.cast .Usize i = w
  have vw : w.val = n.val / 64 := by rw [← hw, ← hi]; simp
  let A (j : ℕ) := (a.val[j]!).val
  let W (j : ℕ) := A (j - w.val) % 2 ^ (64 - b.val) * 2 ^ b.val + if w.val < j then A (j - w.val - 1) / 2 ^ (64 - b.val) else 0
  refine spec_bind (Pₘ := fun r : Std.Array U64 4#usize => ∀ j < 4, (r.val[j]!).val = if w.val ≤ j then W j else 0) ?_ fun r hr => (spec_ok _).2 (wv_of ?_)
  · refine span_loop stepsSize _ (fun k (s : Wide × Std.Array U64 4#usize) => s.1 = a ∧
      ∀ j < 4, (s.2.val[j]!).val = if w.val ≤ j ∧ j < k then W j else 0) _ _ _ _
      ⟨rfl, fun j hj => by rw [if_neg (by omega)]; interval_cases j <;> rfl⟩ ?_ ?_
    · rintro k it it' ⟨a', o⟩ h1 h2 e ⟨rfl, h3⟩
      have h2 : k.val < 4 := by simpa using h2
      have fin (v : U64) (hv : v.val = W k.val) : ∀ j < 4, ((o.val.set k.val v)[j]!).val = if w.val ≤ j ∧ j < k.val + 1 then W j else 0 := fun j hj => by
        by_cases c : j = k.val
        · rw [c, Fd.set_eq _ _ (by simpa using h2), hv, if_pos (by omega)]
        · rw [Fd.set_ne _ _ c, h3 j hj]; exact if_congr (by omega) rfl rfl
      simp only [Wide.up_loop.body, e, lift, bind_tc_ok]
      step as ⟨d, hd⟩
      step as ⟨x, hx⟩
      step as ⟨_, back, _, hk⟩
      step as ⟨y, hy⟩
      rw [bang] at hx
      rw [Nat.shiftLeft_eq, size64, split (by omega), hx, hd] at hy
      split
      · split
        · step as ⟨d1, hd1⟩
          step as ⟨d2, hd2⟩
          step as ⟨z, hz⟩
          step as ⟨c, hc⟩
          step as ⟨u, hu⟩
          step as ⟨y', hy'⟩
          step as ⟨o', ho⟩
          refine .inl ⟨_, rfl, rfl, ?_⟩
          rw [bang] at hz hy'
          rw [hk, Array.set_val_eq, Fd.set_eq _ _ (by simpa using h2)] at hy'
          dsimp only
          rw [ho, hk, Array.set_val_eq, Array.set_val_eq, List.set_set]
          refine fin _ ?_
          rw [Nat.shiftRight_eq_div_pow, hc, hz, hd2, hd1] at hu
          rw [hy', UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := b.val) (by rw [hu]; exact high_lt (by omega) (lt64 _)) hy, hu]
          simp only [W, A, if_pos (show w.val < k.val by scalar_tac), Nat.add_comm]
        · refine (spec_ok _).2 (.inl ⟨_, rfl, rfl, ?_⟩)
          dsimp only
          rw [hk, Array.set_val_eq]
          refine fin _ ?_
          have : b.val = 0 := by scalar_tac
          simp only [W, A, hy, this, Nat.sub_zero, Nat.div_eq_of_lt (lt64 _), ite_self, Nat.add_zero]
      · refine (spec_ok _).2 (.inl ⟨_, rfl, rfl, ?_⟩)
        dsimp only
        rw [hk, Array.set_val_eq]
        refine fin _ ?_
        simp only [W, A, hy, if_neg (show ¬ w.val < k.val by scalar_tac), Nat.add_zero]
    · rintro it it' ⟨a', o⟩ e ⟨rfl, h3⟩
      simp only [Wide.up_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun j hj => (h3 j hj).trans (if_congr ?_ rfl rfl)⟩
      simp only [show (4#usize).val = 4 from rfl]; omega
  · have e := up_math (P := 2 ^ b.val) (Q := 2 ^ (64 - b.val)) (w := w.val) (fun j => (r.val[j]!).val) A (by omega)
      (by rw [← pow_add]; congr 1; omega) rfl rfl rfl rfl hr
    rw [← pow_add, show b.val + 64 * w.val = n.val by omega, ← low_four, ← low_four] at e
    have e2 : wv a * 2 ^ n.val % 2 ^ 256 = (un a : ℤ) * 2 ^ n.val % 2 ^ 256 :=
      Int.ModEq.mul_right _ (show wv a % _ = _ by rw [← wv_mod a, Int.emod_emod])
    rw [e2]
    exact_mod_cast e
@[step] theorem up_spec (a : Wide) (n : U32) (hn : n.val < 256) (h : |wv a * 2 ^ n.val| < 2 ^ 255) :
    Wide.up a n ⦃ r => wv r = wv a * 2 ^ n.val ⦄ := spec_mono (up_mod a n hn) fun _ e => e.trans (bmod_small h)
end Dr

end Refine.Pingo
