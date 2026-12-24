import Refine.MoulinUnaided.Proof.Engine.Decode
/-! # src/engine/multiply.rs: the terms of one product, modulo one prime -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.multiply
open ring.evals
/-- The centred residues modulo prime number g. -/
def centredAt (g : ℕ) (x : O) (i : ℕ) : ℤ := Int.bmod (co x i) (prime g)
abbrev times (x y : ℕ → ℤ) : ℕ → ℤ := nega (2 ^ 14) x y
/-- a a' w - t y' - t' y, plus t t' if least holds. -/
def pairSum (least : Prop) (a t y a' t' y' w : ℕ → ℤ) : ℕ → ℤ :=
  times (times a a') w - times t y' - times t' y + if least then times t t' else 0
theorem tr_times {c j : ℕ} (hj : j < 16384) (x y : ℕ → ℤ) :
    transform c 14 1 (times x y) j = transform c 14 1 x j * transform c 14 1 y j := by
  have := fun z => transform_one (c := c) (e := 14) (r := 0) hj z
  simp only [Nat.mul_zero, Nat.zero_add] at this
  rw [this, this, this, at'_mul (by norm_num)]
theorem tr_pair {c j : ℕ} (hj : j < 16384) (least a t y a' t' y' w) : transform c 14 1 (pairSum least a t y a' t' y' w) j =
    transform c 14 1 a j * transform c 14 1 a' j * transform c 14 1 w j - transform c 14 1 t j * transform c 14 1 y' j -
      transform c 14 1 t' j * transform c 14 1 y j + if least then transform c 14 1 t j * transform c 14 1 t' j else 0 := by
  simp only [← tr_times hj]
  unfold pairSum
  split <;> simp only [transform, at', Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
    sum_add_distrib, sum_sub_distrib, add_zero]
theorem centredAt_le (g x i) : |centredAt g x i| ≤ 2 ^ 49 := by
  have := @prime_range g
  have h1 := Int.le_bmod (x := co x i) (m := prime g) (by omega)
  have h2 := Int.bmod_lt (x := co x i) (m := prime g) (by omega)
  unfold centredAt; rw [abs_le]; omega
theorem co_times (x y : O) {k : ℕ} (hk : k < 2 ^ 14) : co (x * y) k = times (co x) (co y) k := by
  have one := In_one_all
  have := co_mul (d := 1) (.inl rfl) (one x) (one y) (k := k) hk
  simp only [Nat.div_one, one_mul] at this
  exact this
theorem abs_co {x : O} {b : ℕ} (h : size x ≤ b) (i : ℕ) : |co x i| ≤ b := by
  have := Moulin.Engine.size_le_iff.1 h i; rw [abs_le]; omega
theorem pair_fits {least g} {a t a' t' w sk : O} (hs : size sk ≤ 48) {i : ℕ} (hi : i < 2 ^ 14) :
    let c := centredAt g
    let z := pairSum least (c a) (c t) (times (c a) (co sk)) (c a') (c t') (times (c a') (co sk)) (c w) i
    |z| ≤ cap 3 ∧ z ≡ co (a * a' * w - t * (a' * sk) - t' * (a * sk) + if least then t * t' else 0) i [ZMOD prime g] := by
  intro c z
  have m (x : O) : ∀ j < 2 ^ 14, c x j ≡ co x j [ZMOD prime g] := fun _ _ => Int.bmod_emod
  have l (x : O) : ∀ j < 2 ^ 14, |c x j| ≤ 2 ^ 49 := fun _ _ => centredAt_le ..
  have k : ∀ j < 2 ^ 14, |co sk j| ≤ 48 := fun j _ => abs_co hs j
  have mm {x y x' y'} (hx : ∀ j < 2 ^ 14, x j ≡ co x' j [ZMOD prime g]) (hy : ∀ j < 2 ^ 14, y j ≡ co y' j [ZMOD prime g]) :
      ∀ j < 2 ^ 14, times x y j ≡ co (x' * y') j [ZMOD prime g] := fun j hj => by
    rw [co_times x' y' hj]; exact nega_modEq hx hy hj
  have r : ∀ j < 2 ^ 14, co sk j ≡ co sk j [ZMOD prime g] := fun _ _ => rfl
  have b1 : |times (times (c a) (c a')) (c w) i| ≤ 2 ^ 175 := (nega_abs_le (fun _ h => nega_abs_le (l a) (l a') h) (l w) hi).trans (by norm_num)
  have b2 : |times (c t) (times (c a') (co sk)) i| ≤ 2 ^ 175 := (nega_abs_le (l t) (fun _ h => nega_abs_le (l a') k h) hi).trans (by norm_num)
  have b3 : |times (c t') (times (c a) (co sk)) i| ≤ 2 ^ 175 := (nega_abs_le (l t') (fun _ h => nega_abs_le (l a) k h) hi).trans (by norm_num)
  have b4 : |times (c t) (c t') i| ≤ 2 ^ 175 := (nega_abs_le (l t) (l t') hi).trans (by norm_num)
  have cp : 2 ^ 181 ≤ cap 3 := by simp [cap, aux, prod_range_succ]
  have base := ((mm (mm (m a) (m a')) (m w) i hi).sub (mm (m t) (mm (m a') r) i hi)).sub (mm (m t') (mm (m a) r) i hi)
  have last := mm (m t) (m t') i hi
  rw [abs_le] at b1 b2 b3 b4
  by_cases e : least
  · simp only [z, pairSum, if_pos e, co_add, co_sub, Pi.add_apply, Pi.sub_apply]
    exact ⟨abs_le.2 ⟨by linarith only [b1.1, b2.2, b3.2, b4.1, cp], by linarith only [b1.2, b2.1, b3.1, b4.2, cp]⟩, base.add last⟩
  · simp only [z, pairSum, if_neg e, co_sub, Pi.sub_apply, add_zero]
    exact ⟨abs_le.2 ⟨by linarith only [b1.1, b2.2, b3.2, cp], by linarith only [b1.2, b2.1, b3.1, cp]⟩, base⟩
theorem terms_row {t p psi} (T : NttIs t p psi) (unit : IsUnit ((2 : ZMod p) ^ 64)) {f : U64} {least : Prop} (hf : Mask f least)
    {a ct ky a' ct' ky' w out : Slice U64} {xa xt xy xa' xt' xy' xw : ℕ → ZMod p} (ha : Loose p p a.val 16384 xa)
    (ht : Loose p p ct.val 16384 xt) (hy : Loose p p ky.val 16384 xy) (ha' : Loose p p a'.val 16384 xa')
    (ht' : Loose p p ct'.val 16384 xt') (hy' : Loose p p ky'.val 16384 xy') (hw : Loose p p w.val 16384 fun i => 2 ^ 64 * xw i)
    (ho : out.val.length = 16384) :
    Pairs.terms_loop0_loop0 ⟨0#usize, ring.N⟩ f a ct ky a' ct' ky' t w out ⦃ r => r.val.length = 16384 ∧ ∀ i < 16384,
      (r.val[i]!).val < p ∧ ((r.val[i]!).val : ZMod p) * 2 ^ 64 =
        xa i * xa' i * xw i - xt i * xy' i - xt' i * xy i + if least then xt i * xt' i else 0 ⦄ := by
  have n := n_val; have pr := T.prime; have hp := T.range.2.1
  have := ha.1; have := ht.1; have := hy.1; have := ha'.1; have := ht'.1; have := hy'.1; have := hw.1
  unfold Pairs.terms_loop0_loop0
  refine cells (·.val) (fun _ => True) (fun i v => v.val < p ∧ (v.val : ZMod p) * 2 ^ 64 =
      xa i * xa' i * xw i - xt i * xy' i - xt' i * xy i + if least then xt i * xt' i else 0) _ _ _ out trivial
    (fun e it it' s he hn _ hl _ => ?_) (by omega) fun it it' s hn _ h => ?_
  · unfold Pairs.terms_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    have add (x y : U128) (h : x.val + y.val < 2 ^ 128) : (core.num.U128.wrapping_add x y).val = x.val + y.val := by
      rw [core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; exact h)
    have neg (x : U64) (h : x.val < p) : (core.num.U64.wrapping_sub t.prime x).val = p - x.val := by
      rw [core.num.U64.wrapping_sub_val_eq, pr]; simp only [UScalar.size, UScalarTy.numBits]; omega
    have le {x y : ℕ} (hx : x ≤ p) (hy : y < p) : x * y ≤ 2 ^ 61 * p := (Nat.mul_le_mul (hx.trans hp.le) hy.le)
    step as ⟨u1, h1⟩
    step as ⟨u2, h2⟩
    have v1 := get_of h1 ▸ ha.2 e (by omega); have v2 := get_of h2 ▸ ha'.2 e (by omega)
    have := le v1.1.le v2.1
    refine spec_bind (wide_spec _ _) fun z hz => spec_bind (reduce_spec T z (by omega)) fun r hr => ?_
    step as ⟨u3, h3⟩
    have v3 := get_of h3 ▸ hw.2 e (by omega)
    refine spec_bind (wide_spec _ _) fun o0 g0 => ?_
    step as ⟨u4, h4⟩
    have v4 := get_of h4 ▸ ht.2 e (by omega)
    step as ⟨m4, k4⟩
    step as ⟨u5, h5⟩
    have v5 := get_of h5 ▸ hy'.2 e (by omega)
    refine spec_bind (wide_spec _ _) fun z1 g1 => ?_
    step as ⟨o1, k1⟩
    step as ⟨u6, h6⟩
    have v6 := get_of h6 ▸ ht'.2 e (by omega)
    step as ⟨m6, k6⟩
    step as ⟨u7, h7⟩
    have v7 := get_of h7 ▸ hy.2 e (by omega)
    refine spec_bind (wide_spec _ _) fun z2 g2 => ?_
    step as ⟨o2, k2⟩
    step as ⟨u8, h8⟩
    obtain rfl : u8 = u4 := h8.trans h4.symm
    step as ⟨m8, k8, _⟩
    step as ⟨u9, h9⟩
    obtain rfl : u9 = u6 := h9.trans h6.symm
    refine spec_bind (wide_spec _ _) fun z3 g3 => ?_
    step as ⟨o3, k3⟩
    have e8 : m8.val = if least then u8.val else 0 := by
      rw [k8]; split
      · exact ones_and (hf.1 ‹_›) _
      · exact zero_and (hf.2 ‹_›) _
    rw [k4, neg _ v4.1] at g1; rw [k6, neg _ v6.1] at g2
    have b0 := g0 ▸ le hr.1.le v3.1
    have b1 := g1 ▸ le (Nat.sub_le p u8.val) v5.1
    have b2 := g2 ▸ le (Nat.sub_le p u9.val) v7.1
    have b3 := g3 ▸ le (show m8.val ≤ p by rw [e8]; split <;> omega) v6.1
    have e1 := k1 ▸ add o0 z1 (by omega)
    have e2 := k2 ▸ add o1 z2 (by omega)
    have e3 := k3 ▸ add o2 z3 (by omega)
    refine spec_bind (reduce_spec T o3 (by omega)) fun q hq => ?_
    step as ⟨s', hs'⟩
    refine ⟨s', q, rfl, by simp [hs'], hq.1, ?_⟩
    have a0 := hr.2
    rw [hz, Nat.cast_mul, v1.2, v2.2] at a0
    rw [hq.2, e3, e2, e1, g0, g1, g2, g3, e8]
    push_cast [Nat.cast_sub v4.1.le, Nat.cast_sub v6.1.le]
    rw [v3.2, v4.2, v5.2, v6.2, v7.2, ZMod.natCast_self]
    split <;> linear_combination xw e * a0
  · unfold Pairs.terms_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans ho, fun i hi => h.2.1 i (by omega) (by omega)⟩
end Refine.MoulinUnaided.Engine
