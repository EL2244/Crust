import Refine.Glaze.Proof.Fixed
import Refine.Glaze.Statement.Parts.Normal
/-! # Masks, wide products and Chebyshev series -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx
namespace Nm
theorem lt64 (x : U64) : x.val < 2 ^ 64 := x.hBounds
@[step] theorem negative_mask (x : U64) : normal.negative x ⦃ m => Mask m (2 ^ 63 ≤ x.val) ⦄ := by
  unfold normal.negative
  simp only [lift, bind_tc_ok, core.hint.black_box]
  step as ⟨i, e⟩
  refine mask_of_sign ?_ _
  have h := lt64 x
  have v : (UScalar.hcast .I64 x).val = (x.val : ℤ).bmod (2 ^ 64) := by rw [UScalar.hcast_val_eq]; rfl
  rw [e, shr_sign _ (k := 63) rfl, v]
  refine if_congr ?_ rfl rfl
  simp only [Int.bmod]; push_cast; split <;> omega
theorem zero_mask (x : U64) : normal.zero x ⦃ m => Mask m (x.val = 0) ⦄ := by
  unfold normal.zero
  simp only [lift, bind_tc_ok]
  refine spec_mono (negative_mask _) fun m hm => hm.congr ?_
  have h := lt64 x
  have top : ∀ y : ℕ, y < 2 ^ 64 → (2 ^ 63 ≤ y ↔ y.testBit 63) := fun y hy => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]; omega
  have n : (~~~x).val = 2 ^ 64 - 1 - x.val := by
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  have w : (core.num.U64.wrapping_sub x 1#u64).val = (x.val + (2 ^ 64 - 1)) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
  rw [top _ (lt64 _), UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, ← top _ (lt64 _), ← top _ (lt64 _), n, w]
  omega
theorem pick_spec (m a b : U64) {c : Prop} [Decidable c] (h : Mask m c) : normal.pick m a b ⦃ r => r = if c then a else b ⦄ := by
  unfold normal.pick
  simp only [lift, bind_tc_ok, spec_ok]
  rw [← h.swap_right a b]
  refine ueq ?_
  show b.bv ^^^ (m.bv &&& (a.bv ^^^ b.bv)) = b.bv ^^^ ((a.bv ^^^ b.bv) &&& m.bv)
  rw [BitVec.and_comm]
theorem widen_spec (m : U64) {c : Prop} [Decidable c] (h : Mask m c) : normal.widen m ⦃ r => r.val = if c then -1 else 0 ⦄ := by
  unfold normal.widen
  simp only [lift, bind_tc_ok, spec_ok]
  rw [IScalar.cast_val_eq, UScalar.hcast_val_eq, h.val]
  split <;> decide
theorem WIDE_val : normal.WIDE.val = 112 := by simp [normal.WIDE]
theorem FRAC_val : fixed.FRAC.val = 64 := by simp [fixed.FRAC]
theorem sign_word (a i : I128) (e : i.val = a.val >>> (64 : ℕ)) : 2 ^ 63 ≤ (IScalar.hcast .U64 i).val ↔ a.val < 0 := by
  have := bnd a
  rw [IScalar.hcast_val_eq, e, shr_eq]
  simp only [UScalarTy.numBits]; omega
theorem high_word (a b : ℤ) (ha : -2 ^ 127 ≤ a ∧ a < 2 ^ 127) (hb : -2 ^ 127 ≤ b ∧ b < 2 ^ 127) :
    ∃ j, a % 2 ^ 128 * (b % 2 ^ 128) =
      a * b + 2 ^ 128 * ((if a < 0 then b else 0) + if b < 0 then a else 0) + 2 ^ 256 * j := by
  have e : ∀ x : ℤ, -2 ^ 127 ≤ x ∧ x < 2 ^ 127 → x % 2 ^ 128 = if x < 0 then x + 2 ^ 128 else x := fun x hx => by
    split <;> omega
  rw [e a ha, e b hb]
  split <;> split
  · exact ⟨1, by ring⟩
  all_goals exact ⟨0, by ring⟩
theorem mul_wide_spec (a b : I128) (h : |a.val * b.val / 2 ^ 112| < 2 ^ 127) :
    normal.mul_wide a b ⦃ r => r.val = a.val * b.val / 2 ^ 112 ⦄ := by
  unfold normal.mul_wide
  have hW := WIDE_val
  simp only [lift, bind_tc_ok]
  step as ⟨hi, lo, e⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, m4⟩
  step with widen_spec i4 (m4.congr (sign_word a i2 e2)) as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i8, m8⟩
  step with widen_spec i8 (m8.congr (sign_word b i6 e6)) as ⟨i9, e9⟩
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  have oa := hcastU (i5 &&& b)
  have ob := hcastU (i9 &&& a)
  rw [(sign_and e5 b).1] at oa
  rw [(sign_and e9 a).1] at ob
  have l := lt128 lo
  have v15 : i15.val = lo.val / 2 ^ 112 := by rw [e15, hW, Nat.shiftRight_eq_div_pow]
  generalize hH : core.num.U128.wrapping_sub (core.num.U128.wrapping_sub hi _) _ = H at e14
  have v14 : i14.val = H.val % 2 ^ 112 * 2 ^ 16 := by
    rw [e14, e13, hW, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  obtain ⟨j, ej⟩ := high_word a.val b.val (bnd a) (bnd b)
  have e' : ((hi.val * 2 ^ 128 + lo.val : ℕ) : ℤ) = a.val % 2 ^ 128 * (b.val % 2 ^ 128) := by
    rw [e, Nat.cast_mul, hcastU, hcastU]
  rw [hcastI, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 16) (by omega) v14, v15, ← bmod128 h]
  apply bmod_congr
  have vH := congrArg (·.val) hH
  simp only [wsub] at vH
  have l1 := lt128 (IScalar.hcast .U128 (i5 &&& b))
  have l2 := lt128 (IScalar.hcast .U128 (i9 &&& a))
  generalize (IScalar.hcast .U128 (i5 &&& b)).val = A at *
  generalize (IScalar.hcast .U128 (i9 &&& a)).val = B at *
  rw [ej] at e'
  generalize (if a.val < 0 then b.val else 0) = u at *
  generalize (if b.val < 0 then a.val else 0) = v at *
  generalize a.val * b.val = p at *
  clear h ej e e2 e6 e13 e14 e15 e5 e9 v14 v15
  omega

/-- A bound on the two values of Clenshaw's rule, for |t| ≤ τ. -/
def cap (c : List ℤ) (τ : ℤ) : ℤ × ℤ := c.foldr (fun x B => (|x| + 2 * τ * B.1 / 2 ^ 112 + 1 + B.2, B.1)) (0, 0)
def terms (c : List ℤ) (t : ℤ) : ℤ × ℤ := c.foldr (fun x (b : ℤ × ℤ) => (x + 2 * t * b.1 / 2 ^ 112 - b.2, b.1)) (0, 0)
/-- How far the series may lie from its first coefficient. -/
def spread (c : List ℤ) (τ : ℤ) : ℤ := τ * (cap c.tail τ).1 / 2 ^ 112 + 1 + (cap c.tail τ).2
theorem div_le {t τ b B : ℤ} (ht : |t| ≤ τ) (hb : |b| ≤ B) : |t * b / 2 ^ 112| ≤ τ * B / 2 ^ 112 + 1 := by
  have : |t * b| ≤ τ * B := by rw [abs_mul]; exact mul_le_mul ht hb (abs_nonneg _) ((abs_nonneg _).trans ht)
  have := abs_le.1 this
  rw [abs_le]; constructor <;> omega
theorem terms_le {t τ : ℤ} (ht : |t| ≤ τ) (c : List ℤ) : |(terms c t).1| ≤ (cap c τ).1 ∧ |(terms c t).2| ≤ (cap c τ).2 := by
  induction c with
  | nil => simp [terms, cap]
  | cons x c ih =>
    refine ⟨?_, ih.1⟩
    have := div_le (t := 2 * t) (τ := 2 * τ) (by rw [abs_mul, abs_two]; omega) ih.1
    have h1 := abs_le.1 this; have h2 := abs_le.1 ih.2
    have h3 := le_abs_self x; have h4 := neg_abs_le x
    show |x + 2 * t * (terms c t).1 / 2 ^ 112 - (terms c t).2| ≤ |x| + 2 * τ * (cap c τ).1 / 2 ^ 112 + 1 + (cap c τ).2
    rw [abs_le]; constructor <;> omega
theorem cap_grows {τ : ℤ} (h : 2 ^ 111 ≤ τ) (c : List ℤ) : 0 ≤ (cap c τ).2 ∧ (cap c τ).2 ≤ (cap c τ).1 ∧
    ∀ k, (cap (c.drop k) τ).1 ≤ (cap c τ).1 := by
  induction c with
  | nil => simp [cap]
  | cons x c ih =>
    have p : 2 ^ 112 * (cap c τ).1 ≤ 2 * τ * (cap c τ).1 := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have := abs_nonneg x
    have g : (cap c τ).1 ≤ (cap (x :: c) τ).1 := by
      show _ ≤ |x| + 2 * τ * (cap c τ).1 / 2 ^ 112 + 1 + (cap c τ).2
      omega
    refine ⟨ih.1.trans ih.2.1, g, fun k => ?_⟩
    cases k with
    | zero => rfl
    | succ k => exact (ih.2.2 k).trans g
theorem chebyshev_near {t τ : ℤ} (ht : |t| ≤ τ) (c : List ℤ) : |Normal.chebyshev c t - c.headD 0| ≤ spread c τ := by
  have h := terms_le ht c.tail
  have h1 := abs_le.1 (div_le ht h.1); have h2 := abs_le.1 h.2
  show |c.headD 0 + t * (terms c.tail t).1 / 2 ^ 112 - (terms c.tail t).2 - c.headD 0| ≤ _
  rw [spread, abs_le]; constructor <;> omega
/-- The series fits its words for |t| ≤ τ. -/
def Fine (c : List ℤ) (τ : ℤ) : Prop := 2 ^ 111 ≤ τ ∧ τ < 2 ^ 120 ∧ (cap c τ).1 < 2 ^ 126 ∧ c ≠ []
instance (c τ) : Decidable (Fine c τ) := by unfold Fine; infer_instance
theorem turn_fits {x t τ : ℤ} {c : List ℤ} (ht : |t| ≤ τ) (h0 : 2 ^ 111 ≤ τ) (h : (cap (x :: c) τ).1 < 2 ^ 126) (s : ℤ)
    (hs : |s| ≤ 2 * τ) : |s * (terms c t).1 / 2 ^ 112| < 2 ^ 126 ∧ |x + s * (terms c t).1 / 2 ^ 112| < 2 ^ 126 ∧
      |x + s * (terms c t).1 / 2 ^ 112 - (terms c t).2| < 2 ^ 126 := by
  have k := terms_le ht c
  have h1 := abs_le.1 (div_le hs k.1); have h2 := abs_le.1 k.2
  have h3 := le_abs_self x; have h4 := neg_abs_le x
  have g := (cap_grows h0 c).1
  have h : |x| + 2 * τ * (cap c τ).1 / 2 ^ 112 + 1 + (cap c τ).2 < 2 ^ 126 := h
  simp only [abs_lt]; omega
theorem chebyshev_spec (c : Slice I128) (t : I128) {τ : ℤ} (ht : |t.val| ≤ τ) (h : Fine (ints c.val) τ) :
    normal.chebyshev c t ⦃ r => r.val = Normal.chebyshev (ints c.val) t.val ⦄ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have grow := (cap_grows h0 (ints c.val)).2.2
  have n : 0 < c.val.length := by simpa [ints, List.length_pos_iff] using h3
  have cons : ∀ k (hk : k < c.val.length), (ints c.val).drop k = c.val[k].val :: (ints c.val).drop (k + 1) := fun k hk => by
    rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp [ints]
  have at' := abs_le.1 ht
  have loop : normal.chebyshev_loop ⟨1#usize, c.len⟩ c t (Array.repeat 2#usize 0#i128) ⦃ b =>
      ((b.val[0]!).val, (b.val[1]!).val) = terms ((ints c.val).drop 1) t.val ⦄ := by
    unfold normal.chebyshev_loop
    refine index_loop _ (fun k b => 1 ≤ k ∧ ((b.val[0]!).val, (b.val[1]!).val) =
      terms ((ints c.val).drop (c.val.length - k + 1)) t.val) _ _ _ _ (by simpa using Nat.succ_le_of_lt n) ⟨le_rfl, ?_⟩ ?_ ?_
    · rw [List.drop_of_length_le (by simp; omega)]; rfl
    · rintro i it it' b hi e ⟨k1, a⟩
      have hi : i.val < c.val.length := by simpa using hi
      simp only [normal.chebyshev_loop.body, e, bind_tc_ok]
      step as ⟨j, ej⟩
      have ej : j.val = c.val.length - i.val := by simpa using ej
      step as ⟨x, ex⟩
      step as ⟨s, es⟩
      step as ⟨b0, e0⟩
      have cj := cons j.val (by omega)
      rw [← ex, ej] at cj
      have v0 : b0.val = (terms ((ints c.val).drop (c.val.length - i.val + 1)) t.val).1 := by
        rw [← a, e0, getElem!_pos _ 0 (by simp)]
      have fit := turn_fits ht h0 (cj ▸ (grow _).trans_lt h2) s.val (by rw [es, abs_mul]; simp; omega)
      rw [← v0] at fit
      step with mul_wide_spec s b0 (by omega) as ⟨m, em⟩
      rw [← em] at fit
      have f2 := abs_lt.1 fit.2.1
      step as ⟨y, ey⟩
      step as ⟨b1, e1⟩
      have v1 : b1.val = (terms ((ints c.val).drop (c.val.length - i.val + 1)) t.val).2 := by
        rw [← a, e1, getElem!_pos _ 1 (by simp)]
      rw [← v1] at fit
      have f3 := abs_lt.1 fit.2.2
      step as ⟨z, ez⟩
      step as ⟨b2, e2⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [show c.val.length - (i.val + 1) + 1 = c.val.length - i.val by omega, cj]
      show (z.val, b2.val) = (x.val + 2 * t.val * (terms _ _).1 / 2 ^ 112 - (terms _ _).2, (terms _ _).1)
      rw [← v0, ← v1, ez, ey, em, es, e2, e0]
    · rintro it it' b e ⟨_, a⟩
      simp only [normal.chebyshev_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
  unfold normal.chebyshev
  step with loop as ⟨b, a⟩
  step as ⟨x, ex⟩
  step as ⟨b0, e0⟩
  have c0 := cons 0 n
  rw [List.drop_zero] at c0
  have ex : c.val[0] = x := ex.symm
  rw [ex] at c0
  have v0 : b0.val = (terms ((ints c.val).drop 1) t.val).1 := by rw [← a, e0, getElem!_pos _ 0 (by simp)]
  have fit := turn_fits ht h0 (c0 ▸ h2) t.val (by omega)
  rw [← v0] at fit
  step with mul_wide_spec t b0 (by omega) as ⟨m, em⟩
  rw [← em] at fit
  have f2 := abs_lt.1 fit.2.1
  step as ⟨y, ey⟩
  step as ⟨b1, e1⟩
  have v1 : b1.val = (terms ((ints c.val).drop 1) t.val).2 := by rw [← a, e1, getElem!_pos _ 1 (by simp)]
  rw [← v1] at fit
  have f3 := abs_lt.1 fit.2.2
  step as ⟨z, ez⟩
  rw [c0]
  show z.val = x.val + t.val * (terms ((ints c.val).drop 1) _).1 / 2 ^ 112 - (terms ((ints c.val).drop 1) _).2
  rw [← v0, ← v1, ez, ey, em]
theorem bmod_small {x : ℤ} (h : |x| < 2 ^ 127) : x.bmod I128.size = x := by
  rw [show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]; exact bmod128 h
theorem narrow_spec (x : I128) (bits : U32) (h1 : 1 ≤ bits.val) (h2 : bits.val < 112) (h : |x.val| < 2 ^ 126) :
    normal.narrow x bits ⦃ r => r.val = roundedUp x.val (112 - bits.val) ⦄ := by
  unfold normal.narrow
  have hW := WIDE_val
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have p : (2 : ℤ) ^ (112 - bits.val - 1) ≤ 2 ^ 111 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p0 : (0 : ℤ) < 2 ^ (112 - bits.val - 1) := by positivity
  have v2 : i2.val = 2 ^ (112 - bits.val - 1) := by
    rw [e2, e1, e0, hW, Int.shiftLeft_eq, one_mul, bmod_small (by rw [abs_of_pos p0]; omega)]
  have := abs_lt.1 h
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨r, er⟩
  rw [er, shr_eq, e3, v2, e4, hW, roundedUp]
end Nm
@[step] theorem zero_spec (x : U64) : normal.zero x ⦃ r => r.val = if x.val = 0 then 2 ^ 64 - 1 else 0 ⦄ :=
  spec_mono (Nm.zero_mask x) fun _ h => h.val

end Refine.Glaze
