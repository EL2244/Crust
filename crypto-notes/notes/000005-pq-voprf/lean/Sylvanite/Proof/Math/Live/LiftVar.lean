import Meta.Num
import Sylvanite.Proof.Math.Live.LiftCheck
import Sylvanite.Proof.Math.Live.LiftWorst
import Sylvanite.Proof.Math.Live.LiftCert0
import Sylvanite.Proof.Math.Live.LiftCert1
import Sylvanite.Proof.Math.Live.LiftCert2
import Sylvanite.Proof.Math.Live.LiftCert3
/-! Mean and variance of the squared norm of a uniform lift, for `d = 256`. -/
open Finset PrimeCert
namespace Sylvanite.Live.Lift

section
variable {p : ℕ} [hp : Fact p.Prime] (y : ZMod p) (T : List (ℤ × ℕ)) (d : ℕ)

/-- The sum of the squares of the `d` rotations of the form. -/
noncomputable def normSq (x : ZMod p) : ℝ := ∑ a ∈ range d, form y T (x * y ^ a) ^ 2

/-- The mean of `ℓ(x)² ℓ(x y^δ)²`. -/
noncomputable def G (δ : ℕ) : ℝ := av fun x => form y T x ^ 2 * form y T (x * y ^ δ) ^ 2

variable {y d} (h2 : p % 2 = 1) (hy : y ^ d = -1)
include h2

theorem form_neg (x : ZMod p) : form y T (-x) = -form y T x := by
  simp only [form, neg_mul, u_neg h2, mul_neg]
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons, List.sum_cons, ih]; ring

include hy

theorem form_period (x : ZMod p) : form y T (x * y ^ d) ^ 2 = form y T x ^ 2 := by
  rw [hy, mul_neg, mul_one, form_neg T h2, neg_sq]

theorem normSq_mul (x : ZMod p) (a : ℕ) : normSq y T d (x * y ^ a) = normSq y T d x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e1 := sum_range_succ (fun i => form y T (x * y ^ a * y ^ i) ^ 2) d
    rw [sum_range_succ', form_period T h2 hy, pow_zero, mul_one] at e1
    rw [← ih, normSq, normSq, ← add_right_cancel e1]
    exact sum_congr rfl fun i _ => by congr 2; ring

omit h2 in
theorem y_ne (hd : d ≠ 0) : y ≠ 0 := by rintro rfl; simp [hd] at hy

omit h2 in
theorem av_rot (hd : d ≠ 0) (a : ℕ) (f : ZMod p → ℝ) : (av fun x => f (x * y ^ a)) = av f := by
  simpa using av_affine (pow_ne_zero a (y_ne hy hd)) 0 f

omit h2 in
theorem av_normSq (hd : d ≠ 0) : av (normSq y T d) = d * av fun x => form y T x ^ 2 := by
  unfold normSq
  rw [av_sum, sum_congr rfl fun a _ => av_rot hy hd a fun x => form y T x ^ 2]; simp

theorem av_normSq_sq (hd : d ≠ 0) :
    (av fun x => normSq y T d x ^ 2) = d * ∑ δ ∈ range d, G y T δ := by
  have e (x) : normSq y T d x ^ 2 =
      ∑ a ∈ range d, form y T (x * y ^ a) ^ 2 * normSq y T d (x * y ^ a) := by
    simp only [normSq_mul T h2 hy, ← sum_mul]; rw [pow_two]; rfl
  simp only [e]
  rw [av_sum, sum_congr rfl fun a _ => av_rot hy hd a fun x => form y T x ^ 2 * normSq y T d x]
  simp only [normSq, mul_sum, av_sum, G]; simp [mul_sum]

theorem G_symm (hd : d ≠ 0) {δ δ' : ℕ} (h : δ + δ' = d) : G y T δ = G y T δ' := by
  rw [G, ← av_rot hy hd δ']
  simp only [mul_assoc _ (y ^ δ'), ← pow_add, h, form_period T h2 hy, G, mul_comm]
end

/-- The squared norm of a lift as a sum over rotations. -/
theorem nsq_short_eq (P : Params) (h2 : P.p % 2 = 1) {y g : P.F} (hy : y ^ P.d = -1)
    {T : List (ℤ × ℕ)} (hT : ∀ t ∈ T, t.2 < P.d)
    (ht : P.t = (T.map fun t => (t.1 : P.Rd) * Neg.x ℤ P.d ^ t.2).sum)
    (hg : ∀ i : Fin P.d, ((Neg.coeff P.t' i : ℤ) : P.F) = g * y ^ (2 * P.d - i)) (μ : P.F) :
    (Neg.nsq (P.short μ) : ℝ) = normSq y T P.d (μ * g * y) := by
  have hp := p_pos (p := P.p)
  have r (i : Fin P.d) : Neg.coeff (resid P μ) i = (μ * g * y ^ (2 * P.d - i)).valMinAbs := by
    rw [eq_comm, ZMod.valMinAbs_spec]
    have := resid_mem P μ i
    refine ⟨?_, by omega, by omega⟩
    simp [resid, hg, mul_assoc]
  have k (j) (hj : j < P.d) (a : Fin P.d) : 
      ((Neg.coeff (Neg.x ℤ P.d ^ j * resid P μ) a : ℤ) : ℝ) =
      P.p * u (μ * g * y ^ (2 * P.d - a) * y ^ j) := by
    have := a.2
    rw [show j = (⟨j, hj⟩ : Fin P.d) from rfl, Neg.coeff_x_pow_mul, r, Neg.sgn,
      mul_assoc (μ * g), ← pow_add]
    by_cases h : j ≤ a
    · rw [Fin.sub_val_of_le (by exact h), if_pos (by dsimp only; omega), u]
      dsimp only
      rw [show 2 * P.d - (a - j) = 2 * P.d - a + j by omega]; push_cast; field_simp
    · rw [Fin.coe_sub_iff_lt.2 (by exact not_le.1 h), if_neg (by dsimp only; omega)]
      dsimp only
      rw [show 2 * P.d - a + j = 2 * P.d - (P.d + a - j) + P.d by omega, pow_add, hy, mul_neg, mul_neg,
        u_neg h2, u, mul_one]
      push_cast; field_simp
  have c (a : Fin P.d) : 
      ((Neg.coeff (P.short μ) a : ℤ) : ℝ) = form y T (μ * g * y ^ (2 * P.d - a)) := by
    refine mul_left_cancel₀ hp.ne' ?_
    have := congrArg (fun z => ((Neg.coeff z a : ℤ) : ℝ)) (p_mul_short P μ)
    simp only [Neg.coeff_natCast_mul] at this
    push_cast at this
    rw [this, ht, form]
    clear ht
    induction T with
    | nil => simp
    | cons t T ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, map_add, Pi.add_apply, mul_assoc (t.1 : P.Rd),
        Neg.coeff_intCast_mul]
      push_cast
      rw [ih fun t ht => hT t (by simp [ht]), k _ (hT t (by simp))]; ring
  rw [Neg.nsq, normSq, ← sum_range_reflect, sum_range]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  have := a.2
  rw [c, ← form_period T h2 hy (μ * g * y * _), show 2 * P.d - a = 1 + (P.d - 1 - a) + P.d by omega]
  congr 2; ring

theorem factP : Fact Cat3.p.Prime := ⟨Cat3.p_prime⟩
attribute [local instance] factP

theorem y256_pow : (y256 : ZMod Cat3.p) ^ 256 = -1 := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_pow, ← Nat.cast_succ, ZMod.natCast_eq_zero_iff]
  decide +kernel

/-- The squared norm of a lift has mean within `1/1000` of `t256Sq · 256 / 12`, and its second moment about that
value is at most `liftVar`. -/
theorem moments256 :
    |av (normSq (y256 : ZMod Cat3.p) T256 256) - num(64 * t256Sq) / 3| ≤ 1 / 1000 ∧
    (av fun x => (normSq (y256 : ZMod Cat3.p) T256 256 x - num(64 * t256Sq) / 3) ^ 2) ≤ num(liftVar) := by
  have h2 : Cat3.p % 2 = 1 := by decide +kernel
  have hK : 2 ^ 28 ≤ Cat3.p := by decide +kernel
  have hy := y_ne y256_pow (by norm_num)
  have hW : (T256.map fun t => |t.1|).sum = num(t256L1) := by decide +kernel
  have m := abs_le.1 (mean_sound h2 hK hy hW mean256)
  have c {lo n v} (h : crossSum Cat3.p y256 T256 lo n = some v) :
      |∑ i ∈ range n, G (y256 : ZMod Cat3.p) T256 (lo + i) - v / 720| ≤ n * (num(t256L1) : ℤ) ^ 4 / 2 ^ 25 :=
    crossSum_sound h2 hK hy hW h
  have e1 := av_normSq T256 y256_pow (by norm_num)
  have e2 := av_normSq_sq T256 h2 y256_pow (by norm_num)
  set g := G (y256 : ZMod Cat3.p) T256
  have s1 : ∑ δ ∈ range 256, g δ = 2 * ∑ δ ∈ range 128, g δ - g 0 + g 128 := by
    have a := sum_range_succ g 128
    rw [sum_range_succ'] at a
    rw [sum_range_add g 128 128, ← sum_range_reflect (fun i => g (128 + i)),
      sum_congr rfl fun i hi => show g (128 + (128 - 1 - i)) = g (i + 1) from
        G_symm T256 h2 y256_pow (by norm_num) (by have := mem_range.1 hi; omega)]
    linarith
  have z := (abs_le.1 (c cross256_zero)).1
  have z' := (abs_le.1 (c cross256_128)).2
  simp only [sum_range_one, add_zero] at z z'
  have b := And.intro (abs_le.1 (c cross256_0)).2 <|
    And.intro (abs_le.1 (c cross256_8)).2 <|
    And.intro (abs_le.1 (c cross256_16)).2 <|
    And.intro (abs_le.1 (c cross256_24)).2 <|
    And.intro (abs_le.1 (c cross256_32)).2 <|
    And.intro (abs_le.1 (c cross256_40)).2 <|
    And.intro (abs_le.1 (c cross256_48)).2 <|
    And.intro (abs_le.1 (c cross256_56)).2 <|
    And.intro (abs_le.1 (c cross256_64)).2 <|
    And.intro (abs_le.1 (c cross256_72)).2 <|
    And.intro (abs_le.1 (c cross256_80)).2 <|
    And.intro (abs_le.1 (c cross256_88)).2 <|
    And.intro (abs_le.1 (c cross256_96)).2 <|
    And.intro (abs_le.1 (c cross256_104)).2 <|
    And.intro (abs_le.1 (c cross256_112)).2 <|
    (abs_le.1 (c cross256_120)).2
  have e3 : (av fun x => (normSq (y256 : ZMod Cat3.p) T256 256 x - num(64 * t256Sq) / 3) ^ 2) =
      (av fun x => normSq (y256 : ZMod Cat3.p) T256 256 x ^ 2)
        - 2 * (num(64 * t256Sq) / 3) * av (normSq (y256 : ZMod Cat3.p) T256 256) + (num(64 * t256Sq) / 3) ^ 2 := by
    rw [← av_const_mul, ← av_sub, ← av_const (α := ZMod Cat3.p) ((num(64 * t256Sq) / 3) ^ 2), ← av_add]
    congr 1; funext; ring
  push_cast at m z z' b e1 e2
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, zero_add] at b
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := b
  rw [e3, e2, e1, s1, abs_le]
  simp only [sum_range_succ, sum_range_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [m.1, m.2]

end Sylvanite.Live.Lift
