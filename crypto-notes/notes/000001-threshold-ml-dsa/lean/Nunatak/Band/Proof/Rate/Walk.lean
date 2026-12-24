import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic
/-! # The mean size of a sum of 49 uniform values

Let each step be uniform on the odd numbers in `[-8191, 8191]`. The mean of `|a + step|` is one application of an operator `T`, and
a sum of `n` independent steps with any signs takes `n` applications. A sum over a window of 8192 places turns a binomial coefficient
into a difference of the next one, so 49 applications have a closed form, which gives a mean size of at most 26,445. -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Finset Function
open scoped BigOperators fwdDiff

/-- A uniform odd number in `[-8191, 8191]`. -/
def step (u : Fin 8192) : ℤ := 2 * (u.val : ℤ) - 8191
/-- The mean after one step. -/
def T (f : ℤ → ℝ) (a : ℤ) : ℝ := 𝔼 u : Fin 8192, f (a + step u)

theorem step_rev (u : Fin 8192) : step u.rev = -step u := by
  unfold step
  rw [Fin.val_rev]
  have := u.2
  omega

theorem T_neg (f : ℤ → ℝ) (a : ℤ) : 𝔼 u : Fin 8192, f (a + -step u) = T f a :=
  Finset.expect_equiv Fin.revPerm (by simp) fun u _ => by rw [Fin.revPerm_apply, step_rev]

theorem T_mono {f g : ℤ → ℝ} (h : ∀ a, f a ≤ g a) (a : ℤ) : T f a ≤ T g a := expect_le_expect fun _ _ => h _

theorem iter_mono (n : ℕ) {f g : ℤ → ℝ} (h : ∀ a, f a ≤ g a) (a : ℤ) : T^[n] f a ≤ T^[n] g a := by
  induction n generalizing f g with
  | zero => exact h a
  | succ n ih => exact ih (T_mono h)

theorem abs_le_T (a : ℤ) : |(a : ℝ)| ≤ T (fun x => |(x : ℝ)|) a := by
  have two : 2 * T (fun x => |(x : ℝ)|) a =
      𝔼 u : Fin 8192, (|((a + step u : ℤ) : ℝ)| + |((a + -step u : ℤ) : ℝ)|) := by
    rw [expect_add_distrib, T_neg (fun x => |(x : ℝ)|) a, two_mul]
    rfl
  have low : 2 * |(a : ℝ)| ≤ 𝔼 u : Fin 8192, (|((a + step u : ℤ) : ℝ)| + |((a + -step u : ℤ) : ℝ)|) := by
    refine le_expect univ_nonempty fun u _ => ?_
    have := abs_add_le ((a + step u : ℤ) : ℝ) ((a + -step u : ℤ) : ℝ)
    rw [show ((a + step u : ℤ) : ℝ) + ((a + -step u : ℤ) : ℝ) = 2 * a by push_cast; ring, abs_mul, abs_two] at this
    exact this
  linarith

theorem iter_abs_le {n m : ℕ} (h : n ≤ m) : T^[n] (fun x => |(x : ℝ)|) 0 ≤ T^[m] (fun x => |(x : ℝ)|) 0 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iter_mono _ abs_le_T 0)

/-- A fresh value at one place keeps the mean. -/
theorem expect_update {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (i : ι) (G : (ι → α) → ℝ) :
    𝔼 u, G u = 𝔼 u, 𝔼 x, G (update u i x) := by
  have inv : Involutive fun z : (ι → α) × α => (update z.1 i z.2, z.1 i) := fun z => by
    simp only [update_idem, update_self, update_eq_self]
  have e : 𝔼 z : (ι → α) × α, G (update z.1 i z.2) = 𝔼 z : (ι → α) × α, G z.1 :=
    Finset.expect_equiv inv.toPerm (by simp) fun _ _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at e
  rw [e]
  exact expect_congr rfl fun u _ => (expect_const univ_nonempty _).symm

/-- **A sum of independent steps with any signs.** -/
theorem walk {ι κ : Type} [Fintype ι] [DecidableEq ι] (p : κ → ι) (hp : Injective p) (ε : κ → ℤ) (S : Finset κ)
    (hε : ∀ e ∈ S, ε e = 1 ∨ ε e = -1) (f : ℤ → ℝ) :
    𝔼 u : ι → Fin 8192, f (∑ e ∈ S, ε e * step (u (p e))) = T^[#S] f 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp only [sum_empty, card_empty, iterate_zero, id]; exact expect_const univ_nonempty _
  | insert e S he ih =>
    rw [card_insert_of_notMem he, iterate_succ_apply, ← ih (fun e' h => hε e' (mem_insert_of_mem h)), expect_update (p e)]
    refine expect_congr rfl fun u _ => ?_
    have keep (x) : ∑ e' ∈ insert e S, ε e' * step (update u (p e) x (p e')) =
        ∑ e' ∈ S, ε e' * step (u (p e')) + ε e * step x := by
      rw [sum_insert he, update_self, add_comm]
      congr 1
      exact sum_congr rfl fun e' h => by rw [update_of_ne fun q : p e' = p e => he (by rw [← hp q]; exact h)]
    simp only [keep]
    rcases hε e (mem_insert_self _ _) with h | h <;> rw [h]
    · simp only [one_mul]; rfl
    · simp only [neg_mul, one_mul]; exact T_neg f _

/-- The sum over a window of 8192 places. -/
def U (F : ℤ → ℝ) (y : ℤ) : ℝ := ∑ u ∈ range 8192, F (y + u)
/-- A binomial coefficient, zero at negative places. -/
def binom (n : ℕ) (y : ℤ) : ℝ := (y.toNat.choose n : ℕ)

theorem iter_T (n : ℕ) (f : ℤ → ℝ) (r y : ℤ) :
    T^[n] f (2 * y + r + 8191 * n) = U^[n] (fun x => f (2 * x + r)) y / 8192 ^ n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', T, U, expect_eq_sum_div_card, card_univ, Fintype.card_fin, sum_div, sum_div,
      ← Fin.sum_univ_eq_sum_range fun u => U^[n] (fun x => f (2 * x + r)) (y + u) / 8192 ^ (n + 1)]
    refine sum_congr rfl fun u _ => ?_
    rw [show 2 * y + r + 8191 * ((n + 1 : ℕ) : ℤ) + step u = 2 * (y + u.val) + r + 8191 * n by unfold step; push_cast; ring, ih,
      div_div, pow_succ]
    norm_num

theorem pascal (n : ℕ) (y : ℤ) : binom (n + 2) (y + 1) - binom (n + 2) y = binom (n + 1) y := by
  unfold binom
  rcases le_or_gt 0 y with h | h
  · rw [show (y + 1).toNat = y.toNat + 1 by omega, Nat.choose_succ_succ]
    push_cast
    ring
  · rw [show (y + 1).toNat = 0 by omega, show y.toNat = 0 by omega]
    simp

theorem U_binom (n : ℕ) : U (binom (n + 1)) = Δ_[(8192 : ℤ)] (binom (n + 2)) := funext fun y => by
  have e := sum_range_sub (fun u : ℕ => binom (n + 2) (y + u)) 8192
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, pascal] at e
  rw [U, e, fwdDiff]
  simp

theorem U_diff : Function.Commute U (Δ_[(8192 : ℤ)] : (ℤ → ℝ) → ℤ → ℝ) := fun F => funext fun y => by
  simp only [U, fwdDiff, sum_sub_distrib, add_right_comm]

theorem iter_U (n : ℕ) : U^[n] (binom 1) = (Δ_[(8192 : ℤ)])^[n] (binom (n + 1)) := by
  induction n with
  | zero => rw [iterate_zero_apply, iterate_zero_apply]
  | succ n ih => rw [iterate_succ_apply', ih, (U_diff.iterate_right n).eq, U_binom, iterate_succ_apply]

theorem U_mono (n : ℕ) {F G : ℤ → ℝ} (h : ∀ y, F y ≤ 2 * G y) (y : ℤ) : U^[n] F y ≤ 2 * U^[n] G y := by
  induction n generalizing F G with
  | zero => exact h y
  | succ n ih => exact ih fun x => by rw [U, U, mul_sum]; exact sum_le_sum fun _ _ => h _

theorem count_walk : 4 * ∑ k ∈ range 50, (-1 : ℤ) ^ (49 - k) * ((Nat.descFactorial 49 k / k.factorial : ℕ) : ℤ) *
    (((-200679 + (k : ℤ) * 8192).toNat.descFactorial 50 / Nat.factorial 50 : ℕ) : ℤ) ≤ 26445 * 8192 ^ 49 := by
  decide +kernel

theorem closed_form : 4 * U^[49] (binom 1) (-200679) ≤ 26445 * 8192 ^ 49 := by
  rw [iter_U, fwdDiff_iter_eq_sum_shift]
  have h : ((4 * ∑ k ∈ range 50, (-1 : ℤ) ^ (49 - k) * ((Nat.descFactorial 49 k / k.factorial : ℕ) : ℤ) *
    (((-200679 + (k : ℤ) * 8192).toNat.descFactorial 50 / Nat.factorial 50 : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((26445 * 8192 ^ 49 : ℤ) : ℝ) :=
    Int.cast_le.2 count_walk
  simp only [← Nat.choose_eq_descFactorial_div_factorial] at h
  push_cast at h
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun k _ => ?_)) (h.trans_eq (by norm_num))
  rw [binom, zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rfl

theorem iter_split (n : ℕ) (f : ℤ → ℝ) (a : ℤ) : T^[n] (fun x => 2 * f x - x) a = 2 * T^[n] f a - a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ← ih]
    refine congrArg (T^[n] · a) (funext fun y => ?_)
    have z : 2 * T (fun x => (x : ℝ)) y = 2 * y := by
      rw [two_mul]
      nth_rewrite 2 [← T_neg]
      rw [T, ← expect_add_distrib]
      exact (expect_congr rfl fun u _ => by push_cast; ring).trans (expect_const univ_nonempty _)
    have z' : (𝔼 u : Fin 8192, ((y + step u : ℤ) : ℝ)) = y := by unfold T at z; linarith
    rw [T, expect_sub_distrib, ← mul_expect, z']
    rfl

/-- **The mean size of a sum of at most 49 steps.** -/
theorem walk_abs {n : ℕ} (h : n ≤ 49) : T^[n] (fun x => |(x : ℝ)|) 0 ≤ 26445 := by
  refine (iter_abs_le h).trans ?_
  have e : (fun x : ℤ => |(x : ℝ)|) = fun x : ℤ => 2 * max (x : ℝ) 0 - x := funext fun x => by
    rcases le_total 0 (x : ℝ) with l | l
    · rw [abs_of_nonneg l, max_eq_left l]; ring
    · rw [abs_of_nonpos l, max_eq_right l]; ring
  have t := iter_T 49 (fun x => max (x : ℝ) 0) (-1) (-200679)
  rw [show (2 * -200679 + -1 + 8191 * ((49 : ℕ) : ℤ) : ℤ) = 0 by norm_num] at t
  have m := U_mono 49 (F := fun x => max (((2 * x + -1 : ℤ)) : ℝ) 0) (G := binom 1) (fun y => by
    rw [binom, Nat.choose_one_right]
    refine max_le ?_ (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    have : 2 * y + -1 ≤ 2 * (y.toNat : ℤ) := by omega
    exact_mod_cast this) (-200679)
  rw [e, iter_split, t, Int.cast_zero, sub_zero, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have c := closed_form
  generalize U^[49] (binom 1) (-200679) = A at m c
  generalize U^[49] (fun x => max (((2 * x + -1 : ℤ)) : ℝ) 0) (-200679) = B at m ⊢
  generalize (8192 : ℝ) ^ 49 = C at c ⊢
  linarith
end Nunatak.Band.RateProof
