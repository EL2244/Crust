import Model.Reject.NumC
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Num
variable {e : Nat → ℝ}

theorem cp_odd (ho : ∀ d, d % 2 = 1 → e d = 0) : ∀ k m, m % 2 = 1 → cp e k m = 0
  | 0, m, h => by rw [cp]; exact iv_false (by omega)
  | k + 1, m, h => by
    rw [cp]
    refine sumTo_eq_zero (fun d hd => ?_)
    by_cases c : d % 2 = 1
    · rw [ho d c, Semiring.zero_mul]
    · rw [cp_odd ho k (m - d) (by omega), Semiring.mul_zero]

theorem cp_half (ho : ∀ d, d % 2 = 1 → e d = 0) : ∀ k j, cp e k (2 * j) = cp (fun i => e (2 * i)) k j
  | 0, j => by
    rw [cp, cp]
    by_cases c : j = 0
    · rw [iv_true (by omega), iv_true c]
    · rw [iv_false (by omega), iv_false c]
  | k + 1, j => by
    have := sum_even (fun i => e (2 * i) * cp (fun i => e (2 * i)) k (j - i)) (2 * j + 1)
    rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega] at this
    rw [cp, cp, ← this]
    refine sumTo_congr (fun d hd => ?_)
    split
    · rw [show 2 * (d / 2) = d by omega, show 2 * j - d = 2 * (j - d / 2) by omega, cp_half ho k]
    · rw [ho d (by omega), Semiring.zero_mul]

theorem sum_len {f : Nat → ℝ} (h : ∀ i, 0 ≤ f i) {a b : Nat} (hab : a ≤ b) : sumTo a f ≤ sumTo b f := by
  have := sumTo_nonneg (n := b - a) (f := fun i => f (a + i)) (fun i _ => h _)
  rw [show b = a + (b - a) by omega, sumTo_split]; grind

theorem tri (f g : Nat → ℝ) (T : Nat) : sumTo T (fun m => sumTo (m + 1) (fun d => f d * g (m - d)))
    = sumTo T (fun d => f d * sumTo (T - d) g) := by
  induction T with
  | zero => rw [sumTo_zero, sumTo_zero]
  | succ T ih =>
    rw [sumTo_succ, ih, sumTo_succ T (fun d => f d * g (T - d)), sumTo_succ T (fun d => f d * sumTo (T + 1 - d) g),
      sumTo_congr (f := fun d => f d * sumTo (T + 1 - d) g) (g := fun d => f d * sumTo (T - d) g + f d * g (T - d))
        (fun d hd => by rw [show T + 1 - d = T - d + 1 by omega, sumTo_succ]; grind), sumTo_add,
      show T + 1 - T = 0 + 1 by omega, sumTo_succ, sumTo_zero, Nat.sub_self]
    grind

theorem cp_total (h0 : ∀ d, 0 ≤ e d) {s : ℝ} (hs : ∀ L, sumTo L e ≤ s) : ∀ k T, sumTo T (cp e k) ≤ s ^ k
  | 0, T => by
    rw [Semiring.pow_zero]
    cases T with
    | zero => rw [sumTo_zero]; grind
    | succ T =>
      rw [sumTo_single (T + 1) 0 _ (by omega) (fun i _ h => by rw [cp]; exact iv_false h), cp, iv_true rfl]; grind
  | k + 1, T => by
    have s0 : 0 ≤ s := by have := hs 0; rwa [sumTo_zero] at this
    have a : sumTo T (cp e (k + 1)) = sumTo T (fun d => e d * sumTo (T - d) (cp e k)) := by
      rw [← tri]; exact sumTo_congr (fun m _ => by rw [cp])
    have b := sumTo_le (n := T) (f := fun d => e d * sumTo (T - d) (cp e k)) (g := fun d => e d * s ^ k)
      (fun d _ => mul_le_left (h0 d) (cp_total h0 hs k _))
    rw [sumTo_mul_right] at b
    have c := mul_le_right (pow_nonneg' s0 k) (hs T)
    rw [a, Semiring.pow_succ]; grind

theorem cp_scale (z : ℝ) : ∀ k m, cp e k m * z ^ m = cp (fun d => e d * z ^ d) k m
  | 0, m => by
    rw [cp, cp]
    by_cases c : m = 0
    · rw [c, Semiring.pow_zero, Semiring.mul_one]
    · rw [iv_false c, Semiring.zero_mul]
  | k + 1, m => by
    rw [cp, cp, ← sumTo_mul_right]
    refine sumTo_congr (fun d hd => ?_)
    rw [← cp_scale z k, show z ^ m = z ^ d * z ^ (m - d) by rw [← Semiring.pow_add]; congr 1; omega]
    grind

noncomputable def cpN (l : List Nat) (k : Nat) : List Nat := Nat.rec [1] (fun _ ih => convT 66 l ih) k

theorem cp_list (h0 : ∀ d, 0 ≤ e d) {S : ℝ} (hS : 0 ≤ S) {l : List Nat} (h : ∀ j, j ≤ 65 → e j * S ≤ at' l j) :
    ∀ k j, j ≤ 65 → cp e k j * S ^ k ≤ at' (cpN l k) j
  | 0, j, _ => by
    rw [cp, Semiring.pow_zero, Semiring.mul_one]
    cases j with
    | zero => rw [iv_true rfl]; exact Std.le_of_eq Noise.cast_one.symm
    | succ j => rw [iv_false (by omega)]; exact at_nonneg _ _
  | k + 1, j, hj => by
    rw [show cpN l (k + 1) = convT 66 l (cpN l k) from rfl, at_convT _ _ _ (by omega), cp, ← sumTo_mul_right]
    refine sumTo_le (fun d hd => ?_)
    have := Noise.mul_le_mul4 (mul_nonneg' (h0 d) hS) (h d (by omega))
      (mul_nonneg' (cp_nonneg h0 k (j - d)) (pow_nonneg' hS k)) (cp_list h0 hS h k (j - d) (by omega))
    rw [Semiring.pow_succ]; grind

theorem sum_half (h0 : ∀ d, 0 ≤ e d) (ho : ∀ d, d % 2 = 1 → e d = 0) (k T : Nat) {g : Nat → ℝ} (hg : ∀ m, 0 ≤ g m) :
    sumTo T (fun m => g m * cp e k m) ≤ sumTo T (fun j => g (2 * j) * cp (fun i => e (2 * i)) k j) := by
  have a := sum_even (fun j => g (2 * j) * cp (fun i => e (2 * i)) k j) T
  rw [sumTo_congr (g := fun m => if m % 2 = 0 then g (2 * (m / 2)) * cp (fun i => e (2 * i)) k (m / 2) else 0) (fun m _ => by
    split
    · rw [← cp_half ho, show 2 * (m / 2) = m by omega]
    · rw [cp_odd ho k m (by omega), Semiring.mul_zero]), a]
  cases T with
  | zero => rw [sumTo_zero]; exact Std.le_refl _
  | succ T => exact sum_len (fun j => mul_nonneg' (hg _) (cp_nonneg (fun i => h0 _) k j)) (by omega)

theorem e2_nonneg (c : Nat → ℝ) (d : Nat) : 0 ≤ e2 c d := by
  rw [e2, Field.div_eq_mul_inv]
  exact mul_nonneg' (sq_nn _) (Noise.inv_nonneg' (Noise.cast_nonneg _))
theorem e2_odd {c : Nat → ℝ} (hc : Coef c) (d : Nat) (h : d % 2 = 1) : e2 c d = 0 := by
  rw [e2, hc.odd d h]; grind
theorem div_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Field.div_eq_mul_inv]; exact mul_nonneg' ha (Noise.inv_nonneg' hb)

noncomputable def aOf (n k b s : Nat) : ℝ := (b : ℝ) * (fact k : ℝ) / ((2 : ℝ) ^ s * (n : ℝ) ^ k)
theorem two_pos' (s : Nat) : (0 : ℝ) < 2 ^ s := Noise.pow_pos' (by grind) s
theorem aOf_nonneg (n k b s : Nat) : 0 ≤ aOf n k b s :=
  div_nn (mul_nonneg' (Noise.cast_nonneg _) (Noise.cast_nonneg _))
    (mul_nonneg' (Std.le_of_lt (two_pos' s)) (pow_nonneg' (Noise.cast_nonneg _) _))
theorem aOf_mul {n : Nat} (hn : 0 < n) (k b s : Nat) : aOf n k b s * ((2 : ℝ) ^ s * (n : ℝ) ^ k) = (b : ℝ) * (fact k : ℝ) := by
  have := mul_pos' (two_pos' s) (Noise.pow_pos' (Noise.cast_pos (K := ℝ) hn) k)
  exact Field.div_mul_cancel (by grind)
theorem choose_aOf {n : Nat} (hn : 0 < n) (k b s : Nat) : (choose n k : ℝ) * aOf n k b s ≤ (b : ℝ) / 2 ^ s := by
  have a := aOf_mul hn k b s
  have c := Noise.cast_le (K := ℝ) (choose_le_pow n k)
  rw [Noise.cast_mul, cast_pow] at c
  have hp := Noise.pow_pos' (Noise.cast_pos (K := ℝ) hn) k
  have ht := two_pos' s
  have d : (b : ℝ) / 2 ^ s * 2 ^ s = b := Field.div_mul_cancel (by grind)
  have f := mul_le_left (Noise.cast_nonneg (K := ℝ) b) c
  apply Noise.le_of_mul_le (mul_pos' ht hp)
  generalize (2 : ℝ) ^ s = t at *
  generalize (n : ℝ) ^ k = p at *
  generalize aOf n k b s = A at *
  generalize (b : ℝ) / t = q at *
  calc t * p * ((choose n k : ℝ) * A) = (choose n k : ℝ) * (A * (t * p)) := by grind
    _ = (b : ℝ) * ((choose n k : ℝ) * (fact k : ℝ)) := by rw [a]; grind
    _ ≤ (b : ℝ) * p := f
    _ = t * p * q := by rw [← d]; grind

theorem sq_of_check {n : Nat} (hn : 0 < n) {k b X Den : Nat} {S : ℝ} (hD : 0 < Den) (hS : S * (Den : ℝ) ≤ (X : ℝ))
    (h : Nat.ble (n ^ (2 * k) * X * 2 ^ 400) (b * b * (fact k * fact k) * Den) = true) :
    S ≤ aOf n k b 200 * aOf n k b 200 := by
  have c := of_ble h
  have a := aOf_mul hn k b 200
  have hp := Noise.pow_pos' (Noise.cast_pos (K := ℝ) hn) k
  have ht := two_pos' 200
  clear h
  have dp := Noise.cast_pos (K := ℝ) hD
  simp only [Noise.cast_mul, cast_pow] at c
  rw [show 2 * k = k + k by omega, Semiring.pow_add, show (400 : Nat) = 200 + 200 from rfl, Semiring.pow_add,
    Noise.cast_lit 2] at c
  generalize (2 : ℝ) ^ 200 = t at *
  generalize (n : ℝ) ^ k = p at *
  generalize aOf n k b 200 = A at *
  have q := mul_pos' ht hp
  have u := mul_le_left (Std.le_of_lt (mul_pos' q q)) hS
  apply Noise.le_of_mul_le (mul_pos' (mul_pos' q q) dp)
  calc t * p * (t * p) * (Den : ℝ) * S = t * p * (t * p) * (S * (Den : ℝ)) := by grind
    _ ≤ t * p * (t * p) * (X : ℝ) := u
    _ = p * p * (X : ℝ) * (t * t) := by grind
    _ ≤ (b : ℝ) * (b : ℝ) * ((fact k : ℝ) * (fact k : ℝ)) * (Den : ℝ) := c
    _ = ((b : ℝ) * (fact k : ℝ)) * ((b : ℝ) * (fact k : ℝ)) * (Den : ℝ) := by grind
    _ = t * p * (t * p) * (Den : ℝ) * (A * A) := by rw [← a]; grind

theorem nu_ok {n k : Nat} (hn : 0 < n) : (k : ℝ) / (n : ℝ) * ((n / k : Nat) : ℝ) ≤ 1 := by
  have p := Noise.cast_pos (K := ℝ) hn
  have a := Noise.cast_le (K := ℝ) (Nat.mul_div_le n k)
  rw [Noise.cast_mul] at a
  have d : (k : ℝ) / (n : ℝ) * n = k := Field.div_mul_cancel (by grind)
  apply Noise.le_of_mul_le p
  generalize (k : ℝ) / (n : ℝ) = x at *
  calc (n : ℝ) * (x * ((n / k : Nat) : ℝ)) = (x * n) * ((n / k : Nat) : ℝ) := by grind
    _ ≤ (n : ℝ) * 1 := by rw [d]; grind

end Num
end Rej
