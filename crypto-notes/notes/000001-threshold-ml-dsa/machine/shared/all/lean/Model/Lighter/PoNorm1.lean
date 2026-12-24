import Model.Lighter.PoBase
/-! Tables, totals and squares. -/
set_option exponentiation.threshold 700
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
variable {n k : Nat} {c : Nat → ℝ} {e : List Nat} {tl : Nat}
theorem p200 (k : Nat) : ((2 ^ (200 * k) : Nat) : ℝ) = ((2 : ℝ) ^ 200) ^ k := by
  rw [cast_pow, Noise.cast_lit 2, Noise.pow_mul']
theorem eh0 (c : Nat → ℝ) (j : Nat) : 0 ≤ e2 c (2 * j) := Num.e2_nonneg c _
theorem Coef.e_odd (hc : Coef c e tl) (d : Nat) (h : d % 2 = 1) : e2 c d = 0 := by rw [e2, hc.odd d h]; grind

theorem cpN_len (l : List Nat) : ∀ k, (cpN l k).length = 80
  | 0 => rfl
  | k + 1 => (CoefAux.convD_length l (cpN l k)).trans (cpN_len l k)
theorem cp_list {f : Nat → ℝ} (h0 : ∀ d, 0 ≤ f d) {S : ℝ} (hS : 0 ≤ S) {l : List Nat} {B : Nat} (hB : B ≤ 80) (h : ∀ j, j < B → f j * S ≤ at' l j) :
    ∀ k j, j < B → cp f k j * S ^ k ≤ at' (cpN l k) j
  | 0, j, _ => by
    rw [cp, Semiring.pow_zero, Semiring.mul_one]
    cases j with
    | zero => rw [iv_true rfl]; exact Std.le_of_eq Noise.cast_one.symm
    | succ j => rw [iv_false (by omega)]; exact at_nonneg _ _
  | k + 1, j, hj => by
    rw [show cpN l (k + 1) = CoefAux.convD l (cpN l k) from rfl, CoefAux.at_convD _ _ (by rw [cpN_len]; omega), cp, ← sumTo_mul_right]
    refine sumTo_le (fun d hd => ?_)
    have := Noise.mul_le_mul4 (mul_nonneg' (h0 d) hS) (h d (by omega))
      (mul_nonneg' (cp_nonneg h0 k (j - d)) (pow_nonneg' hS k)) (cp_list h0 hS hB h k (j - d) (by omega))
    rw [Semiring.pow_succ]; grind

theorem cp_tab (hc : Coef c e tl) (k : Nat) {r : Nat} (hr : r < e.length) (hr' : r < 80) :
    cp (e2 c) k (2 * r) * ((2 : ℝ) ^ 200) ^ k ≤ (((cpN (e.take 80) k).getD r 0 : Nat) : ℝ) := by
  rw [cp_half hc.e_odd]
  refine cp_list (eh0 c) (Std.le_of_lt (two_pos' 200)) (B := min e.length 80) (by omega) (fun j hj => ?_) k r (by omega)
  have a := hc.le j (by omega)
  rw [at', List.getD_eq_getElem?_getD] at a
  rw [at', List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  exact a

theorem total_le {f : Nat → ℝ} (h0 : ∀ d, 0 ≤ f d) {Q : ℝ} (h : ∀ L, sumTo L f * 2 ^ 200 ≤ Q) (k T : Nat) :
    sumTo T (cp f k) * ((2 : ℝ) ^ 200) ^ k ≤ Q ^ k := by
  have t := two_pos' 200
  have d : Q / 2 ^ 200 * 2 ^ 200 = Q := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt t))
  generalize (2 : ℝ) ^ 200 = S at *
  have a := cp_total h0 (s := Q / S) (fun L => Noise.le_of_mul_le t (by have := h L; grind)) k T
  have b := mul_le_right (pow_nonneg' (Std.le_of_lt t) k) a
  rwa [← CommSemiring.mul_pow, d] at b

theorem major (hc : Coef c e tl) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (L : Nat) :
    sumTo L (fun d => e2 c (2 * d) * z ^ d) * 2 ^ 200 ≤ sumTo (e ++ [tl]).length (fun d => at' (e ++ [tl]) d * z ^ d) := by
  have a := sum_len (f := fun d => e2 c (2 * d) * z ^ d) (fun d => mul_nonneg' (eh0 c d) (pow_nonneg' h0 d))
    (show L ≤ e.length + L by omega)
  rw [sumTo_split] at a
  have b := sumTo_le (n := e.length) (f := fun d => e2 c (2 * d) * z ^ d * 2 ^ 200) (g := fun d => at' (e ++ [tl]) d * z ^ d) (fun d hd => by
    have := mul_le_right (pow_nonneg' h0 d) (hc.le d hd)
    have u : at' (e ++ [tl]) d = at' e d := by
      rw [at', at', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hd]
    rw [u]; generalize (2 : ℝ) ^ 200 = S at *; grind)
  have d := sumTo_le (n := L) (f := fun i => e2 c (2 * (e.length + i)) * z ^ (e.length + i)) (g := fun i => e2 c (2 * (e.length + i)) * z ^ e.length)
    (fun i _ => mul_le_left (eh0 c _) (by
      have := mul_le_left (pow_nonneg' h0 e.length) (pow_le_pow_left' h0 h1 i)
      rw [Semiring.one_pow] at this; rw [Semiring.pow_add]; grind))
  have r := mul_le_right (pow_nonneg' h0 e.length) (hc.tail L)
  have t := two_pos' 200
  rw [sumTo_mul_right] at b d
  have a' := mul_le_right (Std.le_of_lt t) a
  have d' := mul_le_right (Std.le_of_lt t) d
  have u : at' (e ++ [tl]) e.length = (tl : ℝ) := by rw [at']; simp
  rw [List.length_append, List.length_singleton, sumTo_succ e.length, u]
  generalize (2 : ℝ) ^ 200 = S at *
  generalize z ^ e.length = w at *
  grind

theorem sum_at (l : List Nat) : sumTo l.length (at' l) = ((l.sum : Nat) : ℝ) := by
  induction l with
  | nil => rw [List.length_nil, sumTo_zero]; exact Noise.cast_zero.symm
  | cons a l ih => rw [List.length_cons, sumTo_succ', List.sum_cons, Noise.cast_add, ← ih]; rfl
theorem Coef.tot (hc : Coef c e tl) (L : Nat) : sumTo L (fun d => e2 c (2 * d)) * 2 ^ 200 ≤ ((e.sum + tl : Nat) : ℝ) := by
  have a := major hc (z := 1) (by grind) (Std.le_refl _) L
  simp only [Semiring.one_pow, Semiring.mul_one] at a
  have b := sum_at (e ++ [tl])
  rw [List.sum_append, List.sum_singleton] at b
  rw [← b]; exact a

theorem sq_of_ok (hn : 0 < n) {b X Den : Nat} {S : ℝ} (hD : 0 < Den) (hS : S * (Den : ℝ) ≤ (X : ℝ)) (h : sqOk n k X Den b = true) :
    S ≤ aOf n k b 300 * aOf n k b 300 := by
  have c := of_ble h
  have a := aOf_mul hn k b 300
  have hp := Noise.pow_pos' (Noise.cast_pos (K := ℝ) hn) k
  have ht := two_pos' 300
  clear h
  have dp := Noise.cast_pos (K := ℝ) hD
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, cast_pow, cast_pow,
    show 2 * k = k + k by omega, Semiring.pow_add, show (600 : Nat) = 300 + 300 from rfl, Semiring.pow_add, Noise.cast_lit 2] at c
  generalize (2 : ℝ) ^ 300 = t at *
  generalize (n : ℝ) ^ k = p at *
  generalize aOf n k b 300 = A at *
  have q := mul_pos' ht hp
  have u := mul_le_left (Std.le_of_lt (mul_pos' q q)) hS
  apply Noise.le_of_mul_le (mul_pos' (mul_pos' q q) dp)
  calc t * p * (t * p) * (Den : ℝ) * S = t * p * (t * p) * (S * (Den : ℝ)) := by grind
    _ ≤ t * p * (t * p) * (X : ℝ) := u
    _ = p * p * (X : ℝ) * (t * t) := by grind
    _ ≤ (b : ℝ) * (b : ℝ) * ((fact k : ℝ) * (fact k : ℝ)) * (Den : ℝ) := c
    _ = ((b : ℝ) * (fact k : ℝ)) * ((b : ℝ) * (fact k : ℝ)) * (Den : ℝ) := by grind
    _ = t * p * (t * p) * (Den : ℝ) * (A * A) := by rw [← a]; grind

theorem cp_low {f : Nat → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ k j, j < 2 * k → cp f k j = 0
  | 0, _, h => by omega
  | k + 1, j, h => by
    rw [cp]
    refine sumTo_eq_zero (fun d hd => ?_)
    by_cases a : d = 0
    · rw [a, h0, Semiring.zero_mul]
    · by_cases b : d = 1
      · rw [b, h1, Semiring.zero_mul]
      · rw [cp_low h0 h1 k (j - d) (by omega), Semiring.mul_zero]
theorem dfact_step {R J w v : Nat} (h : (2 * J + 1) * v ≤ w) : ∀ i, R + i ≤ J → dfact (R + i) * v ^ i ≤ dfact R * w ^ i
  | 0, _ => Nat.le_refl _
  | i + 1, hi => by
    have a := dfact_step (R := R) h i (by omega)
    have b : (2 * (R + i) + 1) * v ≤ w := Nat.le_trans (Nat.mul_le_mul_right v (by omega)) h
    have := Nat.mul_le_mul a b
    rw [← Nat.add_assoc, dfact, Nat.pow_succ, Nat.pow_succ]
    calc (2 * (R + i) + 1) * dfact (R + i) * (v ^ i * v) = dfact (R + i) * v ^ i * ((2 * (R + i) + 1) * v) := by grind
      _ ≤ dfact R * w ^ i * w := this
      _ = dfact R * (w ^ i * w) := Nat.mul_assoc _ _ _
theorem dfact_up {j w v : Nat} (h : w ≤ (2 * j + 1) * v) : ∀ t, dfact j * w ^ t ≤ dfact (j + t) * v ^ t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have a := dfact_up h t
    have b : w ≤ (2 * (j + t) + 1) * v := Nat.le_trans h (Nat.mul_le_mul_right v (by omega))
    have := Nat.mul_le_mul a b
    rw [← Nat.add_assoc, dfact, Nat.pow_succ, Nat.pow_succ]
    calc dfact j * (w ^ t * w) = dfact j * w ^ t * w := (Nat.mul_assoc _ _ _).symm
      _ ≤ dfact (j + t) * v ^ t * ((2 * (j + t) + 1) * v) := this
      _ = (2 * (j + t) + 1) * dfact (j + t) * (v ^ t * v) := by grind
theorem dfact_mid {R J w v i : Nat} (hw : 0 < w) (h : dfact J * v ^ (J - R) ≤ dfact R * w ^ (J - R)) (hi : R + i ≤ J) :
    dfact (R + i) * v ^ i ≤ dfact R * w ^ i := by
  by_cases c : (2 * (R + i) + 1) * v ≤ w
  · exact dfact_step c i (Nat.le_refl _)
  · have a := Nat.mul_le_mul_right (v ^ i) (dfact_up (j := R + i) (w := w) (v := v) (by omega) (J - (R + i)))
    rw [show R + i + (J - (R + i)) = J by omega] at a
    rw [show J - R = i + (J - (R + i)) by omega, Nat.pow_add, Nat.pow_add] at h
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := J - (R + i)) hw)
    generalize w ^ (J - (R + i)) = x at *
    generalize v ^ (J - (R + i)) = y at *
    calc dfact (R + i) * v ^ i * x = dfact (R + i) * x * v ^ i := by grind
      _ ≤ dfact J * y * v ^ i := a
      _ = dfact J * (v ^ i * y) := by grind
      _ ≤ dfact R * (w ^ i * x) := h
      _ = dfact R * w ^ i * x := by grind
end Lighter.Po
