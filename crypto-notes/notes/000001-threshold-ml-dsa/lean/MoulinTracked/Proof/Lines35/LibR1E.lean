import MoulinTracked.Proof.Lines35.LibR1B
import MoulinTracked.Proof.Lines35.LibR1C

open MeasureTheory Finset Polynomial
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

lemma S1_eq_momVec {n : ℕ} (N : ℕ) (c : Fin n → ℤ) (L : List ℤ) (hL : L.length = n)
    (hc : ∀ x : Fin n, c x = L.getD x 0) (j : ℕ) (hj : j ≤ N) : S1 c j = (momVec N L).getD j 0 := by
  subst hL
  have : c = fun x : Fin L.length => L.get x := funext fun x => by
    rw [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.2]; rfl
  rw [this]
  exact S1_momVec N L j hj

lemma low_get : ∀ x : Fin 94, (Fin.cons 40 lowc : Fin 94 → ℤ) x = lowList.getD x 0 := by decide +kernel

lemma high_get (τ : ℕ) (hτ : τ ≤ 2) :
    ∀ x : Fin 94, (Fin.cons 21 (highc fun x : Fin 93 => weightOf τ x) : Fin 94 → ℤ) x =
      (highList τ).getD x 0 := by
  interval_cases τ <;> decide +kernel

lemma mLow_odd : ∀ i ≤ 12, i % 2 = 1 → mLow.getD i 0 = 0 := by decide

noncomputable def lineC {ι Pt : Type} [Fintype ι] [DecidableEq ι] (G : PLines ι Pt 93) (ρ : ℝ) (a : ι)
    (k : ℕ) : ℝ :=
  ρ ^ k * ((∑ ω : LCoin 93, h k (G.tl a ω / G.σt)) / 2 ^ 95)

lemma He_sum (k : ℕ) (x : ℝ) : He k x = ∑ i ∈ range (k + 1), (hc k i : ℝ) * x ^ i := by
  unfold He
  rw [aeval_eq_sum_range, natDegree_hermite]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_hermite, zsmul_eq_mul]
  unfold hc
  split_ifs <;> push_cast <;> ring

theorem lineC_eq {ι Pt : Type} [Fintype ι] [DecidableEq ι] (G : PLines ι Pt 93) (ρ : ℝ) (a : ι)
    (hlow : G.low = 4) (hh : G.h = 2) (hσ : G.σt = √2575222) {τ : ℕ} (hτ : τ ≤ 2)
    (hw : ∀ x : Fin 93, G.w a x = weightOf τ x) (k : ℕ) (hk : k ≤ 12) :
    lineC G ρ a k = ρ ^ k / √(k ! : ℝ) * (eHeq τ k : ℝ) := by
  have hσ0 : (0 : ℝ) < G.σt := by rw [hσ]; positivity
  have hwf : G.w a = fun x : Fin 93 => weightOf τ x := funext hw
  have hS : ∀ i ≤ 12, (∑ ω : LCoin 93, G.tl a ω ^ i) =
      ((mLow.getD i 0 : ℤ) : ℝ) * (((mH τ).getD i 0 : ℤ) : ℝ) / (2 ^ 93 * 2 ^ i) := fun i hi => by
    rw [tl_pow_sum G a hlow (by rw [hh]; norm_num) i, hh, hwf,
      S1_eq_momVec (n := 94) 12 _ lowList (by rfl) low_get i hi,
      S1_eq_momVec (n := 94) 12 _ (highList τ) (by rfl) (high_get τ hτ) i hi,
      mLow_eq]
    congr 3
    unfold mH
    interval_cases τ <;> simp [mH0_eq, mH1_eq, mH2_eq]
  have lsum : ∀ (n : ℕ) (f : ℕ → ℚ), ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  have hσi : ∀ i, i % 2 = 0 → G.σt ^ i = (2575222 : ℝ) ^ (i / 2) := fun i hi => by
    rw [hσ, show i = 2 * (i / 2) by omega, pow_mul, Real.sq_sqrt (by norm_num)]
    congr 1; omega
  unfold lineC h
  simp only [He_sum]
  unfold eHeq
  rw [lsum]
  push_cast
  rw [show (∑ ω : LCoin 93, (∑ i ∈ range (k + 1), (hc k i : ℝ) * (G.tl a ω / G.σt) ^ i) / √(k ! : ℝ)) /
      2 ^ 95 = (∑ i ∈ range (k + 1), ∑ ω : LCoin 93, (hc k i : ℝ) * (G.tl a ω / G.σt) ^ i) / √(k ! : ℝ) /
      2 ^ 95 by rw [← sum_div, sum_comm]]
  conv_lhs => rw [sum_div, sum_div, mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ 12 := by simp at hi; omega
  have e1 : ∑ ω : LCoin 93, (hc k i : ℝ) * (G.tl a ω / G.σt) ^ i =
      (hc k i : ℝ) / G.σt ^ i * ∑ ω : LCoin 93, G.tl a ω ^ i := by
    rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_; rw [div_pow]; ring
  rw [e1, hS i hik]
  have hk0 : (0 : ℝ) < √(k ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k)
  by_cases hp : i % 2 = 0
  · rw [if_pos hp, hσi i hp]
    unfold Etq
    push_cast
    field_simp
  · rw [if_neg hp, mLow_odd i hik (by omega)]
    simp

end MoulinTracked.Proof.Signs35.R1
