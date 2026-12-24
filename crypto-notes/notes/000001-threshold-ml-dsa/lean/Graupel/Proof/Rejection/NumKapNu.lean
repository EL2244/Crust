import Graupel.Proof.Rejection.HermAlg
import Graupel.Proof.Rejection.HermOrth
import Graupel.Proof.Rejection.NumSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset Polynomial
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.Num

lemma fact_two_mul (j : ℕ) : (2 * j)! = 2 ^ j * j ! * (2 * j - 1)‼ := by
  cases j with
  | zero => simp
  | succ n =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    have e : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [e, Nat.doubleFactorial_two_mul] at h
    rw [h]; congr 2

lemma coeff_bound (n i : ℕ) (hi : i ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    |((hermite n).coeff i : ℝ)| * R ^ n ≤ n ! * Real.exp (R ^ 2 / 2) * (R ^ i / i !) := by
  rcases Nat.even_or_odd (n + i) with he | ho
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + i := by
      obtain ⟨c, hc⟩ := he
      exact ⟨c - i, by omega⟩
    rw [coeff_hermite_explicit]
    have h1 : ((2 * j + i).choose i * i ! * (2 * j)! : ℕ) = (2 * j + i)! := by
      have := Nat.choose_mul_factorial_mul_factorial (n := 2 * j + i) (k := i) (by omega)
      simpa using this
    rw [fact_two_mul] at h1
    have h2 : (((2 * j + i)! : ℕ) : ℝ)
        = ((2 * j + i).choose i : ℝ) * i ! * (2 ^ j * j ! * ((2 * j - 1)‼ : ℕ)) := by
      rw [← h1]; push_cast; ring
    have h3 := Real.pow_div_factorial_le_exp (x := R ^ 2 / 2) (by positivity) j
    have hi0 : (0 : ℝ) < i ! := by positivity
    have hj0 : (0 : ℝ) < j ! := by positivity
    have ha : |(((-1) ^ j * ((2 * j - 1)‼ : ℕ) * ((2 * j + i).choose i : ℕ) : ℤ) : ℝ)|
        = ((2 * j - 1)‼ : ℕ) * ((2 * j + i).choose i : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
    rw [ha, h2]
    have e : (((2 * j - 1)‼ : ℕ) : ℝ) * ((2 * j + i).choose i : ℝ) * R ^ (2 * j + i)
        = ((2 * j + i).choose i : ℝ) * i ! * (2 ^ j * j ! * ((2 * j - 1)‼ : ℕ))
          * ((R ^ 2 / 2) ^ j / j !) * (R ^ i / i !) := by
      rw [div_pow, ← pow_mul, pow_add]; field_simp
    rw [e]
    gcongr
  · rw [coeff_hermite_of_odd_add ho]; simp; positivity

lemma He_bound (n : ℕ) (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    |He' n x| * R ^ n ≤ n ! * Real.exp (R ^ 2 / 2) * Real.exp (R * |x|) := by
  unfold He'
  rw [aeval_eq_sum_range, natDegree_hermite]
  calc |∑ i ∈ range (n + 1), (hermite n).coeff i • x ^ i| * R ^ n
      ≤ (∑ i ∈ range (n + 1), |((hermite n).coeff i : ℝ)| * |x| ^ i) * R ^ n := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        rw [zsmul_eq_mul, abs_mul, abs_pow]
    _ = ∑ i ∈ range (n + 1), (|((hermite n).coeff i : ℝ)| * R ^ n) * |x| ^ i := by
        rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ range (n + 1), (n ! * Real.exp (R ^ 2 / 2) * (R ^ i / i !)) * |x| ^ i := by
        refine sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_right
          (coeff_bound n i (by simpa [Nat.lt_succ_iff] using hi) hR) (by positivity)
    _ = n ! * Real.exp (R ^ 2 / 2) * ∑ i ∈ range (n + 1), (R * |x|) ^ i / i ! := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    _ ≤ _ := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _

lemma int_exp (t : ℝ) : ∫ x, Real.exp (t * x) ∂gaussian₁ = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

lemma exp_abs_le (t x : ℝ) : Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp (-t * x) := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-t * x)]
  · have : t * -x = -t * x := by ring
    rw [this]; linarith [Real.exp_pos (t * x)]

lemma nrm_sq_le {p : ℕ} (hp : 0 < p) {g : ℝ → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (h : ∫ x, |g x| ^ p ∂gaussian₁ ≤ √ν ^ p) : nrm gaussian₁ p g ^ 2 ≤ ν := by
  have hI : 0 ≤ ∫ x, |g x| ^ p ∂gaussian₁ := integral_nonneg fun x => by positivity
  have h1 : nrm gaussian₁ p g ≤ √ν := by
    unfold nrm
    simp_rw [Real.rpow_natCast]
    calc (∫ x, |g x| ^ p ∂gaussian₁) ^ (1 / (p : ℝ)) ≤ (√ν ^ p) ^ (1 / (p : ℝ)) := by gcongr
      _ = √ν := by rw [one_div, Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) hp.ne']
  have h0 : 0 ≤ nrm gaussian₁ p g := by
    unfold nrm
    exact Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
  calc nrm gaussian₁ p g ^ 2 ≤ √ν ^ 2 := by gcongr
    _ = ν := Real.sq_sqrt hν

theorem nrm_h_le (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    nrm gaussian₁ p (LawG.h' k) ^ 2 ≤ 2 * (k ! : ℝ) * (27183 / 10000 * (p + 1) / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set R : ℝ := √(k / (p + 1)) with hRdef
  have hR2 : R ^ 2 = k / (p + 1) := Real.sq_sqrt (by positivity)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hf : (0 : ℝ) < k ! := by positivity
  have hs : (0 : ℝ) < √(k ! : ℝ) := Real.sqrt_pos.2 hf
  set C : ℝ := √(k ! : ℝ) * Real.exp (R ^ 2 / 2) / R ^ k with hC
  have hC0 : 0 < C := by positivity
  have hpt : ∀ x, |LawG.h' k x| ≤ C * Real.exp (R * |x|) := by
    intro x
    have h1 := He_bound k x hR.le
    have e : (k ! : ℝ) = √(k ! : ℝ) * √(k ! : ℝ) := (Real.mul_self_sqrt hf.le).symm
    unfold LawG.h'
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, hC]
    have hRk : 0 < R ^ k := by positivity
    rw [← le_div_iff₀ hRk] at h1
    refine h1.trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    nth_rewrite 1 [e]; ring
  have hint : ∫ x, |LawG.h' k x| ^ p ∂gaussian₁ ≤ C ^ p * (2 * Real.exp ((p * R) ^ 2 / 2)) := by
    have hi1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (p * R)
    have hi2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(p * R))
    calc ∫ x, |LawG.h' k x| ^ p ∂gaussian₁
        ≤ ∫ x, C ^ p * (Real.exp (p * R * x) + Real.exp (-(p * R) * x)) ∂gaussian₁ := by
          refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
            ((hi1.add hi2).const_mul _) (.of_forall fun x => ?_)
          calc |LawG.h' k x| ^ p ≤ (C * Real.exp (R * |x|)) ^ p := by gcongr; exact hpt x
            _ = C ^ p * Real.exp (p * R * |x|) := by
                rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
            _ ≤ C ^ p * (Real.exp (p * R * x) + Real.exp (-(p * R) * x)) :=
                mul_le_mul_of_nonneg_left (exp_abs_le _ _) (by positivity)
      _ = C ^ p * (2 * Real.exp ((p * R) ^ 2 / 2)) := by
          rw [integral_const_mul, integral_add hi1 hi2, int_exp, int_exp, neg_sq]; ring
  set B : ℝ := √2 * (C * Real.exp (p * R ^ 2 / 2)) with hB
  have hB0 : 0 ≤ B := by positivity
  have h2 : (2 : ℝ) ≤ √2 ^ p := by
    have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    calc (2 : ℝ) = √2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ √2 ^ p := pow_le_pow_right₀ h1 hp
  have hBp : C ^ p * (2 * Real.exp ((p * R) ^ 2 / 2)) ≤ B ^ p := by
    rw [hB, mul_pow (√2), mul_pow C, ← Real.exp_nat_mul]
    have e : (p : ℝ) * (p * R ^ 2 / 2) = (p * R) ^ 2 / 2 := by ring
    rw [e]
    have : 0 ≤ C ^ p * Real.exp ((p * R) ^ 2 / 2) := by positivity
    nlinarith
  have hn : nrm gaussian₁ p (LawG.h' k) ^ 2 ≤ B ^ 2 :=
    nrm_sq_le (by omega) (by positivity) (by rw [Real.sqrt_sq hB0]; exact hint.trans hBp)
  refine hn.trans ?_
  have hB2 : B ^ 2 = 2 * (k ! : ℝ) * (Real.exp 1 * (p + 1) / k) ^ k := by
    have e1 : Real.exp (R ^ 2 / 2) ^ 2 * Real.exp (p * R ^ 2 / 2) ^ 2 = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hR2]
      congr 1; push_cast; field_simp; ring
    have e2 : (R ^ k) ^ 2 = (k / (p + 1)) ^ k := by rw [← pow_mul, mul_comm, pow_mul, hR2]
    rw [hB, hC, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hf.le, e2,
      div_pow, div_pow, mul_pow, ← e1]
    field_simp
  rw [hB2]
  have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  gcongr

def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, u => a + u * ev l u

def ladd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: ladd l m

lemma ev_ladd (l m : List ℤ) (u : ℝ) : ev (ladd l m) u = ev l u + ev m u := by
  induction l generalizing m with
  | nil => simp [ladd, ev]
  | cons a l ih =>
    cases m with
    | nil => simp [ladd, ev]
    | cons b m => simp only [ladd, ev, ih]; push_cast; ring

lemma ev_map (c : ℤ) (l : List ℤ) (u : ℝ) : ev (l.map (c * ·)) u = c * ev l u := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp only [List.map_cons, ev, ih]; push_cast; ring

def stp (l : List ℤ) : List ℤ := ladd (l.map (3 * ·)) (0 :: ladd (l.map (-6 * ·)) (0 :: l))

lemma ev_stp (l : List ℤ) (u : ℝ) : ev (stp l) u = (u ^ 2 - 6 * u + 3) * ev l u := by
  simp only [stp, ev_ladd, ev, ev_map]; push_cast; ring

def pw : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => stp (pw n)

lemma ev_pw (n : ℕ) (u : ℝ) : ev (pw n) u = (u ^ 2 - 6 * u + 3) ^ n := by
  induction n with
  | zero => simp [pw, ev]
  | succ n ih => rw [pw, ev_stp, ih]; ring

def Eu : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: l, k => a * ((2 * k - 1)‼ : ℕ) + Eu l (k + 1)

lemma int_ev (l : List ℤ) (k : ℕ) : Integrable (fun x => x ^ (2 * k) * ev l (x ^ 2)) gaussian₁ ∧
    ∫ x, x ^ (2 * k) * ev l (x ^ 2) ∂gaussian₁ = Eu l k := by
  induction l generalizing k with
  | nil => simp [ev, Eu]
  | cons a l ih =>
    have hi : Integrable (fun x : ℝ => x ^ (2 * k)) gaussian₁ := by
      simpa using integrable_poly (X ^ (2 * k))
    have e : (fun x : ℝ => x ^ (2 * k) * ev (a :: l) (x ^ 2))
        = fun x => (a : ℝ) * x ^ (2 * k) + x ^ (2 * (k + 1)) * ev l (x ^ 2) := by
      funext x; simp only [ev]; ring
    rw [e]
    refine ⟨(hi.const_mul _).add (ih (k + 1)).1, ?_⟩
    rw [integral_add (hi.const_mul _) (ih (k + 1)).1, integral_const_mul, (ih (k + 1)).2,
      (herm_moments k).1, Eu]
    push_cast; ring

lemma He_four (x : ℝ) : He' 4 x = (x ^ 2) ^ 2 - 6 * x ^ 2 + 3 := by
  rw [He_succ_succ' 2, He_succ_succ' 1, He_succ_succ' 0, He_one', He_zero']; push_cast; ring

lemma nrm_h4 (q N : ℕ) (hq : 0 < q) (hc : Eu (pw (2 * q)) 0 ≤ (24 * N : ℤ) ^ q) :
    nrm gaussian₁ ((2 * q : ℕ) : ℝ) (LawG.h' 4) ^ 2 ≤ N := by
  refine nrm_sq_le (by omega) (by positivity) ?_
  have e : ∀ x, |LawG.h' 4 x| ^ (2 * q) = (24 ^ q : ℝ)⁻¹ * (x ^ (2 * 0) * ev (pw (2 * q)) (x ^ 2)) := by
    intro x
    have h24 : ((4 ! : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [ev_pw, ← He_four, pow_mul, sq_abs, LawG.h', div_pow, h24, Real.sq_sqrt (by norm_num), div_pow,
      ← pow_mul]
    simp [div_eq_inv_mul]
  simp_rw [e]
  rw [integral_const_mul, (int_ev _ 0).2, pow_mul, Real.sq_sqrt (by positivity),
    inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact_mod_cast hc

lemma nuOK_of (p : ℕ) (hp : 2 ≤ p) (h2 : nrm gaussian₁ p (LawG.h' 4) ^ 2 ≤ (nu2 p 2 : ℝ)) : NuOK p := by
  intro m hm
  by_cases h' : m = 2
  · subst h'; exact h2
  · have := nrm_h_le p (2 * m) hp (by omega)
    unfold nu2
    rw [if_neg h']
    push_cast at this ⊢
    exact this

theorem nuOK_all : NuOK 6 ∧ NuOK 12 ∧ NuOK 30 := by
  refine ⟨nuOK_of 6 (by norm_num) ?_, nuOK_of 12 (by norm_num) ?_, nuOK_of 30 (by norm_num) ?_⟩
  · simpa [nu2] using nrm_h4 3 165 (by norm_num) (by decide +kernel)
  · simpa [nu2] using nrm_h4 6 3306 (by norm_num) (by decide +kernel)
  · simpa [nu2] using nrm_h4 15 146281 (by norm_num) (by decide +kernel)

end Mldsa.LawG.Num
