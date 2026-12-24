import Mathlib
/-! # Enclosures in fixed point: powers, Gaussian weights and masses of cells -/
namespace AllLive.Witness
open Finset MeasureTheory
open scoped Nat

/-- Evaluates `x` before it is used. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := match x with | 0 => k 0 | n + 1 => k (n + 1)
theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl
/-- The pair `e` encloses `S x`. -/
def Encl (S : ℕ) (e : ℕ × ℕ) (x : ℝ) : Prop := (e.1 : ℝ) ≤ S * x ∧ S * x ≤ e.2
def mulE (S : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1 / S, a.2 * b.2 / S + 1)
theorem Encl.mul {S : ℕ} (hS : 0 < S) {a b : ℕ × ℕ} {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : Encl S a x) (h' : Encl S b y) :
    Encl S (mulE S a b) (x * y) := by
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ S0]; push_cast
    calc _ ≤ S * x * (S * y) := mul_le_mul h.1 h'.1 (by positivity) (by positivity)
      _ = _ := by ring
  · have : ((a.2 * b.2 : ℕ) : ℝ) < ((a.2 * b.2 / S + 1 : ℕ) : ℝ) * S := by exact_mod_cast Nat.lt_succ_mul_of_div_lt' hS
    have l : S * x * (S * y) ≤ a.2 * b.2 := mul_le_mul h.2 h'.2 (by positivity) (by positivity)
    push_cast at this ⊢
    simp only [mulE]; push_cast; nlinarith
where Nat.lt_succ_mul_of_div_lt' {n S : ℕ} (hS : 0 < S) : n < (n / S + 1) * S := by
        have := Nat.lt_div_mul_add (a := n) hS; nlinarith
def taylor (x : ℚ) (n : ℕ) : ℚ := ∑ m ∈ range n, x ^ m / m !
theorem exp_taylor {x : ℝ} (h : |x| ≤ 1) {n : ℕ} (hn : 0 < n) : |Real.exp x - ∑ m ∈ range n, x ^ m / m !| ≤ |x| ^ n * (2 / n !) := by
  refine (Real.exp_bound h hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith [(by positivity : (0 : ℝ) < (n ! : ℕ))]
/-- An enclosure of `e^x` from `n` terms. -/
def expE' (S : ℕ) (x : ℚ) (n : ℕ) : ℕ × ℕ := let t := taylor x n; let e := |x| ^ n * (2 / n !)
  (⌊S * (t - e)⌋₊, ⌈S * (t + e)⌉₊)
theorem encl_of {S : ℕ} {t e : ℚ} {y : ℝ} (y0 : 0 ≤ y) (h : |y - t| ≤ e) : Encl S (⌊S * (t - e)⌋₊, ⌈S * (t + e)⌉₊) y := by
  obtain ⟨a, b⟩ := abs_le.1 h
  have S0 : (0 : ℝ) ≤ S := by positivity
  constructor
  · rcases le_total 0 ((S : ℚ) * (t - e)) with c | c
    · have := (Rat.cast_le (K := ℝ)).2 (Nat.floor_le c); push_cast at this ⊢; nlinarith
    · rw [Nat.floor_of_nonpos c]; push_cast; positivity
  · have := (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil ((S : ℚ) * (t + e))); push_cast at this ⊢; nlinarith
theorem encl_exp (S : ℕ) {x : ℚ} (h : |x| ≤ 1) {n : ℕ} (hn : 0 < n) : Encl S (expE' S x n) (Real.exp x) :=
  encl_of (Real.exp_pos _).le (by have := exp_taylor (x := x) (by exact_mod_cast h) hn; unfold taylor; push_cast; exact this)
/-- `n` terms of `E, E D, E D² Q, ⋯`, where each step multiplies `E` by `D` and `D` by `Q`. -/
def chain (S : ℕ) (Q : ℕ × ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | n + 1, E, D => force E.1 fun a => force E.2 fun b => force D.1 fun c => force D.2 fun d =>
    (a, b) :: chain S Q n (mulE S (a, b) (c, d)) (mulE S (c, d) Q)
theorem chain_length (S Q n E D) : (chain S Q n E D).length = n := by
  induction n generalizing E D with
  | zero => rfl
  | succ n ih => simp [chain, force_eq, ih]
theorem chain_encl {S : ℕ} (hS : 0 < S) {Q : ℕ × ℕ} {q : ℝ} (hQ : Encl S Q (Real.exp q)) (n : ℕ) {E D : ℕ × ℕ} {e d : ℝ}
    (hE : Encl S E (Real.exp e)) (hD : Encl S D (Real.exp d)) (k : ℕ) (hk : k < n) :
    Encl S ((chain S Q n E D).getD k 0) (Real.exp (e + k * d + k * (k - 1) / 2 * q)) := by
  induction n generalizing E D e d k with
  | zero => omega
  | succ n ih =>
    simp only [chain, force_eq]
    cases k with
    | zero => simpa using hE
    | succ k =>
      have a := hE.mul hS (Real.exp_pos _).le (Real.exp_pos _).le hD
      have b := hD.mul hS (Real.exp_pos _).le (Real.exp_pos _).le hQ
      rw [← Real.exp_add] at a b
      have := ih a b k (by omega)
      rw [List.getD_cons_succ]; convert this using 2; push_cast; ring
/-- Enclosures of `e^(-λ k²)`. -/
def gaussTab (S : ℕ) (lam : ℚ) (t n : ℕ) : List (ℕ × ℕ) := chain S (expE' S (-2 * lam) t) n (S, S) (expE' S (-lam) t)
theorem encl_one (S : ℕ) : Encl S (S, S) (Real.exp 0) := by simp [Encl]
theorem gaussTab_encl {S : ℕ} (hS : 0 < S) {lam : ℚ} (h : |lam| ≤ 1 / 2) {t n k : ℕ} (ht : 0 < t) (hk : k < n) :
    Encl S ((gaussTab S lam t n).getD k 0) (Real.exp (-lam * k ^ 2)) := by
  have := chain_encl hS (encl_exp S (x := -2 * lam) (by rw [abs_mul]; norm_num; linarith) ht) n (encl_one S)
    (encl_exp S (x := -lam) (by rw [abs_neg]; linarith) ht) k hk
  rw [show -(lam : ℝ) * k ^ 2 = 0 + k * ((-lam : ℚ) : ℝ) + k * (k - 1) / 2 * ((-2 * lam : ℚ) : ℝ) by push_cast; ring]; exact this
/-- Enclosures of `e^(a + k d)`. -/
def geoTab (S : ℕ) (a d : ℚ) (t n : ℕ) : List (ℕ × ℕ) := chain S (S, S) n (expE' S a t) (expE' S d t)
theorem geoTab_encl {S : ℕ} (hS : 0 < S) {a d : ℚ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) {t n k : ℕ} (ht : 0 < t) (hk : k < n) :
    Encl S ((geoTab S a d t n).getD k 0) (Real.exp (a + k * d)) := by
  have := chain_encl hS (encl_one S) n (encl_exp S ha ht) (encl_exp S hd ht) k hk
  rwa [mul_zero, add_zero] at this

/-! ## Masses of cells -/
/-- The coefficients of the integral over one cell, as a polynomial in `-2 λ k`. -/
def cellCoef (lam : ℚ) (m : ℕ) : ℚ := ∑ i ∈ range 8, (-lam) ^ i / (m ! * i ! * (m + 2 * i + 1))
def cellErr (lam : ℚ) : ℚ := (3 / 5) ^ 18 * (2 / 18 !) + 2 * (lam ^ 8 * (2 / 8 !))
theorem cell_integral {lam : ℚ} (l0 : 0 ≤ lam) (l1 : lam ≤ 1) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 3 / 5) :
    ∑ m ∈ range 18, (-a) ^ m * (cellCoef lam m : ℝ) - cellErr lam ≤ ∫ τ in (0 : ℝ)..1, Real.exp (-a * τ) * Real.exp (-lam * τ ^ 2) := by
  have ⟨l0', l1'⟩ : (0 : ℝ) ≤ lam ∧ (lam : ℝ) ≤ 1 := ⟨by exact_mod_cast l0, by exact_mod_cast l1⟩
  have e : ∑ m ∈ range 18, (-a) ^ m * (cellCoef lam m : ℝ) - cellErr lam = ∫ τ in (0 : ℝ)..1,
      (∑ m ∈ range 18, ∑ i ∈ range 8, (-a) ^ m * (-lam : ℝ) ^ i / (m ! * i !) * τ ^ (m + 2 * i) - cellErr lam) := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
      intervalIntegral.integral_finsetSum fun m _ => by apply Continuous.intervalIntegrable; fun_prop]
    congr 1
    · refine sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun i _ => by apply Continuous.intervalIntegrable; fun_prop]
      simp only [cellCoef, intervalIntegral.integral_const_mul, integral_pow]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp; field_simp
    · simp
  rw [e]
  refine intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun τ hτ => ?_
  obtain ⟨t0, t1⟩ := hτ
  have t2 : τ ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  have x1 : |-a * τ| ≤ 3 / 5 := by rw [abs_mul, abs_neg, abs_of_nonneg a0, abs_of_nonneg t0]; nlinarith
  have y1 : |-(lam : ℝ) * τ ^ 2| ≤ lam := by rw [abs_mul, abs_neg, abs_of_nonneg l0', abs_of_nonneg (sq_nonneg τ)]; nlinarith
  have hx := (exp_taylor (x1.trans (by norm_num)) (n := 18) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) x1 18) (by positivity))
  have hy := (exp_taylor (y1.trans l1') (n := 8) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) y1 8) (by positivity))
  have p : ∑ m ∈ range 18, ∑ i ∈ range 8, (-a) ^ m * (-lam : ℝ) ^ i / (m ! * i !) * τ ^ (m + 2 * i) =
      (∑ m ∈ range 18, (-a * τ) ^ m / m !) * ∑ i ∈ range 8, (-lam * τ ^ 2) ^ i / i ! := by
    rw [sum_mul_sum]; exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by rw [mul_pow, mul_pow, ← pow_mul, pow_add]; field_simp
  have ex : Real.exp (-a * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have ey : Real.exp (-lam * τ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg τ])
  have small : ((3 / 5 : ℝ)) ^ 18 * (2 / (18 : ℕ)!) ≤ 1 := by norm_num [Nat.factorial]
  rw [p, cellErr]; push_cast
  generalize (∑ m ∈ range 18, (-a * τ) ^ m / (m ! : ℝ)) = A at *
  generalize (∑ i ∈ range 8, (-(lam : ℝ) * τ ^ 2) ^ i / (i ! : ℝ)) = A' at *
  generalize ((3 / 5 : ℝ)) ^ 18 * (2 / (18 : ℕ)!) = e1 at *
  generalize (lam : ℝ) ^ 8 * (2 / (8 : ℕ)!) = e2 at *
  obtain ⟨h1, h2⟩ := abs_le.1 hx; obtain ⟨h3, h4⟩ := abs_le.1 hy
  have := Real.exp_pos (-a * τ); have := Real.exp_pos (-lam * τ ^ 2)
  have e2' : 0 ≤ e2 := (abs_nonneg _).trans hy
  have : A * A' ≤ |A| * e2 + A * Real.exp (-lam * τ ^ 2) := by
    have := abs_mul_le' A (A' - Real.exp (-lam * τ ^ 2)) e2 (abs_le.2 ⟨by linarith, by linarith⟩); linarith
  have : |A| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith
where abs_mul_le' (x y e : ℝ) (h : |y| ≤ e) : x * y ≤ |x| * e :=
        (le_abs_self _).trans ((abs_mul x y).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg x)))
/-- Horner's rule. -/
def horner (x : ℚ) : List ℚ → ℚ := List.foldr (fun b s => b + x * s) 0
theorem horner_range (x : ℚ) (f : ℕ → ℚ) (n : ℕ) : horner x ((List.range n).map f) = ∑ m ∈ range n, x ^ m * f m := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ', horner, List.foldr_cons, ← horner, ih, mul_sum]
    simp only [Function.comp, pow_succ', mul_assoc]; ring
/-- Lower bounds on `S ∫_k^(k+1) e^(-λ t²) dt`, for `k` from `k₀` on. -/
def massFrom (lam : ℚ) (b : List ℚ) (err : ℚ) : ℕ → List (ℕ × ℕ) → List ℕ
  | _, [] => []
  | k, E :: l => force ⌊E.1 * (horner (-(2 * lam * k)) b - err)⌋₊ fun a => a :: massFrom lam b err (k + 1) l
def massTab (S : ℕ) (lam : ℚ) (t n : ℕ) : List ℕ :=
  massFrom lam ((List.range 18).map (cellCoef lam)) (cellErr lam) 0 (gaussTab S lam t n)
theorem massFrom_getD (lam b err k l i) (hi : i < l.length) : (massFrom lam b err k l).getD i 0 =
    ⌊(l.getD i 0).1 * (horner (-(2 * lam * (k + i : ℕ))) b - err)⌋₊ := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons E l ih =>
    simp only [massFrom, force_eq]
    cases i with
    | zero => simp
    | succ i => rw [List.getD_cons_succ, List.getD_cons_succ, ih _ _ (by simpa using hi), show k + 1 + i = k + (i + 1) by omega]
theorem massFrom_length (lam b err k l) : (massFrom lam b err k l).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons E l ih => simp [massFrom, force_eq, ih]
theorem massTab_length (S lam t n) : (massTab S lam t n).length = n := by rw [massTab, massFrom_length, gaussTab, chain_length]
theorem massTab_le {S : ℕ} (hS : 0 < S) {lam : ℚ} (l0 : 0 ≤ lam) {t n k : ℕ} (ht : 0 < t) (hn : 2 * lam * n ≤ 3 / 5) (hk : k < n) :
    ((massTab S lam t n).getD k 0 : ℝ) ≤ S * ∫ x in (k : ℝ)..(k + 1), Real.exp (-lam * x ^ 2) := by
  have kn : (k : ℚ) + 1 ≤ n := by exact_mod_cast hk
  have k0 : (0 : ℚ) ≤ k := by positivity
  have l1 : lam ≤ 1 / 2 := by nlinarith
  have E := gaussTab_encl hS (lam := lam) (abs_le.2 ⟨by linarith, l1⟩) ht hk
  have a1 : (2 * lam * k : ℝ) ≤ 3 / 5 := by
    have : 2 * lam * k ≤ 3 / 5 := by nlinarith
    simpa using (Rat.cast_le (K := ℝ)).2 this
  have l0' : (0 : ℝ) ≤ lam := by exact_mod_cast l0
  have c := cell_integral l0 (by linarith) (a := 2 * lam * k) (by positivity) a1
  have e : ∫ x in (k : ℝ)..(k + 1), Real.exp (-lam * x ^ 2) =
      Real.exp (-lam * k ^ 2) * ∫ τ in (0 : ℝ)..1, Real.exp (-(2 * lam * k) * τ) * Real.exp (-lam * τ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_add_left (fun x => Real.exp (-lam * x ^ 2)) (a := 0) (b := 1) (k : ℝ)
    rw [add_zero] at this; rw [← this]
    congr 1; funext τ; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have i0 : 0 ≤ ∫ τ in (0 : ℝ)..1, Real.exp (-(2 * lam * k) * τ) * Real.exp (-lam * τ ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  rw [massTab, massFrom_getD _ _ _ _ _ _ (by rwa [gaussTab, chain_length]), horner_range, zero_add, e, ← mul_assoc]
  set J : ℚ := ∑ m ∈ range 18, (-(2 * lam * k)) ^ m * cellCoef lam m - cellErr lam
  have cJ : (J : ℝ) ≤ _ := le_trans (le_of_eq (by simp only [J]; push_cast; rfl)) c
  rcases le_total 0 J with z | z
  · have := (Rat.cast_le (K := ℝ)).2 (Nat.floor_le (a := ((gaussTab S lam t n).getD k 0).1 * J) (by positivity))
    push_cast at this
    exact this.trans (mul_le_mul E.1 cJ (by exact_mod_cast z) (by positivity))
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) z)]; push_cast; positivity
end AllLive.Witness
