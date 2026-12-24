import QuantumEngine.CutWithoutUndoing
import QuantumRewinding.TestCalls
import QuantumRewinding.CollapsingGames
/-! Parameters with the chosen values, their bounds, and centred powers of Rot. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
section scalar
open Real
theorem inv_arsinh {x : ℝ} (x0 : 0 < x) : 1 / arsinh x ≤ 1 / x + x / 4 := by
  have w2 := sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have w1 : 1 ≤ √(1 + x ^ 2) := one_le_sqrt.2 (by nlinarith)
  have b := le_log_one_add_of_nonneg (x := x + √(1 + x ^ 2) - 1) (by linarith)
  rw [add_sub_cancel, ← arsinh] at b
  generalize √(1 + x ^ 2) = w at *
  refine (one_div_le_one_div_of_le (div_pos (by linarith) (by linarith)) b).trans ?_
  rw [one_div_div, div_add_div _ _ x0.ne' four_ne_zero, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ x + w - 1 by linarith) (sq_nonneg (w - 1))]
/-- Test uses the powers 0, …, n − 1 of Rot. -/
theorem tpar_calls {τ : ℝ} (hτ : 0 < τ) : ((tpar τ).2 : ℝ) - 1 < 2.5 / arsinh √τ := by
  have t := tpar_spec hτ
  have mn : ∀ m < (tpar τ).2, exp (-5) < (tpar τ).1 ^ m := fun m hm => by
    rw [tpar, dif_pos hτ] at hm t ⊢
    exact not_le.1 fun c => Nat.find_min (test_param hτ).choose_spec hm ⟨t.pos, t.lt, t.eq, c⟩
  generalize (tpar τ).1 = μ at *
  generalize (tpar τ).2 = n at *
  have a0 : 0 < arsinh √τ := arsinh_pos_iff.2 (sqrt_pos.2 hτ)
  have l0 := log_neg t.pos t.lt
  have e : arsinh √τ = -log μ / 2 := by
    rw [← arsinh_sinh (-log μ / 2)]; congr 1
    rw [sqrt_eq_iff_eq_sq hτ.le (sinh_nonneg_iff.2 (by linarith))]
    have c := cosh_two_mul (-log μ / 2)
    rw [cosh_sq, show 2 * (-log μ / 2) = -log μ by ring, cosh_neg, cosh_log t.pos] at c
    have := t.eq
    have i := mul_inv_cancel₀ t.pos.ne'
    refine mul_left_cancel₀ t.pos.ne' ?_
    linear_combination (-1 / 4) * this + μ / 2 * c - 1 / 4 * i
  rcases n with _ | m
  · have : 0 < 2.5 / arsinh √τ := by positivity
    simp only [Nat.cast_zero]; linarith
  have l := log_lt_log (exp_pos _) (mn m m.lt_succ_self)
  rw [log_exp, log_pow] at l
  rw [Nat.cast_succ, add_sub_cancel_right, lt_div_iff₀ a0, e]; linarith
theorem tpar_sq {x : ℝ} (x0 : 0 < x) : ((tpar (x ^ 2)).2 : ℝ) - 1 < 2.5 * (1 / x + x / 4) := by
  have := tpar_calls (show 0 < x ^ 2 by positivity)
  rw [sqrt_sq x0.le, div_eq_mul_one_div] at this
  linarith [inv_arsinh x0]
/-- Centred at n/2, no power exceeds ⌈1.25/arsinh √τ_min⌉ = K₀ − 2. -/
theorem tpar_half {τ τ0 : ℝ} (h0 : 0 < τ0) (h : τ0 ≤ τ) : (tpar τ).2 / 2 ≤ ⌈1.25 / arsinh √τ0⌉₊ := by
  have a := tpar_calls (h0.trans_le h)
  have a0 : 0 < arsinh √τ0 := arsinh_pos_iff.2 (sqrt_pos.2 h0)
  have b : 2.5 / arsinh √τ ≤ 2.5 / arsinh √τ0 := by gcongr
  have c := Nat.le_ceil (1.25 / arsinh √τ0)
  have : ((tpar τ).2 : ℝ) < 2 * ⌈1.25 / arsinh √τ0⌉₊ + 1 := by
    rw [show 2.5 / arsinh √τ0 = 2 * (1.25 / arsinh √τ0) by ring] at b; linarith
  have : (tpar τ).2 < 2 * ⌈1.25 / arsinh √τ0⌉₊ + 1 := by exact_mod_cast this
  omega
theorem fill_choice {ν ζ N N' : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (N1 : 1 ≤ N') (NN : N' ≤ N) {J n C : ℕ}
    (hJ : J = ⌈logb (5 / 4) (2 * N' / ζ)⌉₊) (hn : ⌈28 * π * (ν + 2) * J * N / ζ⌉₊ ≤ n) (hC : C = ⌈logb (4 / 3) (6 * J / ζ)⌉₊) :
    FillPar ν ζ N N' J n C ∧ ((tpar ((ζ / (4 * J * N) / 7 / (ν + 3)) ^ 2)).2 : ℝ) - 1 < 70 * (ν + 3) * J * N / ζ + 0.01 := by
  have a : 1 < 2 * N' / ζ := by rw [lt_div_iff₀ ζ0]; linarith
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ ▸ Nat.ceil_pos.2 (logb_pos (by norm_num) a)
  have N0 : 1 ≤ N := by linarith
  have p := pi_gt_three
  rw [Nat.ceil_le, div_le_iff₀ ζ0] at hn
  have b : 28 * 3 * 2 * 1 * 1 ≤ 28 * π * (ν + 2) * J * N := by gcongr; linarith
  have n2 : (2 : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨⟨hν, ζ0, ζ1, N1, NN, ?_, ?_, by exact_mod_cast n2, ?_⟩, (tpar_sq (by positivity)).trans_le ?_⟩
  · rw [← rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) (by linarith), hJ]; exact Nat.le_ceil _
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  · have := Nat.le_ceil (logb (4 / 3) (6 * J / ζ))
    rw [← hC, logb_le_iff_le_rpow (by norm_num) (by positivity), rpow_natCast] at this
    rw [← inv_div 4 3, ← inv_div (6 * J : ℝ), inv_pow]
    exact inv_anti₀ (by positivity) this
  · have : ζ / (4 * J * N) / 7 / (ν + 3) ≤ 1 / (4 * 1 * 1) / 7 / 3 := by gcongr; linarith
    have e : 1 / (ζ / (4 * J * N) / 7 / (ν + 3)) = 28 * ((ν + 3) * J * N / ζ) := by field_simp; ring
    rw [e, show 70 * (ν + 3) * J * N / ζ = 70 * ((ν + 3) * J * N / ζ) by ring]; linarith
theorem amp_choice {y : ℝ} (y0 : 0 < y) (m : ℕ) : (4 * m ^ 2 - 1) / (3 * y) ≤ 1 / 4 ↔ m ≤ √(3 * y + 4) / 4 := by
  rw [le_div_iff₀ four_pos, le_div_iff₀ four_pos, le_sqrt (by positivity) (by positivity), div_mul_eq_mul_div,
    div_le_one (by positivity)]
  constructor <;> intro h <;> linarith
theorem angles {ν e1 e2 : ℝ} (e0 : 0 < e1) (e12 : e1 < e2) (eν : e2 ≤ ν) : ∃ θ1 θ2, 0 ≤ θ1 ∧ θ1 < θ2 ∧ θ2 ≤ π / 2 ∧
    ν * sin θ1 ^ 2 = e1 ∧ ν * sin θ2 ^ 2 = e2 ∧ √e2 - √e1 ≤ (θ2 - θ1) * √ν := by
  have ν0 : 0 < ν := by linarith
  have p := Real.pi_pos
  obtain ⟨θ1, a0, a1, ea⟩ := exists_angle (σ := e1 / ν) (by positivity) ((div_le_one ν0).2 (by linarith))
  obtain ⟨θ2, b0, b1, eb⟩ := exists_angle (σ := e2 / ν) (div_nonneg (by linarith) ν0.le) ((div_le_one ν0).2 eν)
  have sν := Real.sqrt_pos.2 ν0
  have sa : √e1 = Real.sin θ1 * √ν := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith)), ← ea, Real.sqrt_div e0.le]; field_simp
  have sb : √e2 = Real.sin θ2 * √ν := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)), ← eb, Real.sqrt_div (by linarith)]; field_simp
  have se : 0 < √e2 - √e1 := sub_pos.2 (Real.sqrt_lt_sqrt e0.le e12)
  have t12 : θ1 ≤ θ2 := angle_le a0 a1 b0 b1 (by rw [← ea, ← eb]; gcongr)
  have gap : √e2 - √e1 ≤ (θ2 - θ1) * √ν := by
    rw [sa, sb, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((Real.abs_sin_sub_sin_le _ _).trans_eq ?_)) sν.le
    exact abs_of_nonneg (by linarith)
  have d0 : 0 < θ2 - θ1 := (mul_pos_iff_of_pos_right sν).1 (se.trans_le gap)
  exact ⟨θ1, θ2, a0, sub_pos.1 d0, b1, by rw [← ea, mul_div_cancel₀ _ ν0.ne'], by rw [← eb, mul_div_cancel₀ _ ν0.ne'], gap⟩
set_option maxHeartbeats 800000 in
/-- The Fill with the chosen values, and its counts.  n lies between π√ν/η and (1 + 2⁻⁹)(π√ν/η + 1). -/
theorem up_choice {ν ℓ t ζ ζ1 : ℝ} (hν : 2 ^ 40 ≤ ν) (hℓ : 200 ≤ ℓ) (ζ0 : 0 < ζ) (ζ2 : ζ ≤ 1) (z0 : 0 < ζ1) (zt : ζ1 < t)
    {P : UP} (pν : P.ν = ν) (pe : P.e0 = 1 / 2 ^ 10) (pℓ : P.ℓ = ℓ) (pJ : P.J = ⌈logb 1.63 (t / ζ1)⌉₊)
    (pμ : P.μ0 = (1.63 ^ P.J)⁻¹) (pη : P.η = ζ / (2.25 * P.J * ℓ)) (small : 1000 * P.η ≤ P.μ0)
    (n0 : π * √ν / P.η ≤ P.n) (n1 : P.n ≤ (1 + 1 / 2 ^ 9) * (π * √ν / P.η + 1)) (pn : P.n' = ⌈32 * √ν⌉₊) (pR : P.R = 100) :
    P.Hyp ∧ P.μ0 * t + P.J * (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R) ≤ ζ1 + ζ + P.J / 2 ^ 40 ∧
    P.R * (P.n' + 1) ≤ 2 ^ 12 * √ν ∧ P.J * (P.n / 2) ≤ 3.55 * P.J ^ 2 * ℓ / ζ * √ν ∧
    ((tpar ((0.894 * P.η / (2 * √ν + 7)) ^ 2)).2 : ℝ) - 1 < (5.6 * √ν + 20) / P.η ∧
    (5.6 * √ν + 20) / P.η ≤ 12.7 * P.J * ℓ / ζ * √ν := by
  have a : 1 < t / ζ1 := (one_lt_div z0).2 zt
  have J1 : (1 : ℝ) ≤ P.J := by exact_mod_cast pJ ▸ Nat.ceil_pos.2 (logb_pos (by norm_num) a)
  have s : 2 ^ 20 ≤ √ν := le_sqrt_of_sq_le (by linarith)
  have s2 := sq_sqrt (show 0 ≤ ν by linarith)
  have η0 : 0 < P.η := by rw [pη]; positivity
  have e : P.η * (2.25 * P.J * ℓ) = ζ := by rw [pη]; field_simp
  have Jℓ : 200 ≤ P.J * ℓ := by nlinarith
  have η1 : P.η ≤ 1 / 450 := by nlinarith
  have ie : 1 / P.η = 2.25 * (P.J * ℓ / ζ) := by rw [pη]; field_simp
  have i0 : 450 ≤ 1 / P.η := by rw [le_div_iff₀ η0]; linarith
  have p := pi_gt_three
  have p' := pi_lt_d4
  have c := Nat.le_ceil (32 * √ν)
  have c' := Nat.ceil_lt_add_one (show 0 ≤ 32 * √ν by positivity)
  rw [← pn] at c c'
  have n2 : (2 : ℝ) ≤ P.n := le_trans (by rw [le_div_iff₀ η0]; nlinarith) n0
  have r : (3 / 4 : ℝ) ^ P.R ≤ 1 / 2 ^ 40 := by rw [pR]; norm_num
  refine ⟨⟨⟨by linarith, by exact_mod_cast n2, ?_, by linarith, by rw [pν, pe]; nlinarith⟩, η0, by linarith, ?_, small,
    by linarith, by rw [pμ, mul_inv_cancel₀ (by positivity)]⟩, ?_, by rw [pR]; push_cast; linarith, ?_,
    (tpar_sq (by positivity)).trans_le ?_, ?_⟩
  · rw [pν, div_le_iff₀ (by linarith), ← div_le_iff₀' η0]; exact n0
  · rw [pℓ]; nlinarith [mul_le_mul_of_nonneg_left J1 (show 0 ≤ P.η * ℓ by positivity)]
  · have := Nat.le_ceil (logb 1.63 (t / ζ1))
    rw [← pJ, logb_le_iff_le_rpow (by norm_num) (by positivity), rpow_natCast, div_le_iff₀ z0,
      ← inv_mul_le_iff₀ (by positivity), ← pμ] at this
    rw [pℓ]; nlinarith [mul_le_mul_of_nonneg_left r (show (0 : ℝ) ≤ P.J by linarith)]
  · rw [show 3.55 * P.J ^ 2 * ℓ / ζ * √ν = P.J * (3.55 * (P.J * ℓ / ζ * √ν)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_eq_mul_one_div (π * _), ie] at n1
    rw [ie] at i0
    have y : 200 * 2 ^ 20 ≤ P.J * ℓ / ζ * √ν := mul_le_mul (by linarith) s (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_right p'.le (show 0 ≤ P.J * ℓ / ζ * √ν by linarith)]
  · have : 0.894 * P.η / (2 * √ν + 7) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [show 1 / (0.894 * P.η / (2 * √ν + 7)) = (2 * √ν + 7) * (1 / P.η) * (500 / 447) by field_simp; norm_num,
      div_eq_mul_one_div (5.6 * _ + _)]
    generalize 0.894 * P.η / (2 * √ν + 7) = x at *
    linarith [mul_nonneg (sqrt_nonneg ν) (show 0 ≤ 1 / P.η by linarith)]
  · rw [div_eq_mul_one_div, ie, show 12.7 * P.J * ℓ / ζ * √ν = 12.7 * √ν * (P.J * ℓ / ζ) by ring]
    linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ P.J * ℓ / ζ by positivity), show 0 ≤ P.J * ℓ / ζ by positivity]
/-- The Dephase of the entry, with the chosen values. -/
theorem eu_choice {P : UP} (h : P.Hyp) {e e2 lam δ : ℝ} (z : 0 ≤ P.e0) (e0 : 0 < e) (l0 : 0 < lam) (e12 : e + P.e0 < e2)
    (eν : e2 ≤ P.ν) (δ0 : 0 < δ) (δ1 : δ ≤ 1) {m : ℕ} (m0 : 0 < m) (C : ℕ) :
    ∃ Q : EU, Q.Hyp P ∧ Q.e = e ∧ Q.e2 = e2 ∧ Q.lam = lam ∧ Q.δ = δ ∧ Q.m = m ∧ Q.C = C ∧ Q.η = 1 / 2 ^ 11 ∧
      16 ∣ Q.N ∧ 16 * ((Q.N + Q.N1) / 2) = 9 * Q.N ∧ Q.n = 9 * (Q.N / 8 + 1) ∧
      Q.N ≤ 16 + √P.ν * log (36 / δ) / (√e2 - √(e + P.e0)) ∧ Q.nD / 2 ≤ 2 ^ 12 * √P.ν := by
  obtain ⟨θ1, θ2, a0, a1, a2, b1, b2, gap⟩ := angles (show 0 < e + P.e0 by linarith) e12 eν
  have d0 := sub_pos.2 a1
  have s : 1 ≤ √P.ν := one_le_sqrt.2 (by linarith [h.deph.ν2])
  have L : 0 ≤ log (36 / δ) := log_nonneg (by rw [le_div_iff₀ δ0]; linarith)
  have c := Nat.le_ceil (log (36 / δ) / (θ2 - θ1) / 16)
  have c' := Nat.ceil_lt_add_one (show 0 ≤ log (36 / δ) / (θ2 - θ1) / 16 by positivity)
  generalize ⌈log (36 / δ) / (θ2 - θ1) / 16⌉₊ = k at c c'
  have p := pi_gt_three
  have p' := pi_lt_d2
  have n := Nat.le_ceil (π * √P.ν * 2 ^ 11)
  have n' := Nat.ceil_lt_add_one (show 0 ≤ π * √P.ν * 2 ^ 11 by positivity)
  generalize ⌈π * √P.ν * 2 ^ 11⌉₊ = nD at n n'
  have n2 : (2 : ℝ) ≤ nD := by nlinarith
  refine ⟨⟨e, e2, lam, θ1, θ2, δ, 1 / 2 ^ 11, 16 * k, 2 * k, 9 * (16 * k / 8 + 1), m, C, nD⟩,
    ⟨e0, l0, a0, a1.le, a2, b1.ge, b2.le, by simp only; omega, by simp only; omega, by simp only; omega, ?_, δ1, m0,
      h.deph.ν2, by exact_mod_cast n2, ?_, by norm_num, h.deph.back⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, dvd_mul_right _ _,
    by simp only; omega, rfl, ?_, by simp only; nlinarith⟩
  · simp only
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ d0, log_le_iff_le_exp (by positivity), div_le_iff₀ δ0] at c
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀' (exp_pos _)]
    push_cast; rwa [mul_comm (16 : ℝ)]
  · simp only
    rw [div_le_iff₀ (by linarith)]; linarith
  · have se : 0 < √e2 - √(e + P.e0) := sub_pos.2 (sqrt_lt_sqrt (by linarith) e12)
    have : log (36 / δ) / (θ2 - θ1) ≤ √P.ν * log (36 / δ) / (√e2 - √(e + P.e0)) := by
      rw [div_le_div_iff₀ d0 se]; nlinarith [mul_le_mul_of_nonneg_left gap L]
    push_cast; linarith
end scalar

section centre
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F}
theorem conj_pow {A B : F →ₗ[ℂ] F} (a : A * A = 1) (j : ℕ) : (A * B * A) ^ j = A * B ^ j * A := by
  induction j with
  | zero => simp [a]
  | succ j ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]; rw [← mul_assoc A A, a, one_mul]
theorem refl_sq {P : F →ₗ[ℂ] F} (h : Proj P) : (1 - 2 * P) * (1 - 2 * P) = 1 := by
  have := h.idem
  simp only [two_mul, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, this]; abel
/-- Rot^(−j) = R Rot^j R for either reflection. -/
theorem rot_inv (hι : PIso ι) (hY : Proj Y) (j : ℕ) :
    ((Rot ι Y)†) ^ j = (2 * (ι ∘ₗ ι†) - 1) * Rot ι Y ^ j * (2 * (ι ∘ₗ ι†) - 1) ∧
    ((Rot ι Y)†) ^ j = (1 - 2 * Y) * Rot ι Y ^ j * (1 - 2 * Y) := by
  have a : (2 * (ι ∘ₗ ι†) - 1) * (2 * (ι ∘ₗ ι†) - 1) = 1 := by rw [← neg_sub, neg_mul_neg]; exact refl_sq hι.tgt
  have b := refl_sq hY
  have e : (Rot ι Y)† = (1 - 2 * Y) * (2 * (ι ∘ₗ ι†) - 1) := by
    rw [← mul_one ((Rot ι Y)†), ← one_mul (_ * (_ - 1)), ← (rot_uni hι hY).left, mul_assoc, (rot_uni hι hY).left]
    congr 1
    rw [Rot, mul_assoc, ← mul_assoc (1 - 2 * Y), b, one_mul, a]
  rw [← conj_pow a, ← conj_pow b, e, Rot, ← mul_assoc, a, one_mul, mul_assoc, mul_assoc, b, mul_one]
  exact ⟨rfl, rfl⟩
theorem centred {R : F →ₗ[ℂ] F} (u : Uni R) (k j : ℕ) : (R†) ^ k * R ^ j = if k ≤ j then R ^ (j - k) else (R†) ^ (k - j) := by
  have c : ∀ k, (R†) ^ k * R ^ k = 1 := fun k => by
    rw [← (show Commute (R†) R from u.left.trans u.right.symm).mul_pow, u.left, one_pow]
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, c, one_mul, Nat.add_sub_cancel_left]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 h).le
    rw [Nat.add_sub_cancel_left, add_comm, pow_add, mul_assoc, c, mul_one]
theorem test_centre {U : F →ₗ[ℂ] F} (u : Uni U) (μ : ℝ) (n : ℕ) :
    ι† ∘ₗ ((U * testK (Rot ι Y) μ n)† * (U * testK (Rot ι Y) μ n)) ∘ₗ ι = test ι Y μ n :=
  eq_of_ev (Pos.conj ι (pos_gram' _)).sym test_pos.sym fun x => by
    rw [ev_test, ev_conj]; exact (ev_gram' _ _).trans (u.norm _)
theorem cut_centre {U : F →ₗ[ℂ] F} (u : Uni U) (w : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    (amp U ∘ₗ pe ι Y w n)† ∘ₗ flag θ n ∘ₗ (amp U ∘ₗ pe ι Y w n) = (pe ι Y w n)† ∘ₗ flag θ n ∘ₗ pe ι Y w n :=
  eq_of_ev ((flag_proj _ _).pos.conj _).sym ((flag_proj _ _).pos.conj _).sym fun x => by
    rw [ev_conj, ev_conj, flag, ev_blk, ev_blk]
    refine sum_congr rfl fun g _ => ?_
    split_ifs
    · rw [ev_one, ev_one]; exact u.norm _
    · simp
/-- Plane coordinates after Rot^(−k). -/
def bk (σ : ℝ) (k : ℕ) (x : ℂ × ℂ) : ℂ × ℂ := ((rotC σ (x.1, -x.2) k).1, -(rotC σ (x.1, -x.2) k).2)
theorem pln_bk (θ : ℝ) (k : ℕ) (x : ℂ × ℂ) : pln (Real.sin θ ^ 2) (bk (Real.sin θ ^ 2) k x) = pln (Real.sin θ ^ 2) x := by
  have f : ∀ x : ℂ × ℂ, pln (Real.sin θ ^ 2) (x.1, -x.2) = pln (Real.sin θ ^ 2) x := fun x => by simp only [pln, norm_neg]
  have a := al_rot (-θ) (x.1, -x.2) k
  rw [Real.sin_neg, neg_sq] at a
  rw [bk, f, ← f x, pln_al, pln_al, al_rot, a]
  simp only [norm_mul, norm_pow, cis_norm, one_pow, one_mul]
/-- Dephase with the powers −k, …, n − 1 − k. -/
def dephaseC (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (k n C : ℕ) : Prog E E ℝ :=
  (Prog.meas (fun g : Fin n => Real.sin (Real.pi * (g : ℕ) / n) ^ 2)
    fun g => (((Rot ι Y)†) ^ k * winK (Rot ι Y) n g) ∘ₗ ι).bind fun e => (ret ι Y C).bind fun _ => Prog.one e 1
variable (hι : ι† ∘ₗ ι = 1) (hY : Proj Y)
include hι hY
theorem back_plane {σ : ℝ} {v : E} (hv : (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v) (k : ℕ) (x : ℂ × ℂ) :
    (((Rot ι Y)†) ^ k) (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = (bk σ k x).1 • (1 - Y) (ι v) + (bk σ k x).2 • Y (ι v) := by
  have f : ∀ a b : ℂ, (1 - 2 * Y) (a • (1 - Y) (ι v) + b • Y (ι v)) = a • (1 - Y) (ι v) + (-b) • Y (ι v) := fun a b => by
    simp only [two_mul, LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, map_add, map_sub, map_smul, hY.ap]
    module
  rw [(rot_inv (piso_of hι rfl) hY k).2, Module.End.mul_apply, Module.End.mul_apply, f, rot_powC hι hY hv (x.1, -x.2), f]; rfl
theorem dephaseC_spec {n : ℕ} (hn : 2 ≤ n) (k C : ℕ) :
    Deph (ι† ∘ₗ Y ∘ₗ ι) ((3 / 4) ^ C) (Real.pi / (2 * n)) (dephaseC ι Y k n C) := by
  obtain ⟨r, hr, hb⟩ := ret_spec hι hY C
  have pi : PIso ι := piso_of hι rfl
  have n0 : (0 : ℝ) < n := by positivity
  refine ⟨fun h σ => r h.2.1 σ (bk σ k (winC n (show Fin n from h.1) σ)), fun h σ v hv => ?_, fun σ h0 h1 => ?_⟩
  · show (ret ι Y C).K h.2.1 ((((Rot ι Y)†) ^ k) (winK (Rot ι Y) n (show Fin n from h.1) (ι v))) = r h.2.1 σ _ • v
    rw [← hr h.2.1 σ v hv, ← back_plane hι hY hv]; congr 2
    have t : ∀ j, (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v)
        + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := fun j => by rw [← rot_pow pi hY hv (1, 1) j]; simp
    simp only [winK, winC, LinearMap.smul_apply, LinearMap.sum_apply, t, smul_add, smul_smul,
      Finset.sum_add_distrib, ← Finset.sum_smul]
  · obtain ⟨θ, -, -, rfl⟩ := exists_angle (σ := σ) (by linarith) (by linarith)
    have e : ∀ c : ℝ → ℝ, ∑ h : (dephaseC ι Y k n C).H,
        ‖r h.2.1 (Real.sin θ ^ 2) (bk (Real.sin θ ^ 2) k (winC n (show Fin n from h.1) (Real.sin θ ^ 2)))‖ ^ 2 * c ((dephaseC ι Y k n C).out h)
        = ∑ g ∈ range n, (∑ a, ‖r a (Real.sin θ ^ 2) (bk (Real.sin θ ^ 2) k (winC n g (Real.sin θ ^ 2)))‖ ^ 2)
          * c (Real.sin (Real.pi * g / n) ^ 2) := fun c => by
      rw [← Fin.sum_univ_eq_sum_range (fun g => (∑ a, ‖r a (Real.sin θ ^ 2) (bk (Real.sin θ ^ 2) k (winC n g (Real.sin θ ^ 2)))‖ ^ 2)
          * c (Real.sin (Real.pi * g / n) ^ 2)) n]
      show ∑ h : (Σ _ : Fin n, Σ _ : (ret ι Y C).H, Unit),
        ‖r h.2.1 (Real.sin θ ^ 2) (bk (Real.sin θ ^ 2) k (winC n h.1 (Real.sin θ ^ 2)))‖ ^ 2 * c (Real.sin (Real.pi * (h.1 : ℕ) / n) ^ 2) = _
      simp only [Fintype.sum_sigma, Fintype.sum_unique, Finset.sum_mul]
    have e1 := e fun _ => 1
    simp only [mul_one] at e1
    have tot : ∑ g ∈ range n, pln (Real.sin θ ^ 2) (bk (Real.sin θ ^ 2) k (winC n g (Real.sin θ ^ 2))) = 1 := by
      simp only [pln_bk, pln_win, ← sum_div, sum_add_distrib, amp1_sum hn]; field_simp; ring
    rw [e1, e fun o => (o - Real.sin θ ^ 2) ^ 2]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_one (1 - (3 / 4 : ℝ) ^ C), ← tot, mul_sum]
      exact sum_le_sum fun g _ => by rw [tot]; exact (hb _ h0 h1 _).1
    · rw [← tot]; exact sum_le_sum fun g _ => (hb _ h0 h1 _).2
    · refine (sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hb _ h0 h1 _).2 (sq_nonneg _)).trans ?_
      have v1 := amp1_var hn θ
      have v2 := amp1_var hn (-θ)
      rw [Real.sin_neg, neg_sq] at v2
      simp only [pln_bk, pln_win, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
      rw [div_le_iff₀ (by positivity)]; linarith
end centre
def dpC (k n C : ℕ) (X : G →ₗ[ℂ] G) : Prog G G ℝ := dephaseC (rlz X).1 (rlz X).2 k n C
theorem dpC_ok {n : ℕ} (hn : 2 ≤ n) (k C : ℕ) :
    Supply.DpOk (dpC (G := G) k n C) ((3 / 4) ^ C) (Real.pi / (2 * n)) := fun X hX h => by
  obtain ⟨a, b, c⟩ := rlz_spec ⟨hX, fun x => le_trans (by positivity) (h x).1⟩ fun x => by
    rw [ev_one]; nlinarith [(h x).2, sq_nonneg ‖x‖]
  have := dephaseC_spec a b hn k C
  rwa [c] at this
/-- The bound for Fill with centred Dephase. -/
theorem fill_centre {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
    {s : FillIn E F Ω Pl Vv Str Dg} {h : ℕ → Str → Dg} {lb : ℕ} (o : s.Ok h lb) (k : ℕ) :
    FillSpec s.H s.S.Vc s.S.s s.S.full s.ζ (s.S.fill s.H s.ν (dpC k s.n s.C) s.J (s.ζ / (2 * s.N')) fun _ => none)
      (fun x => 6 / 14.21 * ∑ j ∈ range s.J, ∑ l ∈ range lb, Game.diff (s.S.game s.ch s.H s.ν (s.ζ / (4 * s.J * s.N))
        (dpC k s.n s.C) l j (s.ζ / (2 * s.N')) fun _ => none) x) ∧
    ∀ j l, Game.Valid (h l) (s.S.game s.ch s.H s.ν (s.ζ / (4 * s.J * s.N)) (dpC k s.n s.C) l j (s.ζ / (2 * s.N'))
      fun _ => none) := by
  obtain ⟨hH, hle, p, hN, hop, hc⟩ := o
  have ζ0 := p.ζ0
  have N1 : 0 < s.N' := one_pos.trans_le p.N1
  have N0 : 0 < s.N := N1.trans_le p.NN
  have J1 : (1 : ℝ) ≤ s.J := by exact_mod_cast p.J0
  refine ⟨?_, fun j l => Supply.game_valid hc l (fun μ tb y hμ => (s.S.dephH hH p.ν0 hle (dpC_ok p.two k _) (by positivity)
    (Supply.window_ok p) hμ tb).wt_le y) j _ _ (by positivity)⟩
  simp only [← Supply.game_diff hc _ _ _ _ (show 0 < s.ζ / (2 * s.N') by positivity)]
  refine s.S.fill_spec hH p.ν0 hle (dpC_ok p.two k _) (by positivity) (Supply.window_ok p) ζ0 hN N0 N1 hop p.J0 ?_ rfl
    (by positivity) p.turns fun μ h1 h2 => s.S.tst_ok hH p.ν0 hle (by positivity) (le_trans ?_ h1) h2
  · have := p.epochs
    rw [div_le_iff₀ ζ0] at this
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  · exact div_le_div_of_nonneg_left ζ0.le (by positivity) (by nlinarith [p.NN])

end QueryEngine
