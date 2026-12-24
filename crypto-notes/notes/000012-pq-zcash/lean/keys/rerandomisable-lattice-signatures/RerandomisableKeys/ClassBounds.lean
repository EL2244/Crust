import RerandomisableKeys.Extraction
import RerandomisableKeys.SecondMomentRetry
/-! The class: Sp implies spec <= T0, boxes give norms, the bound on beta, the tail bound on t_lo. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset NegacyclicNorm Real
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] (N : NegacyclicNorm.Neg d K) {ι : Type} [Fintype ι]
theorem box_nv (x : ι → N.R) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ j i, |N.b.repr (x j) i| ≤ c) : nv N x ≤ c * √(Fintype.card ι * d) := by
  rw [← sqrt_sq c0, ← sqrt_mul (sq_nonneg c)]
  exact sqrt_le_sqrt ((sum_le_card_nsmul _ _ (c ^ 2) fun p _ => sq_le_sq' (abs_le.1 (h ..)).1 (abs_le.1 (h ..)).2).trans_eq (by simp [mul_comm]))
/-- Sp: at each place, four sums against a table that rounds 2^10 Re(zeta^(u + 64 t)) -/
theorem sp_spec (N : NegacyclicNorm.Neg 256 K) (z : N.R) {T1 : ℝ} (h : ∀ v : K →ₐ[ℝ] ℂ, ∀ t < 4, ∃ C : Fin 256 → ℝ,
    (∀ u, |C u - 1024 * (v N.X ^ (u.val + 64 * t)).re| ≤ 1 / 2) ∧ |∑ u, N.b.repr z u * C u| ≤ T1) : Spec N (T1 / (1024 * cos (π / 8) - 8)) z := by
  have c : 0.9 ≤ cos (π / 8) := by
    rw [cos_pi_div_eight, le_div_iff₀ two_pos]
    exact le_sqrt_of_sq_le (by linarith [le_sqrt_of_sq_le (show (1.4 : ℝ) ^ 2 ≤ 2 by norm_num)])
  have n0 : 0 ≤ N.nrm z := sqrt_nonneg _
  have l1 : ∑ u, |N.b.repr z u| ≤ 16 * N.nrm z := (abs_le_of_sq_le_sq' (sq_sum_le_card_mul_sum_sq.trans_eq (by
    rw [mul_pow, Neg.nrm, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]; simp; norm_num)) (by positivity)).2
  have a : ∀ v : K →ₐ[ℝ] ℂ, cos (π / 8) * ‖v z‖ ≤ (T1 + 8 * N.nrm z) / 1024 := fun v => by
    have e : (v N.X ^ 64) ^ 4 = -1 := by rw [← pow_mul, ← map_pow, N.hX]; simp
    have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e
    refine octagon (v N.X ^ 64) _ _ ?_ ?_ fun t l => ?_
    iterate 2
      generalize v N.X ^ 64 = η at *
      simp [pow_succ] at e1 e2
      generalize η.re = p at *; generalize η.im = q at *
      have : p ^ 2 = q ^ 2 := by
        by_contra n
        have : p * q = 0 := mul_right_cancel₀ (sub_ne_zero.2 n) (by linarith)
        nlinarith [sq_nonneg (p * p - q * q)]
      have : (p ^ 2 - 1 / 2) * (p ^ 2 + 1 / 2) = 0 := by grind
      have := (mul_eq_zero.1 this).resolve_right (by positivity); linarith
    obtain ⟨C, r, s⟩ := h v t l
    have : 1024 * ((v N.X ^ 64) ^ t * v z).re = ∑ u, N.b.repr z u * C u - ∑ u, N.b.repr z u * (C u - 1024 * (v N.X ^ (u.val + 64 * t)).re) := by
      conv_lhs => rw [← N.b.sum_repr z]
      simp only [map_sum, map_smul, N.hb, map_pow, mul_sum, Complex.re_sum, ← sum_sub_distrib, mul_smul_comm, Complex.smul_re, smul_eq_mul,
        ← pow_mul, ← pow_add, add_comm (64 * t)]
      exact sum_congr rfl fun u _ => by ring
    have b := abs_le.1 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u (_ : u ∈ univ) => (abs_mul (N.b.repr z u) _).trans_le
      (mul_le_mul_of_nonneg_left (r u) (abs_nonneg _))))
    rw [← sum_mul] at b; have s := abs_le.1 s
    rw [abs_le]; constructor <;> linarith
  intro v
  have k := (abs_le_of_sq_le_sq' (spec_mul N (T := (T1 + 8 * N.nrm z) / 1024 / cos (π / 8)) (fun v => (le_div_iff₀' (by linarith)).2 (a v)) 1).2
    (div_nonneg (le_trans (by positivity) (a v)) (by linarith))).2
  rw [le_div_iff₀ (by linarith)] at k ⊢
  have := a v
  generalize cos (π / 8) = γ at *
  nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 1024 * γ - 8 by linarith), norm_nonneg (v z)]
/-- beta <= 1,595,771 at the cap of the link and the norm bounds on t_lo and on the two blocks of the secret, for multipliers of spectral norm up to 9 -/
theorem beta : let T0 := 67800 / (1024 * cos (π / 8) - 8)
    81 * T0 ^ 2 + (√793865263698 + T0 * (√77356995 + √((2 * √(10 * 256)) ^ 2 + (872 + 2 * √(6 * 256)) ^ 2))) ^ 2 ≤ 1595771 ^ 2 := by
  intro T0
  have c : 0.92387953 ≤ cos (π / 8) := by
    rw [cos_pi_div_eight, le_div_iff₀ two_pos]
    exact le_sqrt_of_sq_le (by linarith [le_sqrt_of_sq_le (show (1.41421356 : ℝ) ^ 2 ≤ 2 by norm_num)])
  have t0 : 0 ≤ T0 := div_nonneg (by norm_num) (by linarith)
  have t : T0 ≤ 72.277395 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have b : √793865263698 ≤ 890991.17 := sqrt_le_iff.2 (by norm_num)
  have s : √(6 * 256) ≤ 39.191836 := sqrt_le_iff.2 (by norm_num)
  have k : √77356995 ≤ 8795.2826 := sqrt_le_iff.2 (by norm_num)
  have r : √((2 * √(10 * 256)) ^ 2 + (872 + 2 * √(6 * 256)) ^ 2) ≤ 955.7558 := sqrt_le_iff.2 ⟨by norm_num, by
    rw [mul_pow, sq_sqrt (by norm_num)]
    exact (add_le_add_right (show _ ≤ (872 + 2 * 39.191836 : ℝ) ^ 2 by gcongr) _).trans (by norm_num)⟩
  exact le_trans (b := 81 * 72.277395 ^ 2 + (890991.17 + 72.277395 * (8795.2826 + 955.7558)) ^ 2) (by gcongr) (by norm_num)
theorem chernoff {Ω J : Type} [Fintype Ω] [Fintype J] (g : Ω → ℕ) {b : ℝ} (b1 : 1 ≤ b) (R : ℕ) :
    Pr (fun t : J → Ω => R ≤ ∑ j, g (t j)) ≤ avg (fun x => b ^ g x) ^ Fintype.card J / b ^ R := by
  rw [← card_univ, ← prod_const, ← avg_pi fun _ x => b ^ g x, div_eq_mul_inv, ← avg_mul]
  refine avg_mono fun t => ?_
  by_cases h : R ≤ ∑ j, g (t j)
  · rw [ind_pos h, prod_pow_eq_pow_sum, ← div_eq_mul_inv, one_le_div (by positivity)]; exact pow_le_pow_right₀ b1 h
  · rw [ind_neg h]; positivity
/-- t uniform on Z_q^1536, t_lo = v - 32, each v < 64 of chance at most (1 + 64/q)/64: Pr[|t_lo| >= 872] <= 2^-256 -/
theorem tlo_tail {Ω J : Type} [Fintype Ω] [Fintype J] (j : Fintype.card J = 96 * 16) (lo : Ω → Fin 64)
    (h : ∀ v, Pr (fun x => lo x = v) ≤ (1 + 64 / 8380417) / 64) :
    Pr (fun t : J → Ω => 872 ^ 2 ≤ ∑ j, ((lo (t j) : ℤ) - 32).natAbs ^ 2) ≤ 1 / 2 ^ 256 := by
  have m : avg (fun x => (701 / 700 : ℝ) ^ ((lo x : ℤ) - 32).natAbs ^ 2) ≤ 1804 / 1000 := by
    have : (∑ v : Fin 64, (1 + 64 / 8380417) / 64 * (701 / 700 : ℚ) ^ ((v : ℤ) - 32).natAbs ^ 2) ≤ 1804 / 1000 := by decide +kernel
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun v (_ : v ∈ univ) => mul_le_mul_of_nonneg_right (h v) (show (0 : ℝ) ≤ (701 / 700) ^ ((v : ℤ) - 32).natAbs ^ 2 by
      positivity)).trans (by have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this))
    simp only [Pr, ← avg_mul, ← avg_sum]; congr; funext x; simp [ind]
  have k : ∀ a b : ℕ, 1804 ^ a * 700 ^ b * 10 ^ 6 ≤ 15 * (1000 ^ a * 701 ^ b) → ((1804 / 1000 : ℝ) ^ a / (701 / 700) ^ b) ^ 16 ≤ 1 / 2 ^ 256 :=
    fun a b h => (pow_le_pow_left₀ (by positivity) (show _ ≤ (15 / 10 ^ 6 : ℝ) by
      rw [div_pow, div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h) 16).trans (by norm_num)
  have k := k 96 47524 (by decide +kernel)
  rw [show 872 ^ 2 = 47524 * 16 by norm_num]
  generalize 47524 = b at *; generalize 96 = a at *
  refine (chernoff (b := 701 / 700) (fun x => ((lo x : ℤ) - 32).natAbs ^ 2) (by norm_num) _).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (avg_nonneg fun _ => by positivity) m _)
    (pow_nonneg (by norm_num) _)).trans ?_)
  rwa [j, pow_mul, pow_mul, ← div_pow]
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.box_nv
#print axioms EitherOrderSigning.ManyMessageSet.sp_spec
#print axioms EitherOrderSigning.ManyMessageSet.beta
#print axioms EitherOrderSigning.ManyMessageSet.tlo_tail
