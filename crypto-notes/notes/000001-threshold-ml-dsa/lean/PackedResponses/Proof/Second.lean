import Common.Tools.Renyi
import Common.Tools.Given
import PackedResponses.Statement.Class
/-! # Draws given a keep, and Rényi moments to the second order -/
noncomputable section
namespace PackedResponses.Proof
open Real Finset Common
open scoped ENNReal
variable {β : Type}

theorem mul_mean_kept (μ : PMF β) {g : β → ℝ≥0∞} (h : ∀ b, g b ≤ 1) (φ : β → ℝ≥0∞) :
    mean μ g * mean (kept μ g) φ = mean μ fun b => g b * φ b := by
  have e (ψ : β → ℝ≥0∞) : (mean (μ.bind fun b => (b, ·) <$> biased (g b)) fun x => if x.2 = true then ψ x.1 else 0) =
      mean μ fun b => g b * ψ b := by simp [mean_biased, min_eq_left (h _)]
  have m := e fun _ => 1
  simp only [mul_one] at m
  rw [kept, mean_map', ← e]
  have := mul_mean_given (μ.bind fun b => (b, ·) <$> biased (g b)) (fun x => x.2 = true) fun x => φ x.1
  rw [← mean_ind] at this
  convert this using 3
  · rw [← m]; congr 1; funext x; unfold ind; congr
  · congr
theorem mul_kept (μ : PMF β) {g : β → ℝ≥0∞} (h : ∀ b, g b ≤ 1) (b : β) : mean μ g * kept μ g b = μ b * g b := by
  rw [← mean_ind_eq, mul_mean_kept μ h, mean, tsum_eq_single b fun x hx => by rw [ind_neg hx]; simp, ind_pos rfl, mul_one]

theorem renyi_of_ratio {p p' : PMF β} {R : β → ℝ} (h0 : ∀ x, 0 ≤ R x) (h : ∀ x, p x = p' x * .ofReal (R x)) {N : ℕ} (hN : 1 ≤ N) :
    renyi N p p' = mean p' fun x => .ofReal (R x ^ N) := tsum_congr fun x => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [h, show ((n + 1 : ℕ) : ℝ) - 1 = n by simp, ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow]
  simp only [ENNReal.ofReal_pow (h0 x)]
  by_cases z : p' x = 0
  · simp [z]
  · rw [pow_succ, mul_assoc, mul_comm, mul_div_assoc, ENNReal.div_self (pow_ne_zero _ z) (ENNReal.pow_ne_top (p'.apply_ne_top x)),
      mul_one]

theorem taylor {t : ℝ} (N : ℕ) (h1 : -1 ≤ t) (h : |N * t| ≤ 1 / 100) : (1 + t) ^ N ≤ 1 + N * t + 0.51 * (N * t) ^ 2 := by
  have a : (1 + t) ^ N ≤ exp (N * t) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp t]) N
  have b := exp_bound (x := N * t) (by linarith) (n := 3) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at b
  set z := N * t
  have c : |z| ^ 3 ≤ z ^ 2 / 100 := by rw [pow_succ, sq_abs]; nlinarith [sq_nonneg z]
  norm_num at b
  nlinarith [(abs_le.1 b).2, sq_nonneg z]

/-- If P₀ is Q₀ times X, with X near 1 and a small mean square of X - 1, then the kept draws are close to the second order. -/
theorem renyi_kept {P₀ Q₀ : PMF β} {X : β → ℝ} {τ W γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hP : ∀ y, P₀ y = Q₀ y * .ofReal (X y))
    (hX : ∀ y, |X y - 1| ≤ τ) (hτ : N * τ ≤ 1 / 100) (W0 : 0 ≤ W) (hW : mean Q₀ (fun y => .ofReal ((X y - 1) ^ 2)) ≤ .ofReal W)
    {g : β → ℝ≥0∞} (hg : ∀ y, g y ≤ 1) (γ0 : 0 < γ) (hγ : .ofReal γ ≤ mean Q₀ g) :
    renyi N (kept P₀ g) (kept Q₀ g) ≤ .ofReal (1 + 0.51 * N ^ 2 * (W / γ) / (1 - N * τ)) := by
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have τ0 : 0 ≤ τ := Q₀.support_nonempty.elim fun y _ => (abs_nonneg _).trans (hX y)
  have τ1 : τ ≤ 1 / 100 := by nlinarith
  have X0 y : 0 ≤ X y := by linarith [(abs_le.1 (hX y)).1]
  have q0 : mean Q₀ g ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 γ0) hγ).ne'
  have qt := mean_ne_top Q₀ hg
  set Q := kept Q₀ g
  set x := mean Q fun y => .ofReal (X y)
  have lo : .ofReal (1 - τ) ≤ x := le_mean _ fun y _ => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hX y)).1])
  have xt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mean_le _ (c := .ofReal (1 + τ)) fun y _ =>
    ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hX y)).2]))
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ x = .ofReal r := ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal xt).symm⟩
  have r1 : 1 - τ ≤ r := by rwa [hr, ENNReal.ofReal_le_ofReal_iff r0] at lo
  have rp : 0 < r := by linarith
  have pm : mean P₀ g = mean Q₀ g * .ofReal r := by
    rw [← hr, mul_mean_kept Q₀ hg]; exact tsum_congr fun y => by rw [hP]; ring
  have ratio y : kept P₀ g y = Q y * .ofReal (X y / r) := by
    refine (ENNReal.mul_right_inj (a := mean P₀ g) (pm ▸ mul_ne_zero q0 (by simpa using rp)) (mean_ne_top _ hg)).1 ?_
    rw [mul_kept P₀ hg, pm, hP, mul_mul_mul_comm, mul_kept Q₀ hg, ← ENNReal.ofReal_mul r0, mul_div_cancel₀ _ rp.ne']
    ring
  have sq : mean Q (fun y => .ofReal ((X y - 1) ^ 2)) ≤ .ofReal (W / γ) := by
    rw [ENNReal.ofReal_div_of_pos γ0, ENNReal.le_div_iff_mul_le (.inl (by simpa using γ0)) (.inl ENNReal.ofReal_ne_top), mul_comm]
    refine (mul_le_mul_left hγ _).trans ((mul_mean_kept Q₀ hg _).trans_le (le_trans (mean_mono _ fun y _ => ?_) hW))
    exact mul_le_of_le_one_left' (hg y)
  have moment : mean Q (fun y => .ofReal (X y ^ N)) + .ofReal N ≤ .ofReal (1 + N * r + 0.51 * N ^ 2 * (W / γ)) := by
    rw [← mean_add_const]
    calc _ ≤ mean Q fun y => 1 + .ofReal N * .ofReal (X y) + .ofReal (0.51 * N ^ 2) * .ofReal ((X y - 1) ^ 2) := by
          refine mean_mono _ fun y _ => ?_
          have := taylor (t := X y - 1) N (by linarith [X0 y]) (by
            rw [abs_mul, Nat.abs_cast]; exact (mul_le_mul_of_nonneg_left (hX y) (by linarith)).trans hτ)
          have := X0 y
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [add_sub_cancel] at *
          nlinarith
      _ ≤ _ := by
          rw [mean_add, mean_add, mean_const, mean_mul, mean_mul, show mean Q (fun y => .ofReal (X y)) = .ofReal r from hr,
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_one, ENNReal.ofReal_mul (p := N) (by positivity), ENNReal.ofReal_mul (p := 0.51 * N ^ 2) (by positivity)]
          gcongr
  have low : 1 - N * τ ≤ 1 + N * (r - 1) := by nlinarith
  have ber : 1 + N * (r - 1) ≤ r ^ N := by simpa using one_add_mul_le_pow (a := r - 1) (by linarith) N
  have k0 : 0 ≤ 0.51 * N ^ 2 * (W / γ) := by positivity
  rw [renyi_of_ratio (fun y => div_nonneg (X0 y) r0) ratio hN]
  simp only [div_pow, ENNReal.ofReal_div_of_pos (pow_pos rp N), div_eq_mul_inv (_ : ℝ≥0∞), mean_mul_const]
  rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simpa using pow_pos rp N) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by have : 0 < 1 - N * τ := by linarith
                             positivity), ← ENNReal.add_le_add_iff_right (a := .ofReal N) ENNReal.ofReal_ne_top]
  refine moment.trans ?_
  have p1 : 0 < 1 - N * τ := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0.51 * N ^ 2 * (W / γ) ≤ 0.51 * N ^ 2 * (W / γ) / (1 - N * τ) * r ^ N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p1]; exact mul_le_mul_of_nonneg_left (low.trans ber) k0
  nlinarith

theorem two_rpow {a b : ℕ} (hb : b ≠ 0) {c : ℝ} (c0 : 0 ≤ c) (h : c ^ b ≤ 2 ^ a) : c ≤ 2 ^ (a / b : ℝ) := by
  rw [div_eq_mul_inv, rpow_mul (by norm_num), rpow_natCast]
  exact (le_rpow_inv_iff_of_pos c0 (by positivity) (by positivity)).2 (by rwa [rpow_natCast])
theorem rpow_two {a b : ℕ} (hb : b ≠ 0) {c : ℝ} (c0 : 0 ≤ c) (h : 2 ^ a ≤ c ^ b) : 2 ^ (a / b : ℝ) ≤ c := by
  rw [div_eq_mul_inv, rpow_mul (by norm_num), rpow_natCast]
  exact (rpow_inv_le_iff_of_pos (by positivity) c0 (by positivity)).2 (by rwa [rpow_natCast])
theorem rpow_split (k : ℕ) (x : ℝ) : (2 : ℝ) ^ (x - k) = 2 ^ x / 2 ^ k := by rw [rpow_sub two_pos, rpow_natCast]
/-- Rational bounds on the four powers of 2 in the claims. -/
theorem le_421 : 0.933 / 2 ^ 42 ≤ (2 : ℝ) ^ (-42.1 : ℝ) ∧ (2 : ℝ) ^ (-42.1 : ℝ) ≤ 0.9331 / 2 ^ 42 := by
  rw [show (-42.1 : ℝ) = (9 : ℕ) / (10 : ℕ) - (43 : ℕ) by norm_num, rpow_split]
  have a := two_rpow (a := 9) (b := 10) (c := 1.866) (by norm_num) (by norm_num) (by norm_num)
  have b := rpow_two (a := 9) (b := 10) (c := 1.8662) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith
theorem le_9557 : 1.347 / 2 ^ 96 ≤ (2 : ℝ) ^ (-95.57 : ℝ) := by
  rw [show (-95.57 : ℝ) = (43 : ℕ) / (100 : ℕ) - (96 : ℕ) by norm_num, rpow_split]
  have a := two_rpow (a := 43) (b := 100) (c := 1.347) (by norm_num) (by norm_num) (by norm_num)
  linarith
theorem le_825 : 1.4142 / 2 ^ 83 ≤ (2 : ℝ) ^ (-82.5 : ℝ) ∧ (2 : ℝ) ^ (-82.5 : ℝ) ≤ 1.4143 / 2 ^ 83 := by
  rw [show (-82.5 : ℝ) = (1 : ℕ) / (2 : ℕ) - (83 : ℕ) by norm_num, rpow_split]
  have a := two_rpow (a := 1) (b := 2) (c := 1.4142) (by norm_num) (by norm_num) (by norm_num)
  have b := rpow_two (a := 1) (b := 2) (c := 1.4143) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

theorem count_bound {δ η : ℝ} {N : ℕ} (hN : (N : ℝ) = 2 ^ 14) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2 ^ 12) (hη : |η| ≤ 0.9331 / 2 ^ 42)
    (n : ℕ) : renyi N (failures (δ * (1 + η)) n) (failures δ n) ≤ .ofReal (1 + 0.45 / 2 ^ 68) := by
  have η1 := (abs_le.1 hη).1; have η2 := (abs_le.1 hη).2
  have d1 : 0 < 1 - δ := by linarith
  obtain ⟨t, tδ⟩ : ∃ t, t * (1 - δ) = -(δ * η) := ⟨-(δ * η) / (1 - δ), by field_simp⟩
  have t1 : |t| ≤ |η| := by
    have : |t| * (1 - δ) = δ * |η| := by rw [← abs_of_pos d1, ← abs_mul, tδ, abs_neg, abs_mul, abs_of_pos h0]
    nlinarith [abs_nonneg η, abs_nonneg t]
  have t0 : 0 ≤ 1 + t := by linarith [(abs_le.1 (t1.trans hη)).1]
  have small {z : ℝ} (hz : |z| ≤ |η|) := taylor (t := z) N (by linarith [(abs_le.1 (hz.trans hη)).1]) (by
    rw [abs_mul, Nat.abs_cast, hN]; linarith)
  have F := small le_rfl; have S := small t1
  have e2 : η ^ 2 ≤ (0.9331 / 2 ^ 42) ^ 2 := by rw [← sq_abs]; gcongr
  have t2 : (1 - δ) * t ^ 2 ≤ δ * η ^ 2 / 2 ^ 11 := by
    have : (1 - δ) * t ^ 2 * (1 - δ) = δ * η ^ 2 * δ := by linear_combination (t * (1 - δ) - δ * η) * tδ
    refine le_of_mul_le_mul_right ?_ d1
    rw [this]; nlinarith [mul_nonneg h0.le (sq_nonneg η)]
  have a1 : (1 : ℝ) < N := by rw [hN]; norm_num
  have A0 : 0 ≤ (1 + η) ^ N := pow_nonneg (by linarith) N
  have key : (1 - δ) * (1 + t) ^ N + δ * (1 + η) ^ N * (1 + 0.45 / 2 ^ 68) ≤ 1 + 0.45 / 2 ^ 68 := by
    rw [hN] at F S
    generalize (1 + η) ^ N = A at *
    generalize (1 + t) ^ N = B at *
    have F' : A ≤ 1.001 := by nlinarith
    have a := mul_le_mul_of_nonneg_left S d1.le
    have b := mul_le_mul_of_nonneg_left F h0.le
    have c : δ * A ≤ 1.001 / 2 ^ 12 := by nlinarith
    have d : δ * η ^ 2 ≤ (0.9331 / 2 ^ 42) ^ 2 / 2 ^ 12 := by nlinarith [sq_nonneg η]
    have a' : (1 - δ) * B ≤ 1 - δ - 2 ^ 14 * (δ * η) + 0.51 * 2 ^ 28 * ((1 - δ) * t ^ 2) := by linarith [a, tδ]
    have b' : δ * A ≤ δ + 2 ^ 14 * (δ * η) + 0.51 * 2 ^ 28 * (δ * η ^ 2) := by linarith
    linarith
  induction n with
  | zero => rw [failures, failures, renyi_self a1]; exact ENNReal.one_le_ofReal.2 (by norm_num)
  | succ n ih =>
    rw [failures, failures, renyi_eq_with]
    refine (renyiWith_bind a1 ..).trans ((renyiWith_mono_on a1 _ _ (w' := fun b => if b then .ofReal (1 + 0.45 / 2 ^ 68) else 1)
      fun b _ => ?_).trans ?_)
    · rw [← renyi_eq_with]
      cases b
      exacts [(renyi_self a1 _).le, (renyi_map a1 ..).trans ih]
    have term {u v : ℝ} (hv : 0 < v) (hu : 0 ≤ u) : ENNReal.ofReal (v * u) ^ (N : ℝ) * .ofReal v ^ (1 - N : ℝ) =
        .ofReal (v * u ^ N) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_rpow_of_pos hv,
        ← ENNReal.ofReal_mul (by positivity), mul_rpow hv.le hu, mul_right_comm, ← rpow_add hv, add_sub_cancel, rpow_one, rpow_natCast]
    have m (z : ℝ) (hz : z ≤ 1) : min (ENNReal.ofReal z) 1 = .ofReal z := min_eq_left (ENNReal.ofReal_le_one.2 hz)
    rw [renyiWith, tsum_bool]
    simp only [biased, PMF.ofFintype_apply, if_true, Bool.false_eq_true, if_false, mul_one]
    rw [m _ (by nlinarith), m _ (by linarith), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by nlinarith), ← ENNReal.ofReal_sub _ h0.le,
      show 1 - δ * (1 + η) = (1 - δ) * (1 + t) by linear_combination -tδ, term d1 t0, term h0 (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal key
theorem draws : Draws := by
  intro δ δ' n h0 h1 h
  rcases h0.eq_or_lt with rfl | h0
  · rw [mul_zero, abs_nonpos_iff, sub_zero] at h
    rw [h, renyi_self (by norm_num)]
    exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
  obtain ⟨η, rfl⟩ : ∃ η, δ' = δ * (1 + η) := ⟨δ' / δ - 1, by field_simp; ring⟩
  have hη : |η| ≤ 0.9331 / 2 ^ 42 := by
    rw [show δ * (1 + η) - δ = η * δ by ring, abs_mul, abs_of_pos h0, mul_le_mul_iff_left₀ h0] at h
    exact h.trans le_421.2
  have bound := count_bound (N := 2 ^ 14) (by norm_num) h0 h1 hη n
  rw [Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound.trans (ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (add_one_le_exp _)))
end PackedResponses.Proof
