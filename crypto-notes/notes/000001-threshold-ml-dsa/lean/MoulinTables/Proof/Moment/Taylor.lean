import MoulinTables.Proof.Moment.Model
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The polynomial of a wide cell is sound -/
noncomputable section
namespace MoulinTables.Moment
open Finset Real
set_option exponentiation.threshold 1000

/-! ## Lists as polynomials -/
theorem ev_addP : ∀ (p q : List ℤ) (η : ℝ), ev (addP p q) η = ev p η + ev q η
  | [], q, η => by simp [addP, ev]
  | a :: p, [], η => by simp [addP, ev]
  | a :: p, b :: q, η => by simp only [addP, ev, ev_addP p q]; push_cast; ring
theorem ev_smul (a : ℤ) : ∀ (q : List ℤ) (η : ℝ), ev (q.map (a * ·)) η = a * ev q η
  | [], η => by simp [ev]
  | b :: q, η => by simp only [List.map_cons, ev, ev_smul a q]; push_cast; ring
theorem ev_mulP : ∀ (p q : List ℤ) (η : ℝ), ev (mulP p q) η = ev p η * ev q η
  | [], q, η => by simp [mulP, ev]
  | a :: p, q, η => by simp only [mulP, forceL_eq, id, ev_addP, ev_smul, ev, ev_mulP p q]; push_cast; ring
theorem length_addP : ∀ p q : List ℤ, q.length ≤ (addP p q).length
  | [], q => by simp [addP]
  | a :: p, [] => by simp
  | a :: p, b :: q => by simpa [addP] using length_addP p q
theorem length_mulP : ∀ p q : List ℤ, p.length ≤ (mulP p q).length
  | [], q => by simp
  | a :: p, q => by
    simp only [mulP, forceL_eq, id]
    exact le_trans (by simpa using length_mulP p q) (length_addP _ (0 :: mulP p q))
theorem step_le {a b η x : ℝ} (hη : |η| ≤ 1) (h : |x| ≤ b) : |a + η * x| ≤ |a| + b := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; nlinarith [abs_nonneg η, abs_nonneg x]
theorem ev_le_absSum {η : ℝ} (hη : |η| ≤ 1) : ∀ l : List ℤ, |ev l η| ≤ absSum l
  | [] => by simp [ev, absSum]
  | a :: l => by
    simp only [ev, absSum, force_eq]
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    exact step_le hη (ev_le_absSum hη l)
theorem ediv_near (a : ℤ) {d : ℕ} (hd : 0 < d) : |((a / d : ℤ) : ℝ) - a / d| ≤ 1 := by
  have d0 : (0 : ℤ) < d := by exact_mod_cast hd
  have d1 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((a / d : ℤ) : ℝ) * d ≤ a := by exact_mod_cast Int.ediv_mul_le a d0.ne'
  have h2 : (a : ℝ) < ((a / d : ℤ) + 1) * d := by exact_mod_cast Int.lt_ediv_add_one_mul_self a d0
  rw [← le_div_iff₀ d1] at h1; rw [← div_lt_iff₀ d1] at h2
  rw [abs_le]; constructor <;> linarith
theorem ev_div {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : |η| ≤ 1) : ∀ l : List ℤ, |ev (l.map (· / (d : ℤ))) η - ev l η / d| ≤ l.length
  | [] => by simp [ev]
  | a :: l => by
    have := step_le (a := ((a / d : ℤ) : ℝ) - a / d) hη (ev_div hd hη l)
    simp only [List.map_cons, ev, List.length_cons]
    rw [show ((a / d : ℤ) : ℝ) + η * ev (l.map (· / (d : ℤ))) η - (a + η * ev l η) / d =
      ((a / d : ℤ) : ℝ) - a / d + η * (ev (l.map (· / (d : ℤ))) η - ev l η / d) by ring]
    push_cast; linarith [ediv_near a hd]
theorem ev_take {η : ℝ} (hη : |η| ≤ 1) : ∀ (n : ℕ) (l : List ℤ), |ev l η - ev (l.take n) η| ≤ absSum (l.drop n)
  | 0, l => by simpa [ev] using ev_le_absSum hη l
  | n + 1, [] => by simp [ev, absSum]
  | n + 1, a :: l => by
    have := step_le (a := 0) hη (ev_take hη n l)
    simp only [List.take_succ_cons, List.drop_succ_cons, ev]
    rw [show (a : ℝ) + η * ev l η - (a + η * ev (l.take n) η) = 0 + η * (ev l η - ev (l.take n) η) by ring]
    simpa using this

/-! ## Moments as a series -/
/-- The moments, each times its coefficient of the series. -/
def series' (g η : ℝ) : ℕ → ℝ → List ℤ → ℝ
  | _, _, [] => 0
  | k, c, a :: l => a * c + η * series' g η (k + 1) (c * g / (k + 1)) l
/-- The same for the powers of one number. -/
def powers (X g η : ℝ) : ℕ → ℝ → ℕ → ℝ
  | _, _, 0 => 0
  | k, c, n + 1 => c + X * η * powers X g η (k + 1) (c * g / (k + 1)) n
theorem length_addPow (X : ℤ) : ∀ (t : ℤ) (l : List ℤ), (addPow X t l).length = l.length
  | _, [] => rfl
  | t, a :: l => by simp only [addPow, forceI_eq, List.length_cons, length_addPow X _ l]
theorem series_addPow (X : ℤ) (g η : ℝ) : ∀ (l : List ℤ) (t : ℤ) (k : ℕ) (c : ℝ),
    series' g η k c (addPow X t l) = series' g η k c l + t * powers X g η k c l.length
  | [], t, k, c => by simp [addPow, series', powers]
  | a :: l, t, k, c => by
    simp only [addPow, forceI_eq, series', List.length_cons, powers, series_addPow X g η l]; push_cast; ring
theorem powers_eq (X g η : ℝ) : powers X g η 0 1 12 = ∑ m ∈ range 12, (g * X * η) ^ m / m.factorial := by
  simp only [powers, sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
theorem series_zero (g η : ℝ) : ∀ (n k : ℕ) (c : ℝ), series' g η k c (List.replicate n 0) = 0
  | 0, _, _ => rfl
  | n + 1, k, c => by simp [List.replicate_succ, series', series_zero g η n]
theorem length_scaleDown (gn gd : ℕ) : ∀ (l : List ℤ) (num den k : ℕ), (scaleDown gn gd num den k l).length = l.length
  | [], _, _, _ => rfl
  | a :: l, num, den, k => by simp only [scaleDown, force_eq, List.length_cons, length_scaleDown gn gd l]
theorem ev_scaleDown {gn gd : ℕ} (hg : 0 < gd) {η : ℝ} (hη : |η| ≤ 1) : ∀ (l : List ℤ) (num den k : ℕ), 0 < den →
    |ev (scaleDown gn gd num den k l) η - series' (gn / gd) η k (num / den) l| ≤ l.length
  | [], _, _, _, _ => by simp [scaleDown, ev, series']
  | a :: l, num, den, k, hd => by
    have ih := ev_scaleDown (gn := gn) hg hη l (num * gn) (den * gd * (k + 1)) (k + 1) (by positivity)
    have e : ((num * gn : ℕ) : ℝ) / (den * gd * (k + 1) : ℕ) = (num : ℝ) / den * (gn / gd) / (k + 1) := by push_cast; field_simp
    rw [e] at ih
    have := step_le (a := ((a * num / den : ℤ) : ℝ) - a * (num / den)) hη ih
    have r := ediv_near (a * num) hd
    rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc] at r
    simp only [scaleDown, force_eq, ev, series', List.length_cons]
    rw [show ∀ x y u v : ℝ, x + η * u - (y + η * v) = x - y + η * (u - v) from fun _ _ _ _ => by ring]
    push_cast at this r ⊢; linarith

theorem exp_series {y T : ℝ} (h : |y| ≤ T) (hT : T ≤ 6) : |exp y - ∑ m ∈ range 12, y ^ m / m.factorial| ≤ 2 * T ^ 12 / 479001600 := by
  have b := Complex.exp_bound' (x := y) (n := 12) (by rw [Complex.norm_real, Real.norm_eq_abs]; push_cast; linarith)
  have e : Complex.exp y - ∑ m ∈ range 12, (y : ℂ) ^ m / m.factorial = ((exp y - ∑ m ∈ range 12, y ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at b
  have p : |y| ^ 12 ≤ T ^ 12 := pow_le_pow_left₀ (abs_nonneg _) h 12
  have f : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [f] at b; linarith
theorem exp_six {y : ℝ} (h : y ≤ 6) : exp y ≤ 1024 := by
  calc exp y ≤ exp ((6 : ℕ) * 1) := exp_le_exp.2 (by simpa using h)
    _ = exp 1 ^ 6 := exp_nat_mul 1 6
    _ ≤ 2.7182818286 ^ 6 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 6
    _ ≤ _ := by norm_num
/-- One term of the sum. -/
theorem term_near {w y T : ℝ} {lo hi : ℕ} (h1 : lo ≤ w) (h2 : w ≤ hi) (h : |y| ≤ T) (hT : T ≤ 6) :
    |w * exp y - lo * ∑ m ∈ range 12, y ^ m / m.factorial| ≤ ((hi - lo : ℕ) : ℝ) * 1024 + lo * (2 * T ^ 12 / 479001600) := by
  have s := exp_series h hT
  have x := exp_six ((le_abs_self y).trans (h.trans hT))
  have c : ((hi - lo : ℕ) : ℝ) = hi - lo := Nat.cast_sub (by exact_mod_cast h1.trans h2)
  generalize ∑ m ∈ range 12, y ^ m / m.factorial = σ at s ⊢
  rw [show w * exp y - lo * σ = (w - lo) * exp y + lo * (exp y - σ) by ring, c]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (by linarith) (exp_pos _).le)]
    exact mul_le_mul (by linarith) x (exp_pos _).le (by linarith)
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)

namespace Setup
variable (S : Setup)
/-- The term of the value `i - last`, with no factor `exp(-κ η²)`. -/
def term (μ : ℤ → ℝ) (j : ℤ) (η : ℝ) (i : ℕ) : ℝ := let X : ℝ := ((i : ℝ) - S.last) * 2 ^ 14 - j
  U * (μ (i - S.last) * exp (S.a₁ * ((i : ℝ) - S.last) ^ 2 - S.a₂ * (X / 2 ^ 14) ^ 2)) * exp (S.a₂n / (S.a₂d * 2 ^ 17 : ℕ) * X * η)
variable {S}
theorem moments_sound (hw : WeightSound) (ok : S.Ok) (j : ℤ) (out : ℕ) (k : List ℤ → ℕ → Bool) : ∀ (i : ℕ) (mu : List ℤ) (e : ℕ),
    mu.length = 12 → S.moments j out i mu e k = true → ∃ mu' e', k mu' e' = true ∧ mu'.length = 12 ∧ ∀ μ, S.Near μ → ∀ η : ℝ, |η| ≤ 1 →
      ∀ g : ℝ, g = S.a₂n / (S.a₂d * 2 ^ 17 : ℕ) → |∑ i' ∈ range i, S.term μ j η i' - (series' g η 0 1 mu' - series' g η 0 1 mu)| ≤ e' - e
  | 0, mu, e, hl, h => ⟨mu, e, h, hl, fun _ _ _ _ _ _ => by simp⟩
  | i + 1, mu, e, hl, h => by
    simp only [moments, forceI_eq, force_eq, forceL_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hT, h⟩ := h
    obtain ⟨lo, hi, h, b⟩ := hw S i _ out _ ok h
    set X : ℤ := ((i : ℤ) - S.last) * 2 ^ 14 - j with hX
    obtain ⟨mu', e', hk, l', c⟩ := moments_sound hw ok j out k i _ _ (by split_ifs <;> simp [length_addPow, hl]) h
    refine ⟨mu', e', hk, l', fun μ hμ η hη g hg => ?_⟩
    have c := c μ hμ η hη g hg
    obtain ⟨b1, b2⟩ := b μ hμ
    have d0 : 0 < S.a₂d * 2 ^ 17 := by have := ok.2.1; positivity
    have d1 : (0 : ℝ) < (S.a₂d * 2 ^ 17 : ℕ) := by exact_mod_cast d0
    have g0 : 0 ≤ g := by rw [hg]; positivity
    have XR : (X : ℝ) = ((i : ℝ) - S.last) * 2 ^ 14 - j := by rw [hX]; push_cast; ring
    have Y : ((X.natAbs : ℕ) : ℝ) = |(X : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have sq : (((X.natAbs : ℕ) : ℝ) / 2 ^ 14) ^ 2 = ((X : ℝ) / 2 ^ 14) ^ 2 := by rw [Y, div_pow, div_pow, sq_abs]
    rw [sq] at b1 b2
    have T6 : g * |(X : ℝ)| ≤ 6 := by
      have : (S.a₂n : ℝ) * (X.natAbs : ℕ) ≤ 6 * (S.a₂d * 2 ^ 17 : ℕ) := by exact_mod_cast hT
      rw [← Y, hg, div_mul_eq_mul_div, div_le_iff₀ d1]; exact this
    have t := term_near b1 b2 (y := g * X * η) (T := g * |(X : ℝ)|) (by
      rw [abs_mul, abs_mul, abs_of_nonneg g0]; exact mul_le_of_le_one_right (by positivity) hη) T6
    have s : series' g η 0 1 (if lo = 0 then mu else addPow X lo mu) =
        series' g η 0 1 mu + lo * ∑ m ∈ range 12, (g * X * η) ^ m / m.factorial := by
      split_ifs with z
      · simp [z]
      · rw [series_addPow, hl, powers_eq]; simp
    have r := le_div_succ (2 * lo * (S.a₂n * X.natAbs) ^ 12) ((S.a₂d * 2 ^ 17) ^ 12 * 479001600) (by positivity)
    have r' : ((2 * lo * (S.a₂n * X.natAbs) ^ 12 : ℕ) : ℝ) / ((S.a₂d * 2 ^ 17) ^ 12 * 479001600 : ℕ) = lo * (2 * (g * |(X : ℝ)|) ^ 12 / 479001600) := by
      rw [← Y, hg, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul _ 479001600, Nat.cast_pow, div_mul_eq_mul_div, div_pow]
      push_cast; field_simp
    rw [r'] at r
    rw [s, Nat.cast_add, Nat.cast_add, Nat.cast_mul _ 1024] at c
    have tm : S.term μ j η i = U * (μ (i - S.last) * exp (S.a₁ * ((i : ℝ) - S.last) ^ 2 - S.a₂ * ((X : ℝ) / 2 ^ 14) ^ 2)) * exp (g * X * η) := by
      rw [XR, hg]; rfl
    rw [sum_range_succ, tm]
    generalize ((2 * lo * (S.a₂n * X.natAbs) ^ 12 / ((S.a₂d * 2 ^ 17) ^ 12 * 479001600) + 1 : ℕ) : ℝ) = ρ at r c
    obtain ⟨c1, c2⟩ := abs_le.1 c
    obtain ⟨t1, t2⟩ := abs_le.1 t
    rw [Nat.cast_ofNat] at c1 c2
    rw [abs_le]; constructor <;> linarith

theorem sum_up (n : ℕ) (f : ℤ → ℝ) : ∑ x ∈ Icc (-n : ℤ) n, f x = ∑ i ∈ range (2 * n + 1), f (i - n) := by
  refine sum_bij' (fun x _ => (x + n).toNat) (fun i _ => (i : ℤ) - n) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_Icc, mem_range] <;> intros
  any_goals omega
  congr 1; omega
theorem ripple_eq (ok : S.Ok) (μ : ℤ → ℝ) (j : ℤ) (η : ℝ) :
    U * S.ripple μ (j / 2 ^ 14 + η / 16) = exp (-(S.a₂ / 256 * η ^ 2)) * ∑ i ∈ range (2 * S.last + 1), S.term μ j η i := by
  have d : (S.a₂d : ℝ) ≠ 0 := by have := ok.2.1; positivity
  rw [ripple, sum_up, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [term]
  rw [mul_assoc U, mul_assoc (μ _), ← exp_add, mul_left_comm (exp _), mul_left_comm (exp _), ← exp_add]
  congr 3
  simp only [a₂]; push_cast; field_simp; ring
end Setup

theorem bell_near {kn kd : ℕ} (hd : 0 < kd) (h : kn ≤ kd) {η : ℝ} (hη : |η| ≤ 1) :
    |exp (-(kn / kd * η ^ 2)) - ev (bell kn kd) η / (120 * kd ^ 5 : ℕ)| ≤ 2 * (kn / kd) ^ 6 / 720 := by
  have d : (0 : ℝ) < kd := by exact_mod_cast hd
  have κ1 : (kn : ℝ) / kd ≤ 1 := by rw [div_le_one d]; exact_mod_cast h
  have κ0 : (0 : ℝ) ≤ kn / kd := by positivity
  have η1 : η ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg η]
  have a : |-((kn : ℝ) / kd * η ^ 2)| ≤ kn / kd := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right κ0 η1
  have b := exp_bound (a.trans κ1) (n := 6) (by norm_num)
  have e : ev (bell kn kd) η / (120 * kd ^ 5 : ℕ) = ∑ m ∈ range 6, (-((kn : ℝ) / kd * η ^ 2)) ^ m / m.factorial := by
    simp only [bell, ev, sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; field_simp; ring
  rw [e]
  have p := pow_le_pow_left₀ (abs_nonneg _) a 6
  refine b.trans ?_
  have := pow_nonneg κ0 6
  norm_num [Nat.factorial] at p ⊢; nlinarith

theorem modelSound (hw : WeightSound) : ModelSound := by
  intro S j k ok h
  simp only [Setup.model, force_eq, forceL_eq] at h
  obtain ⟨mu, e, hk, hl, c⟩ := Setup.moments_sound hw ok j _ _ _ _ _ (by simp) h
  refine ⟨_, _, hk, ?_, fun μ hμ η hη => ?_⟩
  · rw [List.length_take, List.length_map]
    exact min_eq_left (le_trans (by rw [length_scaleDown, hl]) (length_mulP _ _))
  have d0 := ok.2.1
  have c := c μ hμ η hη _ rfl
  have s := ev_scaleDown (gn := S.a₂n) (gd := S.a₂d * 2 ^ 17) (by positivity) hη mu 1 1 0 one_pos
  simp only [series_zero, sub_zero] at c
  rw [hl, Nat.cast_one, div_one] at s
  have b := bell_near (kn := S.a₂n) (kd := S.a₂d * 256) (by positivity) (ok.2.2.2.1.trans (by omega)) hη
  rw [Setup.ripple_eq ok, show S.a₂ / 256 = S.a₂n / (S.a₂d * 256 : ℕ) by rw [Setup.a₂]; push_cast; rw [div_div]]
  generalize scaleDown S.a₂n (S.a₂d * 2 ^ 17) 1 1 0 mu = p at s ⊢
  have n := ev_le_absSum hη p
  have q := ev_div (d := 120 * (S.a₂d * 256) ^ 5) (by positivity) hη (mulP p (bell S.a₂n (S.a₂d * 256 : ℕ)))
  rw [ev_mulP, mul_div_assoc, ← List.length_map (· / ((120 * (S.a₂d * 256) ^ 5 : ℕ) : ℤ))] at q
  have cast : ((S.a₂d : ℤ) * 256) = (S.a₂d * 256 : ℕ) := by push_cast; rfl
  rw [cast]
  generalize (mulP p (bell S.a₂n (S.a₂d * 256 : ℕ))).map (· / ((120 * (S.a₂d * 256) ^ 5 : ℕ) : ℤ)) = a at q ⊢
  have t := ev_take hη 12 a
  have r := le_div_succ (2 * absSum p * S.a₂n ^ 6) ((S.a₂d * 256) ^ 6 * 720) (by positivity)
  have r' : ((2 * absSum p * S.a₂n ^ 6 : ℕ) : ℝ) / ((S.a₂d * 256) ^ 6 * 720 : ℕ) = absSum p * (2 * (S.a₂n / (S.a₂d * 256 : ℕ)) ^ 6 / 720) := by
    push_cast; field_simp
  rw [r'] at r
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  generalize ((2 * absSum p * S.a₂n ^ 6 / ((S.a₂d * 256) ^ 6 * 720) + 1 : ℕ) : ℝ) = ρ at r ⊢
  have B1 : exp (-((S.a₂n : ℝ) / (S.a₂d * 256 : ℕ) * η ^ 2)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have B0 := exp_pos (-((S.a₂n : ℝ) / (S.a₂d * 256 : ℕ) * η ^ 2))
  generalize exp (-((S.a₂n : ℝ) / (S.a₂d * 256 : ℕ) * η ^ 2)) = B at b B1 B0 ⊢
  generalize ev (bell S.a₂n (S.a₂d * 256 : ℕ)) η / ((120 * (S.a₂d * 256) ^ 5 : ℕ) : ℝ) = B' at b q
  generalize ∑ i ∈ range (2 * S.last + 1), S.term μ j η i = σ at c ⊢
  have u : |σ - ev p η| ≤ e := by
    obtain ⟨c1, c2⟩ := abs_le.1 c; obtain ⟨s1, s2⟩ := abs_le.1 s
    rw [abs_le]; push_cast at c1 c2 s1 s2; constructor <;> linarith
  have x1 : |B * (σ - ev p η)| ≤ e := by rw [abs_mul, abs_of_pos B0]; nlinarith [abs_nonneg (σ - ev p η)]
  have x2 : |ev p η * (B - B')| ≤ ρ := by
    rw [abs_mul]; exact (mul_le_mul n b (abs_nonneg _) (Nat.cast_nonneg _)).trans r
  obtain ⟨_, _⟩ := abs_le.1 x1; obtain ⟨_, _⟩ := abs_le.1 x2; obtain ⟨_, _⟩ := abs_le.1 q; obtain ⟨_, _⟩ := abs_le.1 t
  rw [abs_le]; constructor <;> linarith

end MoulinTables.Moment
