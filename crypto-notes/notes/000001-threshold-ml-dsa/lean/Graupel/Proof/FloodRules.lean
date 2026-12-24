import Common.Hops.Proof.Renyi
import Graupel.Proof.FloodSpec
open Common Common.Hop.Moment
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open Common.Hop (moment val)
open scoped ENNReal
variable {β γ : Type} {P Q R : PMF β} {a b x y : ℝ}

theorem ex_mono (h : x ≤ y) : ex x ≤ ex y := ENNReal.ofReal_le_ofReal (exp_le_exp.2 h)
theorem ex_sum {ι : Type} (t : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ t, f i) = ∏ i ∈ t, ex (f i) := by
  rw [ex, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
theorem Div.mono (ha : 1 < a) (h : Div a P Q x) (l : x ≤ y) : Div a P Q y :=
  le_trans h (ex_mono (by nlinarith))
theorem one_le_moment (ha : 1 < a) (P Q : PMF β) : 1 ≤ moment a P Q 1 := by
  simpa [moment] using subadd ha P Q (by simp)
theorem Div.nonneg (ha : 1 < a) (h : Div a P Q x) : 0 ≤ x := by
  have := (one_le_moment ha P Q).trans h
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, one_le_exp_iff] at this
  exact nonneg_of_mul_nonneg_right this (by linarith)
theorem Div.self (ha : 1 < a) (P : PMF β) : Div a P P 0 := by
  unfold Div; rw [moment_self ha]; simp [avg]
theorem Div.zero (ha : 1 < a) (h : Div a P Q x) {v : β} (z : Q v = 0) : P v = 0 := by
  by_contra n
  have := (ENNReal.le_tsum (f := fun b => P b ^ a * Q b ^ (1 - a) * (1 : β → ℝ≥0∞) b) v).trans h
  rw [z, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp [n, P.apply_ne_top]), Pi.one_apply,
    mul_one] at this
  exact absurd this (by simp)
theorem Div.lower (ha : 1 < a) (l : a ≤ b) (h : Div b P Q x) : Div a P Q x := by
  rcases l.eq_or_lt with rfl | l
  · exact h
  have b1 : 0 < b - 1 := by linarith
  set θ := (a - 1) / (b - 1) with hθ
  have t0 : 0 < θ := div_pos (by linarith) b1
  have H := holder (fun v => P v ^ b * Q v ^ (1 - b)) P t0 ((div_lt_one b1).2 (by linarith))
  rw [P.tsum_coe, ENNReal.one_rpow, mul_one] at H
  simp only [Div, moment, Pi.one_apply, mul_one] at h ⊢
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (H.trans ((ENNReal.rpow_le_rpow h t0.le).trans (le_of_eq ?_)))
  · by_cases z : P v = 0
    · simp [z, show 0 < a by linarith]
    rw [ENNReal.mul_rpow_of_nonneg _ _ t0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_right_comm,
      ← ENNReal.rpow_add _ _ z (P.apply_ne_top v), show b * θ + (1 - θ) = a by rw [hθ]; field_simp; ring,
      show (1 - b) * θ = 1 - a by rw [hθ]; field_simp; ring]
  · rw [ex_rpow, show (b - 1) * x * θ = (a - 1) * x by rw [hθ]; field_simp]
theorem Div.bind (ha : 1 < a) {K K' : β → PMF γ} (h : Div a P Q x) (h' : ∀ b, Div a (K b) (K' b) y) :
    Div a (P.bind K) (Q.bind K') (x + y) :=
  (moment_bind ha ..).trans ((moment_mono _ _ _ h').trans ((moment_const ..).trans_le
    ((mul_le_mul_left h _).trans_eq (by rw [← ex_add, mul_add]))))
theorem Div.each (ha : 1 < a) {n : ℕ} {P Q : Fin n → PMF β} {x : Fin n → ℝ} (h : ∀ i, Div a (P i) (Q i) (x i)) :
    Div a (Common.each n P) (Common.each n Q) (∑ i, x i) :=
  (moment_each ha n P Q).trans ((prod_le_prod' fun i _ => h i).trans_eq (by rw [← ex_sum, mul_sum]))
theorem Div.map (ha : 1 < a) (h : Div a P Q x) (f : β → γ) : Div a (P.map f) (Q.map f) x :=
  (moment_map ha P Q f 1).trans h
theorem Div.triangle (ha : 1 < a) (h : Div (2 * a) P Q x) (h' : Div (2 * a - 1) Q R y) :
    Div a P R ((a - 1 / 2) / (a - 1) * x + y) := by
  have H := holder (fun v => P v ^ (2 * a) * Q v ^ (1 - 2 * a)) (fun v => Q v ^ (2 * a - 1) * R v ^ (1 - (2 * a - 1)))
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have z := fun v => h.zero (v := v) (by linarith)
  simp only [Div, moment, Pi.one_apply, mul_one] at h h' ⊢
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (H.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h (by norm_num))
    (ENNReal.rpow_le_rpow h' (by norm_num))).trans (le_of_eq ?_)))
  · by_cases q : Q v = 0
    · simp [z v q, show 0 < a by linarith]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc, ← mul_assoc (Q v ^ _),
      ← ENNReal.rpow_add _ _ q (Q.apply_ne_top v), show (1 - 2 * a) * (1 / 2) + (2 * a - 1) * (1 - 1 / 2) = 0 by ring,
      ENNReal.rpow_zero, one_mul, show 2 * a * (1 / 2) = a by ring, show (1 - (2 * a - 1)) * (1 - 1 / 2) = 1 - a by ring]
  · have : a - 1 ≠ 0 := by linarith
    rw [ex_rpow, ex_rpow, ← ex_add]; congr 2; field_simp; ring
theorem Div.four {L₀ L₁ L₂ L₃ L₄ : PMF β} {x₀ x₁ x₂ x₃ : ℝ} (ha : 4 ≤ a) (h₀ : Div (4 * a) L₀ L₁ x₀)
    (h₁ : Div (4 * a) L₁ L₂ x₁) (h₂ : Div (4 * a) L₂ L₃ x₂) (h₃ : Div (4 * a) L₃ L₄ x₃) :
    Div a L₀ L₄ ((1 + 1 / a) * (x₀ + x₁ + x₂ + x₃)) := by
  have A := Div.triangle (a := 2 * a) (by linarith) (h₀.lower (by linarith) (by linarith))
    (h₁.lower (by linarith) (by linarith))
  have B := Div.triangle (a := 2 * a - 1) (by linarith) (h₂.lower (by linarith) (by linarith))
    (h₃.lower (by linarith) (by linarith))
  refine (Div.triangle (by linarith) A B).mono (by linarith) ?_
  have n₀ := h₀.nonneg (by linarith)
  have n₁ := h₁.nonneg (by linarith)
  have n₂ := h₂.nonneg (by linarith)
  have n₃ := h₃.nonneg (by linarith)
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  have a2 : 0 < 2 * a - 1 := by linarith
  have f₀ : (a - 1 / 2) / (a - 1) * ((2 * a - 1 / 2) / (2 * a - 1)) ≤ 1 + 1 / a := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity), add_mul, one_div_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ a0]
    nlinarith
  have f₁ : (a - 1 / 2) / (a - 1) ≤ 1 + 1 / a := by
    rw [div_le_iff₀ a1, add_mul, one_div_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ a0]; nlinarith
  have f₂ : (2 * a - 1 - 1 / 2) / (2 * a - 1 - 1) ≤ 1 + 1 / a := by
    rw [div_le_iff₀ (by linarith), add_mul, one_div_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ a0]; nlinarith
  have f₃ : 0 ≤ 1 / a := by positivity
  nlinarith [mul_le_mul_of_nonneg_right f₀ n₀, mul_le_mul_of_nonneg_right f₁ n₁, mul_le_mul_of_nonneg_right f₂ n₂,
    mul_nonneg f₃ n₃]

theorem chain : Chain := fun Q α σ R h h' a L cost F Inv fin p s₀ ha step keep cap le i => by
  have a1 : 0 < a - 1 := by linarith
  have A := ((Hop.Moment.renyi a ha).2.2.2.2 Q α σ R h h' (fun s => (a - 1) * F s) Inv (fun x s i r hr => (keep x s i r hr).1)
    (fun x s i => ?_) fin p s₀ le i).2 ((a - 1) * L) fun t i => by nlinarith [cap t i]
  · refine A.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by rw [sub_nonneg, div_le_one (by linarith)]; linarith), ex_rpow]
    congr 3; field_simp
  · refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) (((moment_const a (h x s) (h' x s) (ex (-((a - 1) * cost x s)))).trans_le
      (mul_le_mul_left (step x s i) _)).trans_eq (by rw [← ex_add, add_neg_cancel, ex_zero]))
    by_cases z : h' x s r = 0
    · simp [(step x s i).zero ha z, show 0 < a by linarith]
    · exact mul_le_mul_right (ex_mono (by nlinarith [(keep x s i r z).2])) _
end Graupel.Proof.Flood
