import Ml87.Pingo.Rate.Proof.Shape
import Ml87.Pingo.Rate.Proof.Base.Rate.Program
import Ml87.Pingo.Rate.Proof.Base.Rate.Shift
import Ml87.Pingo.Rate.Proof.Base.Rate.Waves
import Ml87.Pingo.Rate.Proof.Base.Common.Tools.NormSpectral
/-! # The program passes if the ideal values pass with a margin -/
noncomputable section
namespace Ml87.Pingo.Rate
open Finset hiding val
open _root_.Pingo Real Common Common.Negacyclic Coin Glaze.Proof
open Pingo.Relation hiding varpi_pos
open Squares hiding value_kappa first_iff
open _root_.Pingo.Rate
open Common.Spectrum hiding wave energy_nonneg

/-- `Γ` at 128 roots, one of each conjugate pair. -/
def spectrum (r : Row × ℕ) (y : Fin 15 → Fin 256 → ℝ) (k : Fin 128) : ℝ :=
  ∑ j, ‖Glaze.value (y j) (k.castLE (by omega))‖ ^ 2 / variance r (decide (7 ≤ j.val))
/-- `ϖ²/(1 - ω²)`. -/
def gain (r : Row × ℕ) : ℝ := varpi ^ 2 / (1 - reserve r)

variable {r : Row × ℕ} {x : Fin 15 → Fin 256 → ℤ} {D : ℤ}
theorem var_pos (h : Wide r) (p : Bool) : (0 : ℝ) < variance r p := by exact_mod_cast variance_pos h p
theorem spectrum_nonneg (h : Wide r) (y : Fin 15 → Fin 256 → ℝ) (k : Fin 128) : 0 ≤ spectrum r y k :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (var_pos h _).le
theorem sum_spectrum (y : Fin 15 → Fin 256 → ℝ) :
    ∑ k, spectrum r y k = 128 * ∑ j, (∑ t, y j t ^ 2) / variance r (decide (7 ≤ j.val)) := by
  unfold spectrum
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_div, ← mul_div_assoc, ← Spectral.parseval128]
  simp only [value_eq, Fin.val_castLE]
theorem root_add (h : Wide r) (y z : Fin 15 → Fin 256 → ℝ) (k : Fin 128) :
    √(spectrum r (y + z) k) ≤ √(spectrum r y k) + √(spectrum r z k) := by
  have e (y : Fin 15 → Fin 256 → ℝ) : √(spectrum r y k) = Spectral.l2 fun j =>
      Glaze.value (y j) (k.castLE (by omega)) / (√(variance r (decide (7 ≤ j.val))) : ℝ) := by
    simp only [spectrum, Spectral.l2, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_sqrt (var_pos h _).le]
  rw [e, e, e]
  refine le_of_eq_of_le (congrArg _ (funext fun j => ?_)) (Spectral.l2_add _ _)
  simp only [Glaze.value, Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, add_div]

theorem gamma_val (hD : 0 < D) (k : Fin 128) :
    val (fun t => gamma r x D (t.castLE (by omega))) k = spectrum r (fun j t => x j t / D) k := by
  rw [show (k : ℕ) = (k.castLE (by omega) : Fin 256) from rfl, ← value_whole, whole_of_conj conj_gamma, value_re, spectrum]
  simp only [gamma, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e2 : Glaze.value (fun t => (x i t : ℝ) / D) (k.castLE (by omega)) = Glaze.value (lift (x i)) (k.castLE (by omega)) / D := by
    unfold Glaze.value
    rw [sum_div]
    exact sum_congr rfl fun k _ => by push_cast; ring
  simp only [div_mul_eq_mul_div]
  rw [← sum_div, ← value_re, value_gram, Complex.ofReal_re, e2, norm_div, div_pow, div_div, Rate.scale, Complex.norm_intCast, sq_abs]
theorem gamma_zero : 128 * gamma r x D 0 = ∑ k, spectrum r (fun j t => x j t / D) k := by
  rw [sum_spectrum, gamma]
  simp only [gram_zero, div_pow, ← sum_div, div_div, Rate.scale]

theorem gain_mem (hw : Wide r) (hω : reserve r ≤ 1 / 2) : 36 * 10 ^ 12 ≤ gain r ∧ gain r ≤ 74 * 10 ^ 12 := by
  obtain ⟨a, b⟩ := varpi_mem
  have ω := reserve_mem hw
  rw [gain, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> nlinarith [ω.1]

/-- The goal lies within 0.11 of its ideal value. -/
theorem goal_near (hw : Wide r) (hω : reserve r ≤ 1 / 2) (hD : 0 < D) (top : ∀ k, spectrum r (fun j t => x j t / D) k ≤ 0.0075)
    (k : Fin 128) : |goal r x D k / 2 ^ 32 - max √(gain r * spectrum r (fun j t => x j t / D) k) (2⁻¹ ^ 10 * varpi)| ≤ 0.11 := by
  obtain ⟨n0, n1⟩ := gain_mem hw hω
  have g0 : 0 ≤ gamma r x D 0 := (abs_nonneg _).trans (gamma_le hw hD 0)
  have g1 : 128 * gamma r x D 0 ≤ 0.96 := by
    rw [gamma_zero]; exact (sum_le_card_nsmul _ _ _ fun k _ => top k).trans_eq (by simp; norm_num)
  have low := load_roots (x := x) hw hD k
  have h1 := atRoots_near (load r x D) k (M := 2 ^ 120 * gamma r x D 0 + 2) (by positivity) fun t _ => by
    have a1 := abs_le.1 (load_near (x := x) hw hD t)
    have a2 := abs_le.1 (gamma_le (x := x) hw hD (t.castLE (by omega)))
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 : |val (fun t => load r x D t) k - 2 ^ 120 * val (fun t => gamma r x D (t.castLE (by omega))) k| ≤ 512 := by
    rw [val, val, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * 2) fun t _ => ?_).trans_eq (by simp; norm_num))
    rw [← mul_assoc (2 ^ 120 : ℝ), ← sub_mul, abs_mul, abs_mul]
    refine mul_le_mul (load_near hw hD t) ?_ (by positivity) zero_le_two
    have : |wave k t| ≤ 1 := abs_cos_le_one _
    split_ifs <;> simp <;> linarith
  have h3 : 2 ^ 120 * ((atRoots (load r x D) k / 2 ^ 120 : ℤ) : ℝ) ≤ atRoots (load r x D) k := by
    exact_mod_cast (by omega : 2 ^ 120 * (atRoots (load r x D) k / 2 ^ 120) ≤ atRoots (load r x D) k)
  obtain ⟨p0, p1⟩ := le_goal (x := x) (D := D) hw k
  have floor : 2 ^ 22 * varpi ≤ goal r x D k := (Int.le_ceil _).trans (Int.cast_le.2 (le_max_right _ _))
  rw [gamma_val hD] at low h2
  have Γ0 := spectrum_nonneg hw (fun j t => x j t / D) k
  have Γ1 := top k
  clear top
  generalize spectrum r (fun j t => x j t / D) k = Γ at *
  have s0 := sqrt_nonneg (gain r * Γ)
  have s1 := sq_sqrt (show 0 ≤ gain r * Γ by positivity)
  have up : ((atRoots (load r x D) k / 2 ^ 120 + 512 : ℤ) : ℝ) ≤ 2 ^ 120 * Γ + 1026 := by
    rw [Int.cast_add]
    have := (abs_le.1 h1).2; have := (abs_le.1 h2).2
    norm_num at *; linarith
  have ω := sub_pos.2 (reserve_mem hw).2
  have p0 : (0 : ℝ) ≤ goal r x D k := by exact_mod_cast p0
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, max_le_iff]
    refine ⟨(abs_le_of_sq_le_sq' ?_ (add_nonneg (div_nonneg p0 (by positivity)) (by norm_num))).2, by linarith⟩
    have p2 : (atRoots (load r x D) k / 2 ^ 120 + 512 : ℤ) * gain r ≤ 2 ^ 56 * goal r x D k ^ 2 := by
      rw [gain, ← mul_div_assoc, div_le_iff₀ ω]; linarith
    have p3 := mul_le_mul_of_nonneg_right (show 2 ^ 120 * Γ - 1 ≤ _ from le_trans (by linarith) low) (by linarith : 0 ≤ gain r)
    rw [s1]
    nlinarith
  · rw [sub_le_iff_le_add', div_le_iff₀ (by positivity), goal, Int.cast_max, max_le_iff]
    have m1 := le_max_left √(gain r * Γ) (2⁻¹ ^ 10 * varpi)
    have m2 := le_max_right √(gain r * Γ) (2⁻¹ ^ 10 * varpi)
    generalize max √(gain r * Γ) (2⁻¹ ^ 10 * varpi) = m at m1 m2 ⊢
    refine ⟨?_, by have := Int.ceil_lt_add_one (2 ^ 22 * varpi); norm_num at this m2 ⊢; linarith⟩
    have b1 : (⌈varpi ^ 2 / (1 - reserve r)⌉ : ℝ) ≤ gain r + 1 := (Int.ceil_lt_add_one _).le
    have b0 : 0 ≤ ⌈varpi ^ 2 / (1 - reserve r)⌉ := Int.ceil_nonneg (by positivity)
    have A0 := le_max_right (atRoots (load r x D) k / 2 ^ 120 + 512) 0
    have A1 : ((max (atRoots (load r x D) k / 2 ^ 120 + 512) 0 : ℤ) : ℝ) ≤ 2 ^ 120 * Γ + 1026 := by
      rw [Int.cast_max]; exact max_le up (by rw [Int.cast_zero]; linarith)
    generalize max (atRoots (load r x D) k / 2 ^ 120 + 512) 0 = A, ⌈varpi ^ 2 / (1 - reserve r)⌉ = b at *
    have X0 : 0 ≤ A * b / 2 ^ 56 := Int.ediv_nonneg (mul_nonneg A0 b0) (by norm_num)
    have X1 : 2 ^ 56 * (isqrt (A * b / 2 ^ 56) : ℝ) ^ 2 ≤ A * b := by
      exact_mod_cast (by have := isqrt_sq_le X0; omega : 2 ^ 56 * isqrt (A * b / 2 ^ 56) ^ 2 ≤ A * b)
    have X2 := mul_le_mul A1 b1 (by exact_mod_cast b0) (by linarith)
    have X3 : (isqrt (A * b / 2 ^ 56) : ℝ) ≤ (√(gain r * Γ) + 0.1) * 2 ^ 32 :=
      (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
    push_cast
    linarith

/-- `κ` at the roots is the goal, plus a common shift, plus a small error. -/
theorem shaped_near (top : ∀ k, |(goal r x D k : ℝ)| ≤ 2 ^ 52) : ∃ (Δ : ℝ) (E : Fin 128 → ℝ), |Δ| ≤ 91 ∧ rms E ≤ 7.99 ∧
    ∀ k : Fin 128, val (fun t => shaped r x D t) k = goal r x D k / 2 ^ 32 + Δ + E k := by
  set c := fun t : Fin 128 => (∑ k, goal r x D k / 2 ^ 32 * wave k t) / 128 with hc
  have near : ∀ t, |draft r x D t - c t| ≤ 0.5001 := fun t => by
    have a1 : |fromRoots (goal r x D) t - 2 ^ 159 * c t| ≤ 128 * (2 ^ 52 * (1 / 2)) := by
      rw [hc, fromRoots, Int.cast_sum, ← mul_div_assoc, mul_sum, sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 52 * (1 / 2)) fun k _ => ?_).trans_eq (by simp))
      have : |(cosine ((2 * k + 1) * t) : ℝ) - 2 ^ 120 * wave k t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
      refine le_of_eq_of_le ?_ (mul_le_mul (top k) this (abs_nonneg _) (by positivity))
      rw [← abs_mul, Int.cast_mul]; congr 1; ring
    have a2 : (2 : ℝ) ^ 159 * draft r x D t ≤ fromRoots (goal r x D) t + 2 ^ 158 ∧
        (fromRoots (goal r x D) t : ℝ) ≤ 2 ^ 159 * draft r x D t + 2 ^ 158 := by
      exact_mod_cast (by unfold draft; omega : 2 ^ 159 * draft r x D t ≤ fromRoots (goal r x D) t + 2 ^ 158 ∧
        fromRoots (goal r x D) t ≤ 2 ^ 159 * draft r x D t + 2 ^ 158)
    rw [abs_le] at a1 ⊢
    norm_num at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  set E := fun k : Fin 128 => val (fun t => draft r x D t - c t) k
  have hE : rms E ≤ 7.99 := rms_le (by norm_num) (by
    rw [val_sq, ← add_sum_erase _ _ (mem_univ 0), if_pos rfl]
    have b := fun t => sq_le_sq' (abs_le.1 (near t)).1 (abs_le.1 (near t)).2
    have := sum_le_card_nsmul (univ.erase (0 : Fin 128)) (fun t => (if t = 0 then 1 else 2) * (draft r x D t - c t) ^ 2)
      (2 * 0.5001 ^ 2) fun t ht => by rw [if_neg (ne_of_mem_erase ht)]; linarith [b t]
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have := b 0
    norm_num at *; linarith)
  have split : ∀ k : Fin 128, val (fun t => draft r x D t) k = goal r x D k / 2 ^ 32 + E k := fun k => by
    rw [← val_back (fun k => goal r x D k / 2 ^ 32) k, ← val_add]; simp only [hc, add_sub_cancel]
  have small : ∀ t, |(draft r x D t : ℝ)| ≤ 2 ^ 21 := fun t => by
    have : |c t| ≤ 2 ^ 20 := by
      rw [hc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), div_le_iff₀ (by norm_num)]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 20) fun k _ => ?_).trans_eq (by simp; norm_num))
      have : |wave k t| ≤ 1 := abs_cos_le_one _
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32)]
      refine (mul_le_of_le_one_right (by positivity) this).trans ?_
      rw [div_le_iff₀ (by positivity)]; linarith [top k]
    have h := abs_le.1 (near t); rw [abs_le] at this ⊢
    constructor <;> linarith [h.1, h.2, this.1, this.2]
  have term : ∀ k, |goal r x D k - atRoots (draft r x D) k / 2 ^ 88| ≤ 181 * 2 ^ 31 := fun k => by
    have a1 := abs_le.1 (atRoots_near (draft r x D) k (M := 2 ^ 21) (by positivity) fun t _ => small t)
    have a2 := abs_le.1 (abs_le_rms E k)
    rw [split] at a1
    have a3 : 2 ^ 88 * goal r x D k - 180.9 * 2 ^ 119 ≤ (atRoots (draft r x D) k : ℝ) ∧
        (atRoots (draft r x D) k : ℝ) ≤ 2 ^ 88 * goal r x D k + 180.9 * 2 ^ 119 := by
      norm_num at a1 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have a4 : 10 * 2 ^ 88 * goal r x D k - 1809 * 2 ^ 119 ≤ 10 * atRoots (draft r x D) k ∧
        10 * atRoots (draft r x D) k ≤ 10 * 2 ^ 88 * goal r x D k + 1809 * 2 ^ 119 := by
      constructor <;> (rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [a3.1, a3.2])
    rw [abs_le]; omega
  have h2 := (abs_le.1 (term 0)).1.trans (le_sup' (fun k => goal r x D k - atRoots (draft r x D) k / 2 ^ 88) (mem_univ 0))
  have h2' := sup'_le univ_nonempty (fun k => goal r x D k - atRoots (draft r x D) k / 2 ^ 88) fun k _ => (abs_le.1 (term k)).2
  set Δ := (univ.sup' univ_nonempty (fun k => goal r x D k - atRoots (draft r x D) k / 2 ^ 88) + 2 ^ 32) / 2 ^ 32 with hΔ
  refine ⟨Δ, E, by exact_mod_cast (by rw [abs_le]; omega : |Δ| ≤ 91), hE, fun k => ?_⟩
  rw [add_right_comm, ← split]
  simp only [val, shaped, ← hΔ]
  push_cast
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  simp [wave]

/-- A common shift of at most 91 and an error of root mean square at most 9.32 cost 1,262 in the level. -/
theorem stat_shift {n e : Fin 128 → ℝ} {Δ B : ℝ} (n0 : ∀ k, 0 ≤ n k) (hΔ : |Δ| ≤ 91) (he : rms e ≤ 9.32) (B0 : 0 ≤ B)
    (h : stat 60 54.9 (fun k => n k ^ 2) ≤ B ^ 2) : stat 60 54.9 (fun k => (n k + Δ + e k) ^ 2) ≤ (B + 1262) ^ 2 := by
  have top := top_le B0 h
  rw [stat_sq] at h ⊢
  set μ := rms n
  set D := rms fun k => n k ^ 2 - μ ^ 2
  have μ0 : 0 ≤ μ := rms_nonneg _
  have e0 := rms_nonneg e
  have a1 : rms (fun k => n k + Δ + e k) ≤ μ + 100.32 := by
    have := rms_add (fun k => n k + Δ) e
    have := rms_add n fun _ => Δ
    have := rms_bound (f := fun _ => Δ) fun _ => hΔ
    linarith
  set s := rms fun k => n k - μ
  have s0 : 0 ≤ s := rms_nonneg _
  have a2 : s ^ 2 ≤ D := by
    have := dot_le (fun k => |n k ^ 2 - μ ^ 2|) fun _ => 1
    have e1 : rms (fun k => |n k ^ 2 - μ ^ 2|) = D := by simp only [rms, sq_abs, D]
    have e2 : rms (fun _ => 1) = 1 := by simp [rms]
    rw [e1, e2] at this
    rw [rms_sq, div_le_iff₀ (by norm_num)]
    refine (sum_le_sum fun k _ => ?_).trans (this.trans_eq (by ring))
    rw [mul_one, sq_sub_sq, abs_mul, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [n0 k, le_abs_self (n k + μ)], by linarith [le_abs_self (n k + μ)]⟩)
      (abs_nonneg _)
  have a3 : rms (fun k => (n k + Δ + e k) ^ 2 - rms (fun k => n k + Δ + e k) ^ 2) ≤ D + 182 * s + (0.91 * B + 300) * 9.32 := by
    rw [rms_sq]
    refine (rms_centre _ (μ ^ 2 + 2 * Δ * μ + Δ ^ 2)).trans ?_
    have e1 : ∀ k, (n k + Δ + e k) ^ 2 - (μ ^ 2 + 2 * Δ * μ + Δ ^ 2) =
      n k ^ 2 - μ ^ 2 + 2 * Δ * (n k - μ) + (2 * n k + 2 * Δ + e k) * e k := fun k => by ring
    simp only [e1]
    have b1 := rms_add (fun k => n k ^ 2 - μ ^ 2 + 2 * Δ * (n k - μ)) fun k => (2 * n k + 2 * Δ + e k) * e k
    have b2 := rms_add (fun k => n k ^ 2 - μ ^ 2) fun k => 2 * Δ * (n k - μ)
    have b3 := rms_mul (f := fun _ => 2 * Δ) (g := fun k => n k - μ) (a := 182) fun _ => by rw [abs_mul, abs_two]; linarith
    have b4 := rms_mul (f := fun k => 2 * n k + 2 * Δ + e k) (g := e) (a := 0.91 * B + 300) fun k => by
      have := abs_le.1 (top k); have := abs_le.1 hΔ; have := abs_le.1 (abs_le_rms e k)
      rw [abs_le]; constructor <;> linarith
    have b5 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 0.91 * B + 300)
    linarith
  have a4 : 12038.4 * μ + 9991.8 * s ≤ 2057.7 * B := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (60 * 9991.8 * μ - 54.9 * 12038.4 * s), sq_nonneg μ, sq_nonneg s]
  have a5 := pow_le_pow_left₀ (rms_nonneg _) a1 2
  nlinarith

/-- **The margin.** Let the rest `x̂/D` differ from `y` by a vector `z` of small energy, and let the ideal values for `y` pass at the level
`B̃ - 1262`. Then the test of the program passes. -/
theorem spread_of_ideal (hw : Wide r) (hω : reserve r ≤ 1 / 2) (hr : dev r.1 ≤ 0.17) (hD : 0 < D) {y z : Fin 15 → Fin 256 → ℝ}
    (e : (fun j t => (x j t : ℝ) / D) = y + z) (small : gain r * ∑ k, spectrum r z k ≤ 128 * 1.22 ^ 2) (room : 1262 ≤ r.1.Bt)
    (h : gain r * stat 60 54.9 (fun k => max (spectrum r y k) (2⁻¹ ^ 20 * (1 - reserve r))) ≤ (r.1.Bt - 1262) ^ 2) :
    Spread r.1 (shaped r x D) := by
  obtain ⟨n0, n1⟩ := gain_mem hw hω
  obtain ⟨ϖ0, ϖ1⟩ := varpi_mem
  have N0 : 0 ≤ gain r := by linarith
  have ω := sub_pos.2 (reserve_mem hw).2
  have B0 : (0 : ℝ) ≤ r.1.Bt - 1262 := sub_nonneg.2 (by exact_mod_cast room)
  have B1 : (r.1.Bt : ℝ) ≤ 1028700 := by exact_mod_cast bt_le hr
  set n := fun k => max √(gain r * spectrum r y k) (2⁻¹ ^ 10 * varpi) with hn
  have n0' : ∀ k, 0 ≤ n k := fun k => le_max_of_le_left (sqrt_nonneg _)
  have sq : ∀ k, n k ^ 2 = gain r * max (spectrum r y k) (2⁻¹ ^ 20 * (1 - reserve r)) := fun k => by
    have e : gain r * (2⁻¹ ^ 20 * (1 - reserve r)) = (2⁻¹ ^ 10 * varpi) ^ 2 := by rw [gain]; field_simp
    rw [mul_max_of_nonneg _ _ N0, e, ← sq_sqrt (mul_nonneg N0 (spectrum_nonneg hw y k))]
    exact (pow_left_monotoneOn (n := 2)).map_max (sqrt_nonneg _) (show (0 : ℝ) ≤ 2⁻¹ ^ 10 * varpi by positivity)
  have pass : stat 60 54.9 (fun k => n k ^ 2) ≤ (r.1.Bt - 1262) ^ 2 := by
    refine le_of_eq_of_le ?_ h
    simp only [sq, stat, ← mul_sum, mul_div_assoc, ← mul_sub, mul_pow]
    rw [sqrt_mul (sq_nonneg _), sqrt_sq N0]; ring
  set w := fun k => √(gain r * spectrum r z k)
  have hw' : rms w ≤ 1.22 := rms_le (by norm_num) (by
    simp only [w, fun k => sq_sqrt (mul_nonneg N0 (spectrum_nonneg hw z k)), ← mul_sum]; exact small)
  have move : ∀ k, |√(gain r * spectrum r (y + z) k) - √(gain r * spectrum r y k)| ≤ w k := fun k => by
    have a1 := root_add hw y z k
    have a2 := root_add hw (y + z) (-z) k
    rw [add_neg_cancel_right, show spectrum r (-z) k = spectrum r z k by simp [spectrum, Glaze.value]] at a2
    simp only [w, sqrt_mul N0, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (sqrt_nonneg _)
  have high : ∀ k, √(gain r * spectrum r (y + z) k) ≤ 517500 := fun k => by
    have a1 := (abs_le.1 (top_le B0 pass k)).2
    have a2 := (abs_le.1 (abs_le_rms w k)).2
    have a3 := (abs_le.1 (move k)).2
    have a4 : √(gain r * spectrum r y k) ≤ n k := le_max_left _ _
    linarith
  have near := goal_near (x := x) hw hω hD fun k => by
    have a1 := (sqrt_le_left (by norm_num)).1 (high k)
    have a2 := spectrum_nonneg hw (y + z) k
    rw [e]; nlinarith
  rw [e] at near
  obtain ⟨Δ, E, hΔ, hE, split⟩ := shaped_near (r := r) (x := x) (D := D) fun k => by
    have a1 := abs_le.1 (near k)
    have a2 : max √(gain r * spectrum r (y + z) k) (2⁻¹ ^ 10 * varpi) ≤ 517500 := max_le (high k) (by linarith)
    have a3 : 0 ≤ max √(gain r * spectrum r (y + z) k) (2⁻¹ ^ 10 * varpi) := le_max_of_le_left (sqrt_nonneg _)
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
  have := stat_shift (e := fun k => E k + (goal r x D k / 2 ^ 32 - n k)) n0' hΔ (by
    have a1 := rms_add E fun k => goal r x D k / 2 ^ 32 - n k
    have a2 := rms_add (fun _ => 0.11) w
    have a3 := rms_bound (f := fun _ => 0.11) (a := 0.11) fun _ => by norm_num
    have a4 : rms (fun k => goal r x D k / 2 ^ 32 - n k) ≤ rms fun k => 0.11 + w k :=
      sqrt_le_sqrt (div_le_div_of_nonneg_right (sum_le_sum fun k _ => sq_le_sq.2 (le_trans (by
        have b1 := abs_le.1 (near k)
        have b2 := abs_le.1 ((abs_max_sub_max_le_abs _ _ (2⁻¹ ^ 10 * varpi)).trans (move k))
        simp only [hn, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]) (le_abs_self _))) (by norm_num))
    linarith) B0 pass
  rw [spread_iff, stat_fold fun j => by rw [squares, squares, val_rev]]
  rw [sub_add_cancel] at this
  refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) this
  rw [squares, Fin.val_castLE, split]; ring
end Ml87.Pingo.Rate
