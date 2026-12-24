import Pingo.Robust.Proof.Design.Met
import Pingo.Robust.Proof.Design.Rotations
import Pingo.Robust.Proof.Attempts.Forges
import Pingo.Game.Numbers
import Pingo.Bound.MainSize
import JointTest.Nonce.Main

/-! # Games 7 to 9 on the three rows, in numbers

Factors are bounded by exponentials, so that the loss is one linear inequality between rationals. -/
set_option exponentiation.threshold 800
noncomputable section
namespace Pingo.Robust.Proof.Design
open Finset Real Common Coin JointTest
open Glaze.Proof (bits_eq_exp bits_169_9 bits_lit)
open Bound.Proof (pow_le_exp eps_sq)

theorem rowsHold : Rows := by unfold Rows; decide

namespace Numbers
theorem row_lines : ∀ r ∈ rows, r.active ≤ 17 ∧ r.f ≤ 8 ∧ ∃ x ∈ Bound.lines, x.1 = r ∧ x.2.lack3 ≤ 196 := by decide

theorem spoilt_le {Γ : Family} {C h} {deal : PMF (Dealt Γ × Pair)} (fits : ∀ d ∈ deal.support, h.Fits C d.1 d.2) :
    spoilt deal (Scores.Good Γ C h) ≤ 1 / 2 ^ 219 := by
  have key : (mean (Common.unif (Rho × Mat)) fun a => mean deal fun d => ind ¬ Scores.Good Γ C h d.1 (a, d.2)) ≤
      mean (Common.unif Mat) fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A := by
    rw [mean_unif_prod]
    exact mean_le _ fun ρ _ => mean_mono _ fun A _ => mean_le _ fun d hd => ind_mono fun hn he => hn ⟨fits d hd, he⟩
  refine (ENNReal.toReal_mono (by simp) (key.trans JointTest.goodMatrices)).trans (le_of_eq ?_)
  simp

theorem one_le_rate {α : Type} {deal : PMF α} {pass : α → Prop} {R : ℝ} (hR : (deal.toOuterMeasure {d | pass d}).toReal * R = 1) :
    1 ≤ R := by
  have a : (deal.toOuterMeasure {d | pass d}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun d => Set.indicator_le_self _ _ d).trans_eq deal.tsum_coe)
  have b := ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})
  have R0 : 0 ≤ R := by
    by_contra n
    linarith [mul_nonpos_of_nonneg_of_nonpos b (not_le.1 n).le]
  linarith [mul_le_of_le_one_left R0 a]

variable {r : Row} {Z t : ℝ} {N : Test.Counts} {q m k n : ℕ}

theorem one_le_k {α : ℝ} : 1 ≤ (figures r Z α t).k := by norm_num [figures, cutFactor, smoothFactor]
theorem k_le {α : ℝ} : (figures r Z α t).k ≤ exp (1.0001 / 2 ^ 85) :=
  le_trans (by norm_num [figures, cutFactor, smoothFactor]) (add_one_le_exp _)

/-- The terms that read no advantage leave room for `2⁻¹⁵⁰`. -/
theorem free_le {α : ℝ} (ha : r.active ≤ 17) (hf : r.f ≤ 8) (c : Capped r N q m k n) (t0 : 0 ≤ t)
    (ht : t ≤ Glaze.Terms.bits 352 + r.f * 2 ^ (-169.9 : ℝ)) : 1 / 2 ^ 219 + (freshTerm (figures r Z α t) N q m +
      N.a * (figures r Z α t).k ^ (figures r Z α t).h * (figures r Z α t).tail) ≤ 2 ^ (-94.8 : ℝ) - 1 / 2 ^ 150 := by
  obtain ⟨a, -, L, c1, c2, -⟩ := c
  have a : (N.a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have c1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast c1
  have c2 : (m : ℝ) ≤ 2 ^ 80 := by exact_mod_cast c2
  have act : (r.active : ℝ) ≤ 17 := by exact_mod_cast ha
  have f : (r.f : ℝ) ≤ 8 := by exact_mod_cast hf
  have k0 := zero_le_one.trans (one_le_k (r := r) (Z := Z) (t := t) (α := α))
  have k2 : (figures r Z α t).k ≤ 2 := by norm_num [figures, cutFactor, smoothFactor]
  have kh : (figures r Z α t).k ^ r.active ≤ 1.0001 :=
    (pow_le_exp k0 k_le _).trans ((exp_le_exp.2 (show _ ≤ 0.00001 by linarith)).trans
      ((Game.exp_le_cubic (by norm_num) (by norm_num)).trans (by norm_num)))
  have far : (2 : ℝ) ^ 700 ≤ 2 ^ 6000 := pow_le_pow_right₀ one_le_two (by norm_num)
  have fr : freshTerm (figures r Z α t) N q m ≤ 1 / 2 ^ 400 := by
    rw [freshTerm, L]
    generalize (2 : ℝ) ^ 6000 = F at far
    calc _ ≤ ((2 ^ 180 : ℝ) + 2 ^ 13 * (((2 ^ 18 : ℕ) : ℝ) + 2) * (2 ^ 80 + 2)) * 2 ^ 72 * 2 / 2 ^ 700 := by gcongr
      _ ≤ _ := by norm_num
  have t1 : t ≤ 1 / 2 ^ 352 + 8 * (0.536 / 2 ^ 169) := ht.trans (add_le_add (bits_lit 352).le (by gcongr; exact bits_169_9))
  have p : N.a * (figures r Z α t).k ^ r.active * t ≤ 2 ^ 72 * 1.0001 * (1 / 2 ^ 352 + 8 * (0.536 / 2 ^ 169)) := by gcongr
  have low : 18.37 / 2 ^ 99 ≤ (2 : ℝ) ^ (-94.8 : ℝ) := by
    rw [show (-94.8 : ℝ) = -90.8 + -(4 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two ((4 : ℕ) : ℝ), rpow_natCast]
    linarith [Game.low_90_8]
  change _ + (_ + N.a * (figures r Z α t).k ^ r.active * t) ≤ _ - _
  linarith

/-- The term that carries the advantage, at the order 26,900. -/
theorem carried_le {R x y : ℝ} (ha : r.active ≤ 17) (c : Capped r N q m k n) (hZ : 1 ≤ Z) (lack : 2 ^ 72 * (Z - 1) ≤ 0.19651) (R1 : 1 ≤ R)
    (x0 : 0 ≤ x) (hx : x + 1 / 2 ^ 152 ≤ y) : let n := figures r Z 26900 t
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) *
      (loopFactor n N.L ^ N.a * R * (x + (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α) ≤ 2 ^ (0.302 : ℝ) * R * y := by
  intro n
  obtain ⟨a, s, L, c1, c2, -⟩ := c
  have a : (N.a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have s : (N.s : ℝ) ≤ 2 ^ 64 := by exact_mod_cast s
  have c1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast c1
  have c2 : (m : ℝ) ≤ 2 ^ 80 := by exact_mod_cast c2
  have act : (r.active : ℝ) ≤ 17 := by exact_mod_cast ha
  obtain ⟨l1, l2⟩ : 1 ≤ loopFactor n (2 ^ 18) ∧ loopFactor n (2 ^ 18) ≤ exp (20 / 2 ^ 108) := Game.loop_range r Z 26900 t ha
  have hy : 1 / 2 ^ 192 ≤ y := by linarith
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have u0 : 0 < R * y := by positivity
  have hl : -192 * log 2 ≤ log (R * y) := by
    rw [le_log_iff_exp_le u0, ← bits_eq_exp, bits_lit]; exact hy.trans (le_mul_of_one_le_left y0.le R1)
  have k0 : 0 ≤ n.k := zero_le_one.trans one_le_k
  have f1 : (Z * n.k ^ r.active) ^ N.a ≤ exp (0.19651 + 17 * (1.0001 / 2 ^ 13)) := by
    have z : Z ≤ exp (Z - 1) := by linarith [add_one_le_exp (Z - 1)]
    have g := mul_le_mul z (pow_le_exp k0 k_le r.active) (by positivity) (exp_pos _).le
    rw [← exp_add] at g
    refine (pow_le_exp (mul_nonneg (by linarith) (by positivity)) g _).trans (exp_le_exp.2 ?_)
    have := mul_le_mul a act (Nat.cast_nonneg _) (by norm_num)
    have := mul_le_mul_of_nonneg_right a (sub_nonneg.2 hZ)
    linarith
  have f2 : 0.51 * 26900 * eps ^ 2 * N.s ≤ 0.004958 := by
    have := eps_sq
    calc _ ≤ (0.51 : ℝ) * 26900 * (0.7579 / 2 ^ 85) * 2 ^ 64 := by gcongr
      _ ≤ _ := by norm_num
  have f3 : ((q : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * m + 4) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 152 := by
    calc _ ≤ ((2 ^ 180 : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * 2 ^ 80 + 4) ^ 2 / 2 ^ 513 := by gcongr
      _ ≤ _ := by norm_num
  have f4 : loopFactor n (2 ^ 18) ^ N.a * R * (x + ((q : ℝ) + 2 ^ 8 * (((2 ^ 18 : ℕ) : ℝ) + 2) * m + 4) ^ 2 / 2 ^ 513) ≤
      exp (0.00001 + log (R * y)) := by
    have g := (pow_le_exp (zero_le_one.trans l1) l2 N.a).trans (exp_le_exp.2 (show _ ≤ 0.000001 by linarith))
    have e : 1.000001 ≤ exp 0.000001 := by linarith [add_one_le_exp (0.000001 : ℝ)]
    calc _ ≤ exp 0.000001 * R * (exp 0.000001 * y) := by
          refine mul_le_mul (by gcongr) (le_trans (by linarith) (mul_le_mul_of_nonneg_right e y0.le)) (by positivity) (by positivity)
      _ = exp (0.000001 + 0.000001) * (R * y) := by rw [exp_add]; ring
      _ ≤ _ := by rw [exp_add 0.00001, exp_log u0]; gcongr; norm_num
  have f5 := rpow_le_rpow (by positivity) f4 (show (0 : ℝ) ≤ 1 - 1 / 26900 by norm_num)
  rw [← exp_mul] at f5
  have f6 := mul_le_mul (mul_le_mul f1 (exp_le_exp.2 f2) (exp_pos _).le (exp_pos _).le) f5 (by positivity) (by positivity)
  rw [← exp_add, ← exp_add, ← Game.moment_eq r Z t (by norm_num)] at f6
  rw [L]
  refine le_trans f6 ?_
  rw [mul_assoc, rpow_def_of_pos two_pos]
  conv_rhs => rw [← exp_log u0, ← exp_add]
  rw [exp_le_exp]
  linarith [log_two_gt_d9, log_two_lt_d9]

/-- The claim in numbers, with room in the additive term. -/
theorem sharp {Γ : Family} {C h some} {N : Test.Counts} {q m k n : ℕ} {deal : PMF (Dealt Γ × Pair)} {pass R y}
    {A : Player (test Γ C h some k n)} (hr : Γ.row ∈ rows) (hC : #C ≤ Γ.row.f)
    (hR : Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ))) (fits : ∀ d ∈ deal.support, pass d → h.Fits C d.1 d.2)
    (rate : (deal.toOuterMeasure {d | pass d}).toReal * R = 1) (cap : Capped Γ.row N q m k n) (calls : A.Calls q m)
    (key : keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger exponents N A) ≤ y) :
    forgery exponents N (given deal pass) A ≤ 2 ^ (-94.8 : ℝ) - 1 / 2 ^ 150 + 2 ^ (0.302 : ℝ) * R * (y + 1 / 2 ^ 152) := by
  have row := (rowsHold.2 _ hr).1
  obtain ⟨a17, f8, x, hx, e, l196⟩ := row_lines _ hr
  obtain ⟨lacks, tails⟩ := fromRotations Γ C row hC hR
  obtain ⟨z1, z2⟩ := Bound.rowLack x hx
  obtain ⟨p1, p2⟩ := Game.Looped.depthsHold.2.2 k n cap.2.2.2.2.2.2
  have b118 : Glaze.Terms.bits 118 = 2⁻¹ ^ 118 := by rw [bits_lit, one_div, inv_pow]
  have l196 : (x.2.lack3 : ℝ) ≤ 196 := by exact_mod_cast l196
  rw [e] at z1 z2
  rw [b118] at z2
  have p : (0 : ℝ) < 2⁻¹ ^ 118 := by positivity
  have t0 : 0 ≤ Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ) := by unfold Scores.rowTail; positivity
  set Z := Scores.rowZ Γ.row + 2⁻¹ ^ 118
  have hZ : 1 ≤ Z := z1.trans (le_add_of_nonneg_right p.le)
  have mt := met Γ C h some Z 26900 _ k n row hC hZ (by norm_num) (by norm_num) t0 lacks tails hR.own cap.2.2.2.2.2.1
    (lt_of_lt_of_le (by positivity) cap.2.2.2.2.2.2)
  have F := forges _ exponents _ _ N deal pass R A q m mt (by rw [cap.2.2.1]; norm_num) rate calls
  have p0 : deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  have sp := spoilt_le (deal := given deal pass) fun d hd => fits d (support_given_subset hd) (given_passes p0 hd)
  have lack : 2 ^ 72 * (Z * Looped.price k n - 1) ≤ 0.19651 := by
    have := mul_le_mul_of_nonneg_left p2 (zero_le_one.trans hZ)
    linarith
  refine F.trans ((add_le_add sp le_rfl).trans ?_)
  rw [bound, ← add_assoc]
  exact add_le_add (free_le a17 f8 cap t0 (add_le_add (Bound.rowTail _ row) le_rfl))
    (carried_le a17 cap (one_le_mul_of_one_le_of_one_le hZ p1) lack (one_le_rate rate) ENNReal.toReal_nonneg (add_le_add key le_rfl))

end Numbers

theorem inNumbers : InNumbers := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hC hR fits rate cap calls _ key =>
  (Numbers.sharp hr hC hR fits rate cap calls key).trans (add_le_add (sub_le_self _ (by positivity)) le_rfl)

end Pingo.Robust.Proof.Design
