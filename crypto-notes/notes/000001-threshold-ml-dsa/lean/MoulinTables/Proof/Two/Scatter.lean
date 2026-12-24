import MoulinTables.Statement.Two.Numbers
import MoulinCores.Proof.Join.Figures
import Common.Tools.SpectrumRound
import Common.Tools.GaussVec

/-! # Hoeffding's bounds for scaled pieces -/
noncomputable section
namespace MoulinTables.Scatter
open Common Finset Real Classical
open scoped ENNReal
variable {α β : Type}

/-- The exponential moments of `g` are those of a sum of centred terms whose squared ranges sum to `w`. -/
def Sub (μ : PMF α) (g : α → ℝ) (w : ℝ) : Prop := ∀ t : ℝ, mean μ (fun a => .ofReal (exp (t * g a))) ≤ .ofReal (exp (t ^ 2 * w / 8))

namespace Sub
variable {μ : PMF α} {g : α → ℝ} {w w' : ℝ}
theorem mono (h : Sub μ g w) (l : w ≤ w') : Sub μ g w' := fun t => (h t).trans (ENNReal.ofReal_le_ofReal (by gcongr))
theorem scale (h : Sub μ g w) (k : ℝ) : Sub μ (fun a => k * g a) (k ^ 2 * w) := fun t => by
  simpa only [mul_assoc, mul_pow] using h (t * k)
theorem congr {g' : α → ℝ} (h : Sub μ g w) (e : ∀ a, g' a = g a) : Sub μ g' w := by rw [funext e]; exact h
theorem pair [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {g : α → ℝ} {g' : β → ℝ} (h : Sub (unif α) g w) (h' : Sub (unif β) g' w') :
    Sub (unif (α × β)) (fun x => g x.1 + g' x.2) (w + w') := fun t => by
  rw [mean_unif_prod]
  simp only [mul_add, exp_add, add_div, ENNReal.ofReal_mul (exp_pos _).le, mean_mul]
  simp only [mul_comm _ (mean (unif β) _), mean_mul]
  rw [mul_comm]
  exact mul_le_mul' (h t) (h' t)
theorem pi [Fintype α] [Nonempty α] {n : ℕ} {g : Fin n → α → ℝ} {w : Fin n → ℝ} (h : ∀ i, Sub (unif α) (g i) (w i)) :
    Sub (unif (Fin n → α)) (fun x => ∑ i, g i (x i)) (∑ i, w i) := fun t => by
  simp only [unif_pi, mul_sum, sum_div, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [Gauss.mean_each_prod (fun _ => unif α) fun i a => .ofReal (exp (t * g i a))]
  exact prod_le_prod' fun i _ => h i t
theorem upper (h : Sub μ g w) (hw : 0 < w) {L : ℝ} (hL : 0 ≤ L) :
    μ.toOuterMeasure {a | L < g a} ≤ .ofReal (exp (-(2 * L ^ 2 / w))) := by
  have t0 : 0 ≤ 4 * L / w := by positivity
  calc _ = mean μ fun a => ind (L < g a) := (mean_ind ..).symm
    _ ≤ mean μ fun a => .ofReal (exp (-(4 * L / w * L))) * .ofReal (exp (4 * L / w * g a)) := mean_mono _ fun a _ => by
        unfold ind
        split_ifs with l
        · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal]
          exact one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left l.le t0])
        · exact zero_le
    _ ≤ .ofReal (exp (-(4 * L / w * L))) * .ofReal (exp ((4 * L / w) ^ 2 * w / 8)) := by rw [mean_mul]; gcongr; exact h _
    _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; field_simp; ring
/-- Hoeffding's inequality. -/
theorem tail (h : Sub μ g w) (hw : 0 < w) {L : ℝ} (hL : 0 ≤ L) :
    μ.toOuterMeasure {a | ¬ |g a| ≤ L} ≤ .ofReal (2 * exp (-(2 * L ^ 2 / w))) := by
  have h' : Sub μ (fun a => -1 * g a) w := (h.scale (-1)).mono (by norm_num)
  calc _ ≤ μ.toOuterMeasure ({a | L < g a} ∪ {a | L < -1 * g a}) := μ.toOuterMeasure.mono fun a ha => by
        simpa only [Set.mem_union, Set.mem_setOf_eq, not_le, lt_abs, neg_one_mul] using ha
    _ ≤ _ := (MeasureTheory.measure_union_le _ _).trans ((add_le_add (h.upper hw hL) (h'.upper hw hL)).trans_eq
        (by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, two_mul (exp _)]))
/-- At `10.9` times the root of the sum of squared ranges. -/
theorem far (h : Sub μ g w) (hw : 0 < w) : μ.toOuterMeasure {a | ¬ |g a| ≤ 10.9 * √w} ≤ .ofReal (MoulinCores.bits 340) := by
  refine (h.tail hw (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow, sq_sqrt hw.le, ← mul_assoc, mul_div_assoc, div_self hw.ne', mul_one, MoulinCores.bits, rpow_def_of_pos two_pos,
    ← exp_log two_pos, ← exp_add, exp_log two_pos]
  have := log_two_lt_d9
  exact exp_le_exp.2 (by norm_num at *; linarith)
end Sub

/-- A quotient with a uniform summand takes two values, with the mean `n/a`. -/
theorem sum_quotient {a : ℕ} (ha : 0 < a) (n : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ range a, f ((n + u) / a) = (a - n % a : ℕ) * f (n / a) + (n % a : ℕ) * f (n / a + 1) := by
  have r := Nat.mod_lt n ha
  have e := Nat.div_add_mod n a
  generalize n % a = r', n / a = k at *
  subst e
  rw [show a = (a - r') + r' from by omega, sum_range_add, show a - r' + r' = a from by omega]
  congr 1
  · rw [sum_congr rfl (g := fun _ => f k) fun u hu => by
      rw [add_assoc, Nat.mul_add_div ha, Nat.div_eq_of_lt (by have := mem_range.1 hu; omega), add_zero], sum_const, card_range, nsmul_eq_mul]
  · rw [sum_congr rfl (g := fun _ => f (k + 1)) fun u hu => by
      rw [show a * k + r' + (a - r' + u) = a * (k + 1) + u from by rw [mul_add]; omega, Nat.mul_add_div ha,
        Nat.div_eq_of_lt (by have := mem_range.1 hu; omega), add_zero], sum_const, card_range, nsmul_eq_mul]
theorem sum_val {a : ℕ} [NeZero a] (f : ℕ → ℝ) : ∑ u : ZMod a, f u.val = ∑ u ∈ range a, f u := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
  exact Fin.sum_univ_eq_sum_range f (a + 1)
/-- One scaled piece. -/
theorem sub_quotient {a : ℕ} [NeZero a] (n : ℕ) : Sub (unif (ZMod a)) (fun u => ((n + u.val) / a : ℕ) - (n : ℝ) / a) 1 := fun t => by
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have r := Nat.mod_lt n ha
  have e : (n : ℝ) / a = (n / a : ℕ) + (n % a : ℕ) / a := by
    rw [div_eq_iff a0.ne', add_mul, div_mul_cancel₀ _ a0.ne', mul_comm]; exact_mod_cast (Nat.div_add_mod n a).symm
  rw [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ZMod.card, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos a0, sum_val fun u => exp (t * (((n + u) / a : ℕ) - (n : ℝ) / a)),
    sum_quotient ha n fun k => exp (t * (k - (n : ℝ) / a))]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) ((Spectrum.two_point (p := (n % a : ℕ) / a) (by positivity)
    (by rw [div_le_one a0]; exact_mod_cast r.le) t).trans_eq (by rw [mul_one])))
  rw [e, Nat.cast_sub r.le, Nat.cast_add_one]
  field_simp
  ring_nf
theorem sub_slip {a : ℕ} [NeZero a] (b : ℕ) (x : ZMod a) : Sub (unif (ZMod a)) (fun u => Two.slip b (x, u)) 1 :=
  (sub_quotient (b * x.val)).congr fun u => by simp [Two.slip, Two.scaled]
/-- A rounding to the nearest integer errs by at most one half. -/
theorem abs_off {a : ℕ} [NeZero a] (b : ℕ) (v : ZMod a) : |Two.off b v| ≤ 1 / 2 := by
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have e := Nat.div_add_mod (2 * b * v.val + a) (2 * a)
  have r := Nat.mod_lt (2 * b * v.val + a) (show 0 < 2 * a by omega)
  unfold Two.off Two.near
  generalize (2 * b * v.val + a) % (2 * a) = r', (2 * b * v.val + a) / (2 * a) = k at *
  have e' : (2 * a * k + r' : ℝ) = 2 * b * v.val + a := by exact_mod_cast e
  have r1 : (r' : ℝ) < 2 * a := by exact_mod_cast r
  have r0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  rw [show (k : ℝ) - b * v.val / a = (a - r') / (2 * a) by field_simp; linarith, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

end MoulinTables.Scatter
