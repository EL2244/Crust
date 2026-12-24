import Ml87.Glaze.Centred.Game.Proof.Argument.Gaps
-- A copy of `Glaze.Centred.Game.Proof.Argument.Mixes` at the constants of ML-DSA-87.
/-! # The random combinations of the constraints -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal

/-- One linear equation with a coefficient that is not zero holds with chance `1/P`. -/
theorem one_equation {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Score) {x₀ : ι} (ne : u x₀ ≠ 0) (b : Score) :
    mean (Common.unif (ι → Score)) (fun γ => ind (∑ x, γ x * u x = b)) ≤ (prime : ℝ≥0∞)⁻¹ := by
  rw [← card_score]
  refine once_on_lines (fun a : Score => Pi.single x₀ a) (fun γ => ∑ x, γ x * u x = b) fun γ a a' ha ha' => ?_
  have e (a : Score) : ∑ x, (γ + Pi.single x₀ a : ι → Score) x * u x = ∑ x, γ x * u x + a * u x₀ := by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [sum_eq_single (f := fun x => (Pi.single x₀ a : ι → Score) x * u x) x₀ (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul])
      (fun h => (h (mem_univ _)).elim), Pi.single_eq_same]
  rw [e] at ha ha'
  exact mul_right_cancel₀ ne (add_left_cancel (ha.trans ha'.symm))

theorem power_le {a n k : ℕ} (h : a ^ n * 2 ^ k ≤ prime ^ n) : ((a : ℝ≥0∞) / prime) ^ n ≤ 2⁻¹ ^ k := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp [prime]) (by simp),
    mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem mixes : Mixes := by
  intro Γ t col bad
  have vals := rows_eval col t.2.2.2.1 t.2.2.2.2.2.2
  set w : Spot → Score := fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c
  obtain ⟨u, x₀, b, ne, imp⟩ : ∃ (u : Fin 146 ⊕ Law → Score) (x₀ : _) (b : Fin 5 → Score), u x₀ ≠ 0 ∧
      ∀ j γ q₁ q₂, gaps t col γ j q₁ q₂ = 0 → ∑ x, γ x * u x = b j := by
    rw [Solves, not_and_or, not_forall, not_forall] at bad
    obtain ⟨r, h⟩ | ⟨l, h⟩ := bad
    · obtain ⟨c, h⟩ := not_forall.1 h
      refine ⟨Sum.elim (fun r => rule r fun r' => w (r', c)) 0, .inl r, 0, h, fun j γ q₁ q₂ z => ?_⟩
      have := congrArg (fun g => g.1.eval ((c.val + 1 : ℕ) : Score)) z
      simp only [gaps, eval_sub, eval_mul, vanish_eval, zero_mul, zero_sub, eval_rules, vals, Prod.fst_zero, eval_zero, neg_eq_zero] at this
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      exact this
    · refine ⟨Sum.elim 0 fun l => MvPolynomial.eval w (l.form (Γ.row (Shown.size t.2.1)) t.2.1), .inr l,
        fun j => -overΩ (maskTwo X (fun g => poly (col g)) j), h, fun j γ q₁ q₂ z => ?_⟩
      have := congrArg (fun g => overΩ g.2) z
      simp only [gaps, overΩ_sub, overΩ_add, overΩ_C, Prod.snd_zero, overΩ_zero, mul_div_cancel₀ _ sixteen_ne] at this
      rw [overΩ_spread (w := w) (laws_columnwise _ _ _) vals, eval_laws] at this
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
      linear_combination -this
  refine (mean_ind_mono _ fun γ _ h j => (h j).elim fun _ h => h.elim fun _ h => imp j (γ j) _ _ h).trans
    ((all_places (fun j (γ : Mix) => ∑ x, γ x * u x = b j) fun j => one_equation u ne _).trans ?_)
  have := power_le (a := 1) (n := 5) (k := 219) (by decide +kernel)
  rwa [Nat.cast_one, one_div] at this

end Glaze.Game.Argument
