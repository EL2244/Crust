import Glaze.Game.Quantum.At228.Proof.Argument.Gaps
import Glaze.Game.Proof.Argument.Mixes
/-! # The random combinations of the constraints -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (all_places eval_laws eval_rules laws_columnwise one_equation overΩ_C overΩ_add overΩ_spread overΩ_sub overΩ_zero power_le sixteen_ne vanish_eval)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal

theorem mixes : Mixes := by
  intro Γ t col bad
  have vals := rows_eval col t.2.2.2.1 t.2.2.2.2.2.2
  set w : Spot → Score := fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c
  obtain ⟨u, x₀, b, ne, imp⟩ : ∃ (u : Fin 146 ⊕ Law → Score) (x₀ : _) (b : Fin 6 → Score), u x₀ ≠ 0 ∧
      ∀ j γ q₁ q₂, gaps t col γ j q₁ q₂ = 0 → ∑ x, γ x * u x = b j := by
    rw [Solves, not_and_or, not_forall, not_forall] at bad
    obtain ⟨r, h⟩ | ⟨l, h⟩ := bad
    · obtain ⟨c, h⟩ := not_forall.1 h
      refine ⟨Sum.elim (fun r => rule r fun r' => w (r', c)) 0, .inl r, 0, h, fun j γ q₁ q₂ z => ?_⟩
      have := congrArg (fun g => g.1.eval ((c.val + 1 : ℕ) : Score)) z
      simp only [gaps, eval_sub, eval_mul, vanish_eval, zero_mul, zero_sub, eval_rules, vals, Prod.fst_zero, eval_zero, neg_eq_zero] at this
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      exact this
    · refine ⟨Sum.elim 0 fun l => MvPolynomial.eval w (l.form Γ.ρ t.2.1), .inr l,
        fun j => -overΩ (maskTwo X (fun g => poly (col g)) j), h, fun j γ q₁ q₂ z => ?_⟩
      have := congrArg (fun g => overΩ g.2) z
      simp only [gaps, overΩ_sub, overΩ_add, overΩ_C, Prod.snd_zero, overΩ_zero, mul_div_cancel₀ _ sixteen_ne] at this
      rw [overΩ_spread (w := w) (laws_columnwise _ _ _) vals, eval_laws] at this
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
      linear_combination -this
  refine (mean_ind_mono _ fun γ _ h j => (h j).elim fun _ h => h.elim fun _ h => imp j (γ j) _ _ h).trans
    ((all_places (fun j (γ : Mix) => ∑ x, γ x * u x = b j) fun j => one_equation u ne _).trans ?_)
  have := power_le (a := 1) (n := 6) (k := 263) (by decide +kernel)
  rwa [Nat.cast_one, one_div] at this

end Glaze.Game.At228.Argument
