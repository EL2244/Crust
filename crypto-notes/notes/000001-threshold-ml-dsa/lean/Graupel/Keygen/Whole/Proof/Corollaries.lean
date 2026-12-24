import Graupel.Keygen.Whole.Proof.Join
import Graupel.Keygen.Whole.Statement.Corollaries
/-! # Key generation: the bound with two terms replaced, and the calls of the solvers -/
namespace Graupel.Keygen.Whole.Join
open Common
theorem with_of (down : ToIdeal) (costs : Costs) {x y} (h : IdealKeygen.UnforgeableWith x y) : UnforgeableWith x y :=
  fun T N C loads E F ε A qH M h1 h2 h3 h4 blind right counted => by
  obtain ⟨same, -, fit, -⟩ := tied_seeds_after_ideal_keygen E F T N C seeds (tied T N C loads F A) blind
  refine (down T N C loads E F A qH M h1 h2 h3 counted).trans (add_le_add_right (price_mono (Env.pr_nonneg ..) ((same _ fit).trans_le ?_)) _)
  exact (answered_after_ideal_keygen E F T N C _ Tamper.Release.Opens).trans
    (h E F T N C ε _ _ _ h1 h2 h3 h4 right (costs T N C loads E F A qH M counted (untied T N C loads F A) (by simp)))
theorem fromStandard_of (down : ToIdeal) (costs : Costs) : FromStandard := fun x m =>
  ⟨fun y n => with_of down costs ((ideal_keygen_from_standard x m).1 y n).1,
    fun p pre S a b => with_of down costs ((ideal_keygen_from_standard x m).2 p pre S a b)⟩
theorem solvers_of (costs : Costs) : Solvers := fun T N C loads E F A qH M counted => by
  have few := costs T N C loads E F A qH M counted (untied T N C loads F A) (by simp)
  obtain ⟨a, b, c, d, e, f⟩ := costs_after_ideal_keygen E F T N C _ _ _ few
  have g := (standard_solvers_after_ideal_keygen E F T N C (M + 1)).1 _ _ few
  rw [show M + 1 + 2 = M + 3 from rfl] at a f g
  exact ⟨@a, @b, @c, @d, @e, @f, @g⟩
end Graupel.Keygen.Whole.Join
