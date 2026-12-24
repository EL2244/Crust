import Moulin.Proof.Engine.SoundFlowRules
import MoulinUnaided.Carries.Statement.Party
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β τ : Type} (H : Network G τ) {f : α → ℝ≥0∞} {ε e : ℝ≥0∞}

theorem most_products_leC (hH : Returns H) (D : Scene G) (j : Party G) (y : (Fin 192 → O) × (Fin 192 → Cell → Fq)) (pr : Fin 3 → Fin 256 → ℤ)
    {k : Got G × Scene G → Steps G α} (h : ∀ r : Got G, E2 D.T r.body.pr →
      most H (k (r, { D with V := fun f => if f.step = 3 then r.body.ring f else D.V f })) f ≤ ε) :
    most H (D.productsC j y pr >>= k) f ≤ ε := by
  simp only [Scene.productsC, bind_assoc, pure_bind]
  exact most_guard_le H fun _ => most_flight_le H hH D j 3 _ fun r _ => most_guard_le H fun h16 => h r h16
end Moulin.Engine.Sound
