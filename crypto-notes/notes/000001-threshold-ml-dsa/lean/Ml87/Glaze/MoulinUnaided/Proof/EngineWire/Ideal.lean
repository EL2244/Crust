import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealRows
import Common.Hops.Proof.LawPlay
-- A copy of `MoulinUnaided.Proof.EngineWire.Ideal`, cut to what is used here, with no constant changed.
/-! # Laws of drawn programs and the shared game -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
open scoped ENNReal
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (K : After F α) (A : Attacker F Γ α)

theorem draws_same {Q : Type} {R : Q → Type} (p : M β) : (draws p : Prog Q R β).Same (sample (distM 0 p)) := fun _ h t => by
  rw [lawWith_sample]
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | coin n k ih => rw [distM, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih =>
    rcases x with x | ⟨s, c⟩ | μ
    · exact ih _
    all_goals rw [distM, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
attribute [local irreducible] crs
def fresh (Γ : Suite G) : Tables Γ := ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩
theorem lazy_decide {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (lazy ν ((decide ·) <$> p) (fun _ => none) true).toReal = (Env.random ν).Pr p := by
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp [Env.Pr]
theorem law_sampled {Z : Type} {V : Z → Type} (E : Env Z V) (l : PMF β) (f : β → Prog Z V Prop) :
    E.law (sample l >>= f) True = mean l fun s => E.law (f s) True := by
  rw [Env.law_sample_seq, PMF.bind_apply]; rfl
theorem law_draws {Z : Type} {V : Z → Type} (E : Env Z V) (p : M β) (f : β → Prog Z V Prop) :
    E.law (draws p >>= f) True = mean (distM 0 p) fun s => E.law (f s) True := by
  rw [((draws_same p).left f).env_law, law_sampled]
theorem chance_of {ν : Engine.Shared.Naming G} (B) (p : Prog K.Z K.V Bool) (h : Prog.Same ((Engine.Shared.game ν ρ K).play B) p) :
    (Engine.Shared.game ν ρ K).chance B = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (Engine.Shared.game ν ρ K) B (h.lazy_eq (Engine.Shared.game ν ρ K).ν fun _ => none)
end MoulinUnaided.EngineWire
