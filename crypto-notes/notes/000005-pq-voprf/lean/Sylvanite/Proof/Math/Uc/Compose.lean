import Sylvanite.Proof.Math.Uc.MeaningBaseMore
/-!
Composition. A protocol that uses the parties, and any adversary on the network, are part of the
environment, so a bound on `ucAdv` carries over to everything built on the parties.

Differences from Canetti's theorem. The bound is concrete and for one named simulator that works
for all environments with the dummy adversary. Calls are synchronous, with no machine identities.
All keys and tags share one functionality and one hash function, so there is no theorem for
independent instances to apply: joint use is inside the statement. The simulator may answer the
adversary's hash queries as it likes, except that the strings in `free` are a global oracle for
honest parties. Clients are corrupt from the start or never. A second protocol whose own simulator
programs strings outside `free` is not covered.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {G σ α : Type} {RG : G → Type}

variable (s₀ : σ) (v : Bool) (lim : ℕ∞)
/-! ### Realising -/

variable {S X s₀ v lim}
/-- An event of the real world is at most as likely as in the ideal world, plus the advantage. -/
theorem pr_real_le (Z : Env M free Leak α) (E : α → Bool) :
    Pr (real S lim Z) (E · = true) ≤ Pr (ideal S X v lim Z) (E · = true) + ucAdv S X v lim (E <$> Z) := by
  have e : ∀ p : PMF α, Pr p (E · = true) = p.map E true := fun p => by
    rw [← pr_true_eq]; exact (PMF.toOuterMeasure_map_apply E p {b | b = true}).symm
  have h1 : real S lim (E <$> Z) = (real S lim Z).map E := by
    simp only [real, serve_map, ← run_map', Functor.map_map]
  have h2 : ideal S X v lim (E <$> Z) = (ideal S X v lim Z).map E := by
    simp only [ideal_eq, sim_map, ← run_map', Functor.map_map]
  rw [e, e, ucAdv, h1, h2]; exact le_add_adv ..

end Sylvanite.Final.Uc
