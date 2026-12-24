import Sylvanite.Spec.Passwords.Uses
/-! The resources of the reductions behind the OPRF's terms, for one game. -/
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
variable {Leak : Type} {M : Model Bytes H}

/-- For every adversary within a budget, the reduction at the environment that the game makes of it keeps to `uses`. -/
def Oprf.FrugalAt (o : Oprf M Leak) (hard : Stretch → Bytes → Bytes → Bytes)
    (uses : Count → ℕ × ℕ → ℕ → Env M free Leak Bool → Prop) {G RG α} (g : Game G RG α) (w : Weights G) : Prop :=
  ∀ A b T, o.Covers w b T A → uses (w.count b) (w.extra b) T (env hard g A)

end Sylvanite.Pw
