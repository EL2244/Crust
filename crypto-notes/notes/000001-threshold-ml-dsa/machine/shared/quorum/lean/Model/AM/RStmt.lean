import Model.AM.WithC
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel

/-- The loaded shares of the honest old parties are consistent. -/
def KeysCons (R : Par) (t : RunSt) : Prop :=
  (∀ n, Cons ptP R.f (R.hon R.S) fun j => (Par.keyAt t j).p n) ∧ ∀ n, Cons ptQ R.f (R.hon R.S) fun j => (Par.keyAt t j).q n
abbrev Explain := Par → RunSt → Option Fix → Id → Sec → Om → Om
def Spec (X : Explain) : Prop := SpecKB (fun R => R.kind ≠ .reshare) fun R t x => X R t (some x)

end E2E.AD
