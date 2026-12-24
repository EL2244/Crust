import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.Final.Poprf
/-! Moving programs between a model `M` and `M.via ι`. -/
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Model Q R} {Leak G α : Type}
  {RG : G → Type} (ι : ∀ q, Comp Q R (R' q))

namespace Model

/-- Answers the queries `Q'` of a whole game by `ι`. -/
def down (c : (M.via ι).Prog α) : M.Prog α :=
  c.subst fun
    | .inl e => ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e)
    | .inr q => hon (ι q)

/-- The same for a program with game oracles. -/
def downA (A : (M.via ι).Adv G RG α) : M.Adv G RG α :=
  A.subst fun
    | .inl q => alone (down ι (ask q))
    | .inr q => call q

/-- A program over `Q` as one over `Q'`, for programs `j` that ask `Q` through `Q'`. -/
noncomputable def upA (j : ∀ q, Comp Q' R' (R q)) (A : M.Adv G RG α) : (M.via ι).Adv G RG α :=
  A.subst fun
    | .inl (.inl e) => alone (ask (Q := M.E ⊕ Q') (R := SumR M.RE R') (.inl e))
    | .inl (.inr q) => alone (hon (j q))
    | .inr q => call q

end Model

/-- A simulator whose own model answers `Q'` by `ι`, run over `Q`. -/
def Simulator.down {Q₀ R₀} {N : Model Q₀ R₀} (X : Simulator N (M.via ι) Leak) :
    Simulator N M Leak where
  σ := X.σ
  init := X.init
  step q s := downA ι (X.step q s)

/-- A simulator for adversaries over `Q'` serves adversaries over `Q`. -/
def Simulator.up {Q₀ R₀} {N : Model Q₀ R₀} (j : ∀ q, Comp Q' R' (R q))
    (X : Simulator (M.via ι) N Leak) : Simulator M N Leak where
  σ := X.σ
  init := X.init
  step
    | .inl (.inl e), s => X.step (.inl (.inl e)) s
    | .inl (.inr q), s => (j q).sim (fun q s => X.step (.inl (.inr q)) s) s
    | .inr q, s => X.step (.inr q) s

end Sylvanite.Final
