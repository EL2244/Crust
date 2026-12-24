import Sylvanite.Spec.Math.Cost.Sem
import Sylvanite.Spec.Cost.Table
/-! `Upper.ideal`: a program whose table operations are answered by their meaning `sem`, as a program over `X` alone. -/
namespace Sylvanite.Cost
open Final

/-- The program with ideal tables, as a program over `X` alone. -/
noncomputable def Upper.ideal {X RX α} (U : Upper X RX α) : Comp X RX α :=
  Prod.fst <$> U.sim (fun
    | .inl q, t => Comp.coin (sem q t)
    | .inr x, t => (·, t) <$> Comp.ask x) {}

end Sylvanite.Cost
