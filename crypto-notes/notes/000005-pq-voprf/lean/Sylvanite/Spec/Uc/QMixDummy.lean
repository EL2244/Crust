import Sylvanite.Spec.Uc.QMixInside
import Sylvanite.Spec.Uc.QMixSim
/-! The all-dummy client of Sylvanite, with simulated proofs. -/
namespace Sylvanite.Final.Uc
open Function (partialInv)
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)
  (ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR C N q)) {X : (C.suite N).cl.Sim} (code : X.Code)

open Classical in
/-- The label of a deviation; `none` for the factor 1. -/
noncomputable def labelOf (δ : P.F) : Option Bytes := if δ = 1 then none else some (Params.encF δ)

open Classical in
/-- The deviation that a label names. -/
noncomputable def devOf : Option Bytes → Option P.F
  | none => some 1
  | some b => (partialInv Params.encF b).filter (· ≠ 1)

noncomputable def dummy : Uc.Dummy (lowered W Good ι) where
  St := Option (Final.Dummy P)
  start := dummyStart W β ι code
  finish st r := Prod.map (Prod.map id (Option.map (List.map labelOf))) id <$>
    ((clientSim W Good).lower ι).finish st r
  fn ck l t x := (devOf l).elim (pure none) fun δ => ((clientSim W Good).lower ι).fn ck δ t x

end Sylvanite.Final.Uc
