import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Math.Cost.Pub
import Sylvanite.Spec.Math.Cost.SampGaussSuites
/-! The components of the reduction on strings for each suite, with the rejection sampler of the suite's constants. -/
open ENNReal
namespace Sylvanite.Cost
open Nizk Suite Suites Consts Seeding Bridge

section
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

/-- The components with the rejection sampler of constants `g` and width `b`. -/
noncomputable def gaussParts (g : List ℕ) (b : ℕ) : Parts (C.full c k) :=
  C.parts c k (k.J * (gaussTries * (g.length + 1))) (gaussZ P.q k.J g b)

end

protected noncomputable abbrev _root_.Sylvanite.SuiteId.parts (s : SuiteId) : Parts s.suite :=
  gaussParts s.C s.cl s.key s.gaussC s.gaussB

end Sylvanite.Cost
