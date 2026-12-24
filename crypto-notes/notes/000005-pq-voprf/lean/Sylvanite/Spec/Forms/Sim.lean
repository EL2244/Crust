import Sylvanite.Spec.Math.Final.SecureSuites
import Sylvanite.Spec.Final.RedRecall
/-! The calls of the POPRF simulator. -/
namespace Sylvanite.Headline
open Final Scheme Suites Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)

/-- The simulator of `poprf` is the one over typed hash calls, read from strings, and that one makes
at most 4 calls per hash query and about one honest party's calls otherwise. -/
def Cheap : Prop :=
  let Y := (typed D.W (attempts D.W) D.Good).simulator (lastT D.W D.Good) (clientSim D.W D.Good)
    (M := Rom.via D.β.lower)
  D.spec.simulator D.last D.sim (M := Rom) =
    (Y.up D.β.lower fun q => Comp.ask (R := TR C N) (.inl q)).down D.β.lower ∧
  Y.Bounded 4 (SimQ.price (2 ^ 41 + 1) (2 ^ 9) (2 ^ 38) (2 ^ 9) 32 3)

end Sylvanite.Headline
