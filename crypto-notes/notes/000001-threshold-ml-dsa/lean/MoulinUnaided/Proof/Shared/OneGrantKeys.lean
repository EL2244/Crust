import Common.Hops.Statement.ExpandA
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
open Classical

namespace Moulin.Proof.Taken.Grant
variable {I Q E α : Type} {fine : Q → Prop}
def wideNotes (note : Q → List E) : Common.ExpandA.Ask fine → List E | .x _ => [] | .send c _ => note c
end Moulin.Proof.Taken.Grant
