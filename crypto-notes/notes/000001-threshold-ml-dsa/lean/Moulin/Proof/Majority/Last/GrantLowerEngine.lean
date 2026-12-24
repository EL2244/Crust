import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Pairwise.Prf
open Moulin.Engine
noncomputable section
namespace Moulin.Proof.Last.Grant
open Classical Finset _root_.Common
open Moulin.Engine (Setup)
open Moulin.Engine (Task Face Mid Top inTop family)
open Moulin.Engine.Maj
variable {G : Setup} {F : Face G}

variable {S : Engine.Top F → Prop}

def Calm (S : F.Q → Prop) : Engine.Top F → Prop | .base y => S y | .draw .. => True | .enter .. => False
end Moulin.Proof.Last.Grant
