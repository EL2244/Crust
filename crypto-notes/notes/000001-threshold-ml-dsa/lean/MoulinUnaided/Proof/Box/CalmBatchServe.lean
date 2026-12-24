import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.GateBatchRun
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Gate
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {s : State G} {P : Finset (Party G)} {h : Party G} {key : StoredShare}

variable (O) (s) (P) (key) (π : Pads G) (own : Party G → Batch Fp) (dth : Party G → Tn → Pair)
abbrev thirdOf (j : Party G) (i : Tn) (y : Attempt Fp) : Third := y.third (G.cls key.home).row (O (.a key.rho)) (dth j i)
def firsts (j : Party G) : Option First := if j ∈ P \ G.C then some ⟨s.entry P key π.1 j (own j).entry.k,
  fun i => ((own j).attempts i).map fun y => ((thirdOf O key dth j i y).sent, (thirdOf O key dth j i y).e), 0⟩ else none
def poolOf (j : Party G) : Pool := ⟨O (.a key.rho), weight Fq P j • s.sq key j + pad π.2 P j,
  fun i => ((own j).attempts i).map fun y => ⟨y, (thirdOf O key dth j i y).y1⟩⟩
variable {O s P key π own dth}
theorem firsts_at {j i y} (hj : j ∈ P \ G.C) (e : (own j).attempts i = some y) :
    (firsts O s P key π own dth j).bind (·.attempts i) = some ((thirdOf O key dth j i y).sent, (thirdOf O key dth j i y).e) := by
  rw [firsts, if_pos hj]
  exact congrArg (Option.map _) e
end MoulinUnaided.Box.Calm
