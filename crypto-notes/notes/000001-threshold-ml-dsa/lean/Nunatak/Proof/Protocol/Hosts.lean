import Nunatak.Proof.Protocol.Ideal
import LowerBounds.Exact.Proof.Law
/-! # The hosts that the proof compares

All are laws of one step, in the world with a fixed hash and a fixed ExpandA. The real parties (`hostR`), the real and the
ideal parties with the bookkeeping (`hostX`, `hostIX`), the simulator above the online game (`hostO`), and the same with
the hidden piece of each attempt drawn when the attempt is prepared (`hostP`). -/
noncomputable section
namespace Nunatak.Protocol
open Classical Finset Function Common
open LowerBounds.Exact (law)

section Hosts
variable [EarlyRule]
set_option linter.unusedSectionVars false
variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

/-- The world with the fixed hash `H` and the fixed ExpandA `E`. -/
abbrev PW : World := .plain H E

/-- The answers that the parties give to the forger of the protocol. -/
abbrev PReply (M : EtaMac) := Two (fun _ : Empty => Unit) (Ask.Reply (M := M))

/-- The real parties. -/
def hostR (x : Empty ⊕ Ask M) (st : State M) : PMF (PReply M x × State M) := law (parties (PW H E) c a s piece x st)

/-- The real parties with the bookkeeping. -/
def hostX (x : Empty ⊕ Ask M) (u : State M × Extra M) : PMF (PReply M x × State M × Extra M) :=
  law (partiesX (PW H E) c a s piece x u)

/-- The ideal parties with the bookkeeping. -/
def hostIX (x : Empty ⊕ Ask M) (u : State M × Extra M) : PMF (PReply M x × State M × Extra M) :=
  law (partiesIX (PW H E) c a s piece x u)

/-- The online parties of this world, with attempts answered by `ans`. -/
def onlineHost (ans : Nunatak.Answer (PW H E).Q (PW H E).R) :=
  Nunatak.parties (fun y => call y) (PW H E).hash (PK.of a (image a.2 s)) ans

/-- The simulator above the online game. -/
def hostO (x : Empty ⊕ Ask M) (u : SimState M × Nunatak.State) : PMF (PReply M x × SimState M × Nunatak.State) :=
  law ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (simulator (PW H E) c a (image a.2 s) named x u.1).serve (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) u.2)

/-- The true answer to an attempt with the hidden attempt piece `p` given. -/
def answerWith (p : AttemptPiece) : Nunatak.Answer (PW H E).Q (PW H E).R := fun _ J X _ P _ mu => do
  pure (X, update P J p, ← settle (PW H E).hash a.2 s J X (update P J p) mu, false)

/-- The drawn piece that a step reads: that of attempt `j` at steps 1 and 2. -/
def pick : Empty ⊕ Ask M → List AttemptPiece → AttemptPiece
  | .inr (.step1 j _), l => l.getD j default
  | .inr (.step2 j _ _), l => l.getD j default
  | _, _ => default

/-- A new attempt in the simulator's state gets a drawn piece. -/
def grow (z z' : SimState M) (l : List AttemptPiece) : PMF (List AttemptPiece) :=
  if z.st.attempts.length < z'.st.attempts.length then (unif AttemptPiece).map fun p => l ++ [p] else PMF.pure l

/-- The simulator above the online game, where the hidden piece of each attempt is drawn when the attempt is prepared and
read when the online game answers it. -/
def hostP (x : Empty ⊕ Ask M) (u : (SimState M × Nunatak.State) × List AttemptPiece) :
    PMF (PReply M x × (SimState M × Nunatak.State) × List AttemptPiece) :=
  (law ((fun r => (r.1.1, r.1.2, r.2)) <$> (simulator (PW H E) c a (image a.2 s) named x u.1.1).serve
    (onlineHost H E a s (answerWith H E a s (pick x u.2))) u.1.2)).bind fun r =>
      (grow u.1.1 r.2.1 u.2).map fun l => (r.1, (r.2.1, r.2.2), l)
end Hosts
end Nunatak.Protocol
