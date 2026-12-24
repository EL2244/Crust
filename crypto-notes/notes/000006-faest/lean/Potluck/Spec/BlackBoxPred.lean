import Potluck.Spec.BlackBoxGames
import Potluck.Spec.Marked
import Faest.Spec.Instances
/-!
# The value `a` is unpredictable if AES is a PRP, for any `H₅` (`prop:pred`(a) of the paper)

There is one distinguisher for each presignature and each marked key of its tree (`Marked.lean`). It is classical,
makes the `N` presignatures and one more, and runs the predictor once. It evaluates the fixed hash function `H`.
So it is efficient if `H` is, if the predictor is on every input, and if lists are read as dictionaries. Running
time is not formalised.

The loss is linear in `N`. For `λ = 128` we estimate that the bound says nothing beyond about `2^52`
presignatures. Take `η = 0`, or `η` well below `1 / nMarked`. Not covered: part (b) of the proposition, and
hashes such as `H₄` or `H₅` that are oracles instead of fixed functions.
The propositions are proved in `Potluck/BlackBox/PredMain.lean`.
-/
namespace Faest.BlackBox.Pred
open Prog hiding pure bind
variable (C : Ctx) {α : Type} {N : Nat}

def withHash (H : Query → C.Ans) (p : Prog C.O α) : Prog Sig.empty α := p.lift (S := C.O) fun q => .pure (H q)

/-- Run a predictor until it calls `reveal j`, and return its guesses; none if it never does. -/
def guessesBefore (j : Fin N) (root : Fin N → C.Key) :
    Prog (PredSig C N) Unit → List (Vector C.K 7) → Prog C.O (List (Vector C.K 7))
  | .pure _, _ => .pure []
  | .unif n k, l => .unif n fun i => guessesBefore j root (k i) l
  | .query (.ro q) k, l => .query q fun x => guessesBefore j root (k x) l
  | .query (.guess a) k, l => guessesBefore j root (k ()) (a :: l)
  | .query (.reveal i) k, l => if i = j then .pure l else guessesBefore j root (k (root i)) l

/-- The guesses for presignature `j` when its public part is `pub`. The random oracles are sampled lazily. -/
def guessesFor (H : Query → C.Ans) (P : Predictor C N) (k : C.Key) (pk : PK C.P) (j : Fin N) (pub : C.Pub) :
    Prog Sig.empty (List (Vector C.K 7)) := do
  let ps ← withHash C H (vec (seededPresig C k pk) N)
  let r ← (mixed H (guessesBefore C j (ps[·].1) (P k pk ((ps.map (·.2.pub)).set j pub)) [])).simulate lazyRO []
  pure r.1

def hashOrPrp (H : Query → C.Ans) : (q : Ctx.QPrpQ) → Prog PrpSig (C.QPrpSig.R q)
  | .ro q => .pure (H q)
  | .prp x => ask (S := PrpSig) x

/-- In presignature `j`, marked key number `J` is the oracle's, and the earlier ones have uniform outputs. -/
def distinguisher (H : Query → C.Ans) (P : Predictor C N) (j : Fin N) (J : Nat) : Prog PrpSig Bool := do
  let kp ← (C.keyGen (S := Sig.empty)).noOracle
  let pa ← (C.markedPresig J kp.1 kp.2).lift (hashOrPrp C H)
  let guesses ← (guessesFor C H P kp.1 kp.2 j pa.1).noOracle
  pure (decide (pa.2 ∈ guesses))

end Pred
open Pred

/-- For a predictor with `g` guesses. `η = 0` gives the textbook PRP advantage. -/
def predBound (C : Ctx) (H : Query → C.Ans) (N : Nat) (P : Predictor C N) (g : Nat) (η : Rat) : Rat :=
  101 / 100 * (1 + η) ^ C.nMarked * Prog.sumFin N fun j =>
    (g : Rat) / 2 ^ (5 * C.P.lam) + Ctx.sumTo C.nMarked fun J => C.advPRP η (distinguisher C H P j J)

end BlackBox
open BlackBox Pred

/-- `prop:pred`(a), for the twelve parameter sets and every fixed `H`. -/
def Unpredictable : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.TablesOK → C.WtreeInjective → ∀ (H : Query → C.Ans) N (P : Predictor C N) g, Guesses C P g →
      ∀ η : Rat, 0 ≤ η → probMixed H (predGame C N P) ≤ predBound C H N P g η

/-- The number of marked keys, and the queries of each distinguisher. -/
def UnpredictableResources : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    54 ≤ C.nMarked ∧ C.nMarked ≤ (if C.P.lam = 128 then 110 else 207) ∧
    ∀ H N (P : Predictor C N) j J, (distinguisher C H P j J).AtMost (fun _ => true) 32

end Faest
