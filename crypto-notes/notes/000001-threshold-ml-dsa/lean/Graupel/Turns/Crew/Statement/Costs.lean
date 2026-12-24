import Graupel.Statement.Costs
import Graupel.Turns.Crew.Statement.Claim
/-! # Graupel by turns: what the two reductions to the PRF ask of their problems

Lean counts calls, and no time or memory. The claim FromGraupel counts the calls of the wrapper. Graupel's own reductions
run around the wrapper, and Graupel/Statement/LastMessage/Costs counts their calls and lists their work. OnRequest lists
what the relay for the response on request keeps. The work below lies outside the counts.

* Both reductions to the PRF run the dealer and the honest parties' steps, with one run of the evaluator for each party
  and block. The wrapper runs the evaluator twice more on each block as it is written, and once in an implementation.
* For a call of the oracle for masks, the wrapper tests whether each value toward the member was sent and forms the two
  keys. With indexed lists this is up to about 2 ^ 8 operations.
* The wrapper keeps each first online message, each μ with its message, and all that its copies hash, whole blocks among
  it. The search for a collision tests this list at the end.

Pairs i ≤ j of 128 parties name 8,256 keys, and the claim Directions counts the keys for approvals. All problems on the PRF
have many keys, and no claim takes the step to one key. A plain hybrid would cost these counts as factors. Here each input
names its key, and no claim prices a search for keys. The inputs of Graupel's own
reduction to the PRF name their keys by reading, and no claim states it. -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Common Common.Threshold

/-- The pair of parties that an input of the PRF names. -/
def namedPair : PrfInput ⊕ Direction → Party × Party
  | .inl (.pad i j ..) | .inl (.gate i j ..) => (i, j) | .inl (.coins i ..) => (i, i) | .inr d => (d.lo, d.hi)
/-- For each goal, and an adversary that sends at most M messages and calls the oracles any number of times: the reduction
to the PRF under the pairs' keys asks for at most 2 ^ 14 M values. Each is under the key of a pair i ≤ j, on an input that
names this pair, so no input is asked under two keys. The reduction to the PRF for approvals asks for at most 2 ^ 7 M
values, each for a pair lo ≤ hi and toward one of the two. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type) (win : Goal (scheme F Z) α)
  (A : Adversary F Z α) (qH M : ℕ), Bounded F Z A qH M →
  let pairs := (toPairPrf F Z C win).run A (); let approvals := (toApprovalPrf F Z C win).run A ()
  Asks pairs (2 ^ 14 * M) ∧ Law.Calls (fun c => ¬ (c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2)) pairs 0 ∧ Asks approvals (2 ^ 7 * M) ∧
  Law.Calls (fun x => ¬ (x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi))) approvals 0
/-- Runs a program that asks for approval values, and returns the directions that its calls name. -/
def directions {β : Type} (p : Prog Approval (fun _ => Key) β) : Prog Approval (fun _ => Key) (Finset Direction) :=
  Prod.snd <$> p.serve (fun x D => (·, insert x.toDirection D) <$> call x) ∅
/-- For each goal and adversary, a run of the reduction to the PRF for approvals names at most 16,256 directions, which is
two for each pair of 128 parties. So its problem draws at most this many keys. -/
def Directions : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type) (win : Goal (scheme F Z) α)
  (A : Adversary F Z α), Leaves (#· ≤ 16256) (directions ((toApprovalPrf F Z C win).run A ()))
end Graupel.Turns.Crew
