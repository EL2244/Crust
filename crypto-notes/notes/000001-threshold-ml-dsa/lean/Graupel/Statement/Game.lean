import Graupel.Statement.Protocol
import Common.Threshold
/-! # Graupel in the security game for threshold signatures

The scheme puts the dealer and the parties' steps into the game of Common.Threshold. The model has static corruption of
fewer than T parties, and caps on blocks and attempts. There are two moments at which a message may count as signed. At
the first, all honest signers of one request have opened their commitments to w on one view (step W1, the first online
round). At the second, they have also sent their last message (step W3) on the same inputs, for at least one attempt.
Only a claim for the second moment covers a message whose signing was begun by all its honest signers and then stopped.
The specification calls the first moment opened. It calls a message released once the last round has run for an attempt
with the true value that the rejection test accepts. The game in Release.Game counts at that moment.

The key is dealt, and one committee holds it: commands for key generation and resharing are refused. The log keeps them, so refused commands to reshare can make the key count as lost, and Graupel/Heeded restates the bounds without this loss. A message is the
formatted string M' of FIPS 204's internal functions. The game runs 128 machines. Those numbered N or more take part in
no task. They hold shares too, which only helps an adversary that corrupts them, and they count among the fewer than T
corrupt parties.

The game does not model these things.
* Repeated randomness. Step B1 draws the batch's string afresh inside the step, and the scheme takes no coins from the
  game, so the faults on coins of Common.Threshold.Faults do not reach it. By the specification, one repeated string
  beside T - 1 corrupt signers gives the key away.
* Restored state. An honest party's state is never copied, restored or leaked.
* Derived seeds, and the samplers and redraws of the dealer (see Setup).
* Builds that differ in the blocks, in c s1 or in the samplers. Each party forms the encryptions of v and of 1 - b and the
  products with the lock secrets by fixed functions of its own (see Evaluator), and all other public code is the same at
  all honest parties. A build is never updated and draws no coins.
* Key generation, adaptive corruption and side channels.

The caps are constants, and the bound has terms that are fixed at them (see bound in Claim). -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold

/-- A command names a task, or a batch with some of its attempts. -/
abbrev types : Types where
  Id := Party
  Card := Party
  Pub := Table
  Key := PK
  Msg := Bytes
  Sig := Sig
  Label := Unit
  Aux := Task ⊕ Digest × Finset Attempt
  Mark := Digest
/-- Any T of the parties 0 to N - 1 sign. -/
def committee (T N : ℕ) : Committee types := ⟨T, {j | j.val < N}, ()⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- The dealer shares the opening key by a random polynomial of degree T - 1, and draws a key for each pair i ≤ j. -/
def deal : Prog Oracle Oracle.Ans (Table × (Party → State E)) := do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure (κ.table, fun i => ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k,
    fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩)
/-- How the calls of a party's code are answered. -/
def primitives (keys : Party → Key) : (x : Call E) → Prog Oracle Oracle.Ans x.Ans
  | .oracle z => call z
  | .hash x => pure (F.hash x)
  | .prf j x => pure (F.prf (keys j) x)
/-- The input that a command or a message gives to a run. Messages cannot start a run, and a request must name the
party's own key and committee. -/
def input (p : Secrets) : Command types ⊕ Input → Option Input
  | .inl (.other (.inl t)) => some (.start t)
  | .inl (.sign ⟨h, signers, msg, .inr (rid, I)⟩) =>
      if h = ⟨p.table.pk, committee p.T p.N⟩ then some (.sign signers rid I msg) else none
  | .inl _ | .inr (.start _) | .inr (.sign ..) => none
  | .inr x => some x
/-- A party makes the game's note release when it opens its commitments to w in step W1, the first online round, under
the digest of its view. -/
def notes : Output → List (Note types) | .openers view .. => [.release view] | _ => []
def scheme : Scheme types Oracle Oracle.Ans where
  In := Input
  Out := Output
  State := State E
  setup := (fun d => (d.1, d.2, ())) <$> deal F T N
  card _ i := i
  given pub h := h = ⟨pub.pk, committee T N⟩
  coins := pure ()
  step _ r x _ s := onOracles <| (input s.secrets x).elim (pure ((.refused, []), s)) fun x =>
    (fun y => ((y.1, notes y.1), y.2)) <$> (step s r x).via (primitives F s.secrets.keys)
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (Oracle.H x)) 55 pk msg σ

/-- The blocks that honest parties were asked to start, counted at each party: a block for 128 signers counts up to 128
times. -/
def blocks (w : Log (scheme F T N)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.inl t))) .. => t.extra.val + 1 | _ => 0).sum
/-- The attempts that honest parties were asked to open, each named by its batch and number. -/
def attempts (w : Log (scheme F T N)) : Set (Digest × Attempt) :=
  {x | ∃ i run r I, w.Started i run (.sign r) ∧ r.aux = .inr (x.1, I) ∧ x.2 ∈ I}
/-- Static corruption of fewer than T parties, at most 2 ^ 64 blocks and at most 2 ^ 60 attempts. -/
def model : Model (scheme F T N) where
  tolerates c B := #B < c.T
  allows w i run x := let w' := w.add (.step i run x Output.refused [])
    blocks F T N w' ≤ 2 ^ 64 ∧ (attempts F T N w').ncard ≤ 2 ^ 60
abbrev Adversary := Threshold.Adversary (scheme F T N) (Forgery types)
/-- The moment at which a message counts as signed: opened (step W1, the first online round) or answered (step W3, the
last round). -/
inductive Moment | opened | answered
/-- In one run on the request r, party c opened its commitments on the view y.1, answered the openers y.2.1 in step W2,
and answered the values y.2.2 in step W3 for one attempt or more. This holds also if the signers' builds gave other
ciphertexts, so that no lock can open. -/
def Finished (w : Log (scheme F T N)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Party)
    (r : Request types) : Prop := (∃ a, (y.2.2 a).isSome) ∧ ∃ run x x', w.Started c run (.sign r) ∧
  w.Noted c run (.release y.1) ∧ .step c run (.inr (.openers y.2.1)) (.valueShares x) [] ∈ w.events ∧
  .step c run (.inr (.values y.2.2)) (.responseShares x') [] ∈ w.events
/-- No request for the message reached the moment at all its honest signers with the same inputs (TS-UF-4 in the
hierarchy of Bellare, Tessaro and Zhu, read at that moment). -/
def Unsigned : Moment → Log (scheme F T N) → Forgery types → Prop
  | .opened, w, f => ∀ y, (model F T N).New w (w.Released y) true 4 f
  | .answered, w, f => ∀ y, (model F T N).New w (Finished F T N w y) true 4 f
/-- A valid signature on a message that does not count as signed. -/
def goal (moment : Moment) : Goal (scheme F T N) (Forgery types) := (model F T N).forged 4 (Unsigned F T N moment)
/-- The chance that A forges, with the parties of C corrupt. -/
def forge (moment : Moment) (C : Finset Party) (A : Adversary F T N) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C (goal F T N moment) A
end Graupel
