import MoulinHelped.Adaptive.Static.Model.Claims
/-! # The security game for helped Moulin over ideal channels, with corruption during the game

The adversary is the network and the coordinator. All parties start honest. At any time the adversary may let a party fall, up to f
parties of each committee. The game then shows what the party held, as listed below, and the adversary speaks for it from then on.

A committee of N parties has the small parameter set and fixes T and f, with 1 ≤ f < T and max(T, 2 f + 1) ≤ N ≤ 128. So f is at most 63, and f = T - 1 needs N ≥ 2 T - 1. A
batch runs on at least max(T, 2 f + 1) parties and names T of them as signers. Its holders keep the outputs. They are all its parties, or in a
packed batch the signers with the least other parties. Once the batch is ready, each holder forms its share of the deposit, and the holders
that do not sign send theirs to the coordinator. The adversary picks the kind of each online phase: four rounds among the signers, or six
rounds among all holders. Stored shares carry tags, which the parties test before they store.

Static/Model holds a copy of the static model of `MoulinHelped`, without its top claims, its honest coordinator, its rule of selection and its
verdict on key consistency. The one change in the code is that the corrupt set is no part of the setup, so the steps below run the static code
at the set of parties that have fallen so far. Beside the rules on caps and on named streams below, one step differs. A round of four draws the
streams of a transcript at the first step on it, before the signer's test, and forms each pad at the move of its signer. `Witness/Spec` claims
that the earlier draw leaves the chance in the static game unchanged. The copied files claim nothing on falls, and this header goes first where
they differ.

What a fall shows: the streams that the party shares with each other party in each session in which it has a place, also where it has not
begun, the private parts that it got and its dithers in each run, its points after each commit point, with its wide masks, its points of the MAC
keys and masks and its share of the deposit, and its stored shares, with their tags and its share of the tag key. It also shows the party's
streams for the pads of each round of four that some signer has reached, also where it has not sent, and its padded messages in full, with the
terms of its own verdicts that it kept. Nothing is erased. Its runs end. Before a commit point its partners keep the streams that they share with
it, and in a session that a partner joins after the fall the adversary names these streams. In a round of four a signer pads over the signers
that stand at its move, and the adversary names the rest of the pad at each message, also with no fall. So a round closes once all signers that
stand have sent, which may be at a fall.

The caps on key generations, batches, resharings and attempts are read at the end, once for each set D of parties that have fallen. Each
reading counts at the least holder of a run outside D, and for attempts at the least signer. This voids more wins than a single reading at the final set,
but each count is still at most the number that parties began while honest. The caps void a win, where the static game refuses the move. The cap
on runs alone is still enforced. It counts the parts of parties in key generations, batches and resharings, and no online phase. A win counts
under a share whose holder never fell. This drops only keys whose stored shares all lie at fallen parties, at most f in a committee. Such a key
passes no commit point of a batch or a resharing, since at least T - f parties of such a run never fall and hold no share (read by hand, with no claim). A message is signed
once each of the T signers has fallen or has begun the phase while honest, in six rounds or in four. At f = T - 1 one signer that stands is
enough.

What a fall does not show: keys, seeds and their commitments, which the ideal streams replace, the bytes that the samplers read, and the public
values of a ready batch, which follow from the replies and the oracles. So a simulator may choose the streams, dithers, wide masks and pads of a
party as it falls. On bytes this needs programmed oracles and a term for ML-KEM. The streams for the pads of four rounds are a fresh table for each
transcript, where the specification expands the pairwise keys under the label of the other pads after the commit point. The bound f counts falls
over the whole game, also after a resharing, so nothing is claimed for any key once one committee has passed it.

What is left out, beside the limits of the static game. A fall past f in a committee is refused, also where that committee serves other keys
alone. In a resharing the adversary names streams with fallen parties alone, so unequal keys of two parties that both stand are not played. The
static game plays them for pairs with a new party. Also left out are a fall inside a step, a party with places in two committees, committees
named during the game, the rule for the kind of a phase and for falling back to six rounds, identification, ML-KEM and bytes, and the sealed
layer. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α : Type} {m : Type → Type u} [Monad m]

/-- The parties of F count as corrupt. -/
@[reducible] def Bad.of (F : Finset (Party G)) : Bad := ⟨fun n => ∃ j ∈ F, j.val = n⟩
/-- The setup is fit with no corrupt party. -/
def Setup.Fit (G : Setup) : Prop := @Setup.Ok (Bad.of (G := G) ∅) G
/-- F holds at most f parties of each committee. -/
def Setup.Bears (G : Setup) (F : Finset (Party G)) : Prop := ∀ ρ, #(G.members ρ ∩ F) ≤ G.f ρ

/-- A move of the static game, or the fall of a party. -/
inductive Act (G : Setup) | move (x : Move G) | fall (j : Party G)
/-- What a fall shows. -/
structure Shown (G : Setup) where
  (rows : List (SessionId G × (Party G → PairStreams × PairStreams))) (prep : List (Private G × (ℕ → Pair)))
  (online : List (ℕ × OutputShares)) (stored : List (KeyInfo × Vals))
  (pads : List (Transcript G × (Party G → PairStreams × PairStreams))) (formed : List (Transcript G × Vals))
/-- The reply of the static game, or the history of the party. A refused fall gives none. -/
abbrev Act.Reply : Act G → Type | move x => x.Reply | fall _ => Option (Shown G)
/-- The oracle calls. -/
def Act.isOra : Act G → Bool | move x => x.isOra | fall _ => false
/-- The state: the parties that have fallen, in order, the states before and after the commit point, and the openings of signing
sessions, each with its party, task and number of attempts, and the streams for the pads of each round of four, oldest first. -/
structure Stand (G : Setup) where
  (falls : List (Party G)) (w : World G) (s : State G) (opened : List (Party G × Task G × ℕ)) (links : List (Transcript G × Table G))
/-- The parties that have fallen. -/
def Stand.fallen (z : Stand G) : Finset (Party G) := z.falls.toFinset
/-- The empty state. -/
def Stand.init : Stand G := ⟨[], GameState.init.1, GameState.init.2, [], []⟩

/-- The streams, private parts, dithers, points and shares of party j, its streams for pads and its padded messages. -/
def Stand.history (z : Stand G) (j : Party G) : Shown G where
  rows := (z.w.tables.filter fun y => j ∈ y.1.1.parties ∪ y.1.1.receivers).map fun y => (y.1, fun i => (y.2 j i, y.2 i j))
  prep := (z.w.runs.filter (·.party = j)).map (·.own)
  online := (z.s.runs.filter (·.party = j)).map (·.own)
  stored := (z.s.stored.filter (·.1 = j)).map (·.2)
  pads := (z.links.filter fun y => j ∈ y.1.task.signers).map fun y => (y.1, fun i => (y.2 j i, y.2 i j))
  formed := (z.s.fast.marks.filter (·.1.1 = j)).map fun y => (y.1.2, y.2)
/-- The runs of j end, its rounds of four among them, and each run before a commit point that has its streams keeps those that it
shares with j. -/
def Stand.without (z : Stand G) (j : Party G) : Stand G := letI := Bad.of z.fallen; { z with
  falls := z.falls ++ [j]
  w := { z.w with runs := z.w.runs.map fun a =>
    let named (i : Party G) := if a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j) then some ((z.w.own a).streams i) else a.own.1.named i
    { a with own := ({ a.own.1 with named := named }, a.own.2), wait := if a.party = j then none else a.wait } }
  s := { z.s with
    runs := z.s.runs.map fun a => if a.party = j then { a with wait := none, result := none } else a
    fast.waits := z.s.fast.waits.filter fun y => ∀ a ∈ z.s.runs[y.1]?, a.party ≠ j } }

section
variable [Bad]
/-- A start, as in the static game but with no cap on the kind of run. -/
def begin (μ : Mode G m) (j : Party G) (t : Task G) (w : World G) : m (Response G × World G) := do
  if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (← μ.takes t j) then
    let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
    World.settle { w with runs := w.runs ++ [a] } μ w.runs.length a (t.plan.party t j)
  else pure (.quiet, w)
/-- The opening of a signing session, as in the static game but with no cap on attempts. It also gives the entry for the log. -/
def State.open (η : Hooks G m) (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : m ((Response G × List (Party G × Task G × ℕ)) × State G) := do
  let some a := s.runs[c]? | pure ((.quiet, []), s)
  let some (some pool) := a.result | pure ((.quiet, []), s)
  if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none then
    let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
    (fun y => ((y.1, [(a.party, a.transcript.task, ts.length)]), y.2)) <$>
      State.settle η s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) { s with
        runs := s.runs.set c { a with result := some (some left) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩] }
  else pure ((.quiet, []), s)
/-- The same for a session of four rounds. -/
def State.openFour (η : Hooks G m) (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) (s : State G) :
    m ((Response G × List (Party G × Task G × ℕ)) × State G) := do
  let some a := s.runs[c]? | pure ((.quiet, []), s)
  let some (some pool) := a.result | pure ((.quiet, []), s)
  if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ a.party ∈ a.transcript.task.signers then
    let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
    (fun y => ((y.1, [(a.party, a.transcript.task, ts.length)]), y.2)) <$>
      State.fastSettle η s.runs.length x (fastSigning a.transcript.task a.party pool ts msg) { s with
        runs := s.runs.set c { a with result := some (some left) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] }
  else pure ((.quiet, []), s)
/-- The pad of party j over the signers in H, from the streams π. -/
def padAmong (π : Table G) (H : Finset (Party G)) (j : Party G) : Vals := padOver j H (fun i => (π j i, π i j)) .online
/-- A round in the game, on the streams π of its transcript. The signer pads over the signers that stand. The adversary names x, the rest
of the pad, which stands for the pairs with fallen signers and is added also where none has fallen. -/
def State.roundOn (π : Table G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : Vals × State G := let d := a.transcript
  s.formed a f ((f.body (additiveShares d.task a.party a.own.2)).sum + padAmong π (d.task.signers \ G.corrupt) a.party + x)
end
/-- How a round of four gets the streams of a new transcript, by the run that comes first, and what leaves on given streams. -/
structure Rounds (G : Setup) (m : Type → Type 1) where
  (fresh : OnlineRun G → m (Table G)) (pad : Table G → OnlineRun G → Outgoing G OutputShares → Vals → State G → m (Vals × State G))
/-- The hooks beside the list of streams for pads. The streams of a transcript are drawn at the first step on it, and a signer whose test
fails sends zeros. -/
def Rounds.hooks {m : Type → Type 1} [Monad m] (ρ : Rounds G m) (η : Hooks G m) : Hooks G (StateT (List (Transcript G × Table G)) m) where
  lift p l := (·, l) <$> η.lift p
  wideMask h l := (·, l) <$> η.wideMask h
  before a x s l := (·, l) <$> η.before a x s
  pad a f x s l := do
    let (π, l) ← (l.lookup a.transcript).elim ((fun π => (π, l ++ [(a.transcript, π)])) <$> ρ.fresh a) fun π => pure (π, l)
    if f.holds (s.last a) then (·, l) <$> ρ.pad π a f x s else pure ((0, s), l)
/-- In a resharing the adversary names streams with fallen parties alone. -/
def Stand.names (z : Stand G) (c : ℕ) (p : Private G) : Private G :=
  if ∃ a ∈ z.w.runs[c]?, a.transcript.task.receivers ≠ ∅ then { p with named := fun i => if i ∈ z.fallen then p.named i else none } else p
/-- The answer to a move of the static game, at the parties that have fallen. η, μ and ρ are the hooks and the surroundings of the steps. -/
def Stand.move {m : Type → Type 1} [Monad m] (η : Hooks G m) (μ : Mode G (StateT (State G) m)) (ρ : Rounds G m) :
    (x : Move G) → (z : Stand G) → m (x.Reply × Stand G)
  | .start j t, z => letI := Bad.of z.fallen; (fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> (begin μ j t z.w).run z.s
  | .online (.sign c ts msg), z => letI := Bad.of z.fallen
    (fun r => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$> State.open η c ts msg z.s
  | .online (.fastSign c ts msg x), z => letI := Bad.of z.fallen
    (fun r => (r.1.1.1, { z with s := r.1.2, opened := z.opened ++ r.1.1.2, links := r.2 })) <$> State.openFour (ρ.hooks η) c ts msg x z.s z.links
  | .online (.fastNext c r x), z => letI := Bad.of z.fallen
    (fun r => (r.1.1, { z with s := r.1.2, links := r.2 })) <$> State.answer (ρ.hooks η) (.fastNext c r x) z.s z.links
  | .reply c r p, z => letI := Bad.of z.fallen
    (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ (.reply c r (z.names c p)) (z.w, z.s)
  | x, z => letI := Bad.of z.fallen; (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ x (z.w, z.s)
/-- Party j may fall: it has not fallen, and its committee bears one more fall. -/
def Stand.May (z : Stand G) (j : Party G) : Prop := j ∉ z.fallen ∧ G.Bears (insert j z.fallen)
/-- The game's answers. -/
def Stand.answer : (x : Act G) → Stand G → X (x.Reply × Stand G)
  | .move x, z => letI := Bad.of z.fallen; z.move realHooks (mode realHooks fun _ _ _ => pure 0)
      ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩ x
  | .fall j, z => pure (if z.May j then (some (z.history j), z.without j) else (none, z))

/-- The caps, read at the least holder of each run outside D, and for attempts at the least signer, for each set D of parties that have fallen. -/
def Stand.Capped (z : Stand G) : Prop := ∀ D ⊆ z.fallen, letI := Bad.of D
  (∀ t : Task G, z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) ≤ t.cap.2) ∧
  ((z.opened.filter fun y => y.2.1.IsSpender y.1).map (·.2.2)).sum ≤ G.maxAttempts
/-- The place of the stored share that an output names. -/
def Win.place : Win → ℕ | .forged no .. | .key no _ | .shareModP no _ | .shareModQ no _ => no
/-- The output names a share whose holder never fell, and the caps hold. -/
def Stand.Counts (z : Stand G) (o : Win) : Prop := z.Capped ∧ ∀ y ∈ z.s.stored[o.place]?, y.1 ∉ z.fallen
/-- The verdict of the static game at the final set of fallen parties. -/
def Stand.wins (onMu : Bool) (o : Win) (z : Stand G) : X Bool := letI := Bad.of z.fallen
  if z.Counts o then adversaryWins onMu o z.s else pure false
/-- An adversary that may corrupt parties during the game. -/
abbrev Attacker (G : Setup) (α : Type) := Unit → Prog (Act G) Act.Reply α
/-- The game, whose verdict is the step last on the adversary's output and the final state. -/
def gameFalls (last : α → Stand G → X Bool) : Game Unit (Act.Reply (G := G)) α :=
  .on Ora.law (pure ((), Stand.init)) Stand.answer last
end MoulinHelped.Adaptive
