import MoulinMajority.Adaptive.Static.Model.Claims
/-! # The security game over ideal channels, with corruption during the game

The adversary is the network and the coordinator. All parties start honest. At any time the adversary may let a party fall, up to f
parties of each committee. The game then shows what the party held, as listed below, and the adversary speaks for it from then on.

Static/Model holds a copy of the static model, without its claims, its honest coordinator and its rule of selection. The one change in
the code is that the corrupt set is no part of the setup, so each step below runs the static code at the set of parties that have fallen so
far. The copied files claim nothing on falls, and this header goes first where they differ.

What a fall shows: the streams that the party shares with each other party in each session in which it has a place, also where it has
not begun, the private parts that it got and its dithers in each run, its points after each commit point with its wide masks, and its
stored shares. Nothing is erased. Its runs end, and its partners keep the streams that they share with it. In a session that a partner
joins after the fall the adversary names these streams.

The caps on key generations, batches, resharings and attempts are read at the end, at the least party of each run that never fell. They
void a win, where the static game refuses the move. The cap on runs alone is still enforced. A win counts under a share whose holder
never fell. This drops only keys whose stored shares all lie at fallen parties, at most f in a committee. Such a key passes no commit
point of a batch or a resharing, since at least T - f parties of such a run never fall and hold no share. A message is signed once each signer has fallen or has begun the
phase while honest.

What a fall does not show: keys, seeds and their commitments, which the ideal streams replace, and the bytes that the samplers read. So a
simulator may choose the streams, dithers and wide masks of a party as it falls. On bytes this needs programmed oracles and a term for
ML-KEM. The bound f counts falls over the whole game, also after a resharing, so nothing is claimed for any key once one committee has passed it.

What is left out, beside the limits of the static game. A fall past f in a committee is refused, also where that committee serves other
keys alone. In a resharing the adversary names streams with fallen parties alone, so unequal keys of two parties that both stand
are not played. The static game plays them for pairs with a new party. Also left out are a fall inside a step, a party with places in two committees,
committees named during the game, ML-KEM and bytes, and the sealed layer. -/
noncomputable section
namespace MoulinMajority.Adaptive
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
/-- The reply of the static game, or the history of the party. A refused fall gives none. -/
abbrev Act.Reply : Act G → Type | move x => x.Reply | fall _ => Option (Shown G)
/-- The oracle calls. -/
def Act.isOra : Act G → Bool | move x => x.isOra | fall _ => false
/-- The state: the parties that have fallen, in order, the states before and after the commit point, and the openings of signing
sessions, each with its party, task and number of attempts. -/
structure Stand (G : Setup) where (falls : List (Party G)) (w : World G) (s : State G) (opened : List (Party G × Task G × ℕ))
/-- The parties that have fallen. -/
def Stand.fallen (z : Stand G) : Finset (Party G) := z.falls.toFinset
/-- The empty state. -/
def Stand.init : Stand G := ⟨[], GameState.init.1, GameState.init.2, []⟩

/-- The streams, private parts, dithers, points and shares of party j. -/
def Stand.history (z : Stand G) (j : Party G) : Shown G where
  rows := (z.w.tables.filter fun y => j ∈ y.1.1.parties ∪ y.1.1.receivers).map fun y => (y.1, fun i => (y.2 j i, y.2 i j))
  prep := (z.w.runs.filter (·.party = j)).map (·.own)
  online := (z.s.runs.filter (·.party = j)).map (·.own)
  stored := (z.s.stored.filter (·.1 = j)).map (·.2)
/-- The runs of j end, and each run that has its streams keeps those that it shares with j. -/
def Stand.without (z : Stand G) (j : Party G) : Stand G := letI := Bad.of z.fallen; { z with
  falls := z.falls ++ [j]
  w := { z.w with runs := z.w.runs.map fun a =>
    let named (i : Party G) := if a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j) then some ((z.w.own a).streams i) else a.own.1.named i
    { a with own := ({ a.own.1 with named := named }, a.own.2), wait := if a.party = j then none else a.wait } }
  s := { z.s with runs := z.s.runs.map fun a => if a.party = j then { a with wait := none, result := none } else a } }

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
end
/-- In a resharing the adversary names streams with fallen parties alone. -/
def Stand.names (z : Stand G) (c : ℕ) (p : Private G) : Private G :=
  if ∃ a ∈ z.w.runs[c]?, a.transcript.task.receivers ≠ ∅ then { p with named := fun i => if i ∈ z.fallen then p.named i else none } else p
/-- The answer to a move of the static game, at the parties that have fallen. η and μ are the hooks and the surroundings of the steps. -/
def Stand.move {m : Type → Type 1} [Monad m] (η : Hooks G m) (μ : Mode G (StateT (State G) m)) :
    (x : Move G) → (z : Stand G) → m (x.Reply × Stand G)
  | .start j t, z => letI := Bad.of z.fallen; (fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> (begin μ j t z.w).run z.s
  | .online (.sign c ts msg), z => letI := Bad.of z.fallen
    (fun r => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$> State.open η c ts msg z.s
  | .reply c r p, z => letI := Bad.of z.fallen
    (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ (.reply c r (z.names c p)) (z.w, z.s)
  | x, z => letI := Bad.of z.fallen; (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ x (z.w, z.s)
/-- Party j may fall: it has not fallen, and its committee bears one more fall. -/
def Stand.May (z : Stand G) (j : Party G) : Prop := j ∉ z.fallen ∧ G.Bears (insert j z.fallen)
/-- The game's answers. -/
def Stand.answer : (x : Act G) → Stand G → X (x.Reply × Stand G)
  | .move x, z => letI := Bad.of z.fallen; z.move realHooks (mode realHooks fun _ _ _ => pure 0) x
  | .fall j, z => pure (if z.May j then (some (z.history j), z.without j) else (none, z))

/-- The caps, read at the least party of each run that never fell. -/
def Stand.Capped (z : Stand G) : Prop := letI := Bad.of z.fallen
  (∀ t : Task G, z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) ≤ t.cap.2) ∧
  ((z.opened.filter fun y => y.2.1.IsLeader y.1).map (·.2.2)).sum ≤ G.maxAttempts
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
end MoulinMajority.Adaptive
