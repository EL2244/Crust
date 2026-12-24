import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.FlowStageDefs
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
/-! # The game with falls at a fixed table, written out move by move -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {β τ : Type} (g : Oracles)

def nextOf [Bad] (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G) : Response G × State G := match s.runs[c]? with
  | none => (.quiet, s)
  | some a => match a.take s.tags (fun _ => False) r p with
    | none => (.quiet, s)
    | some (.inl x) => (x, s.put c (a.took r))
    | some (.inr P) => (s.put c (a.took r)).ends g c (a.took r) P
def openOf (s : State G) (c : ℕ) (ts : List ℕ) (msg : Bytes) : (Response G × List (Party G × Task G × ℕ)) × State G :=
  match s.runs[c]? with
  | some a => match a.result with
    | some (some pool) => if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none then
        let y := State.ends g { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] } s.runs.length (a.wave ts msg)
          ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
        ((y.1, [(a.party, a.transcript.task, ts.length)]), y.2)
      else ((.quiet, []), s)
    | _ => ((.quiet, []), s)
  | none => ((.quiet, []), s)
def enterOf (e : Entry G) (s : State G) (u : Vals) : Response G × State G := (s.add (e.run s u)).ends g s.runs.length (e.run s u) e.flow
def wideLaw (e : Entry G) : PMF Vals := match e.transcript.task with | .keygen _ => fixed g drawWideMask | _ => pure 0
def passed (w : World G) (I : SessionId G) : World G := if (w.committed.lookup I).isSome then w else w.with I 0
def landed (z : Stand G) (w : World G) (c : ℕ) (a : PrepRun G) : PreCommit G (PrepResult G) → PMF (Response G × Stand G) :=
  letI := Bad.of z.fallen; fun
  | .send s k => pure (.sent (s.body (w.own a)), { z with w := w.flown c a s k })
  | .done κ => let a' : PrepRun G := { a with result := some κ }; let w₁ : World G := { w with runs := w.runs.set c a' }
    a.transcript.sid.elim (pure (.quiet, { z with w := w₁ })) fun I => let e := (passed w₁ I).entryAt I a' κ
      (wideLaw g e).map fun u => ((enterOf g e z.s u).1, { z with w := passed w₁ I, s := (enterOf g e z.s u).2 })
  | _ => pure (.quiet, { z with w := { w with runs := w.runs.set c a } })
def dithers (a : PrepRun G) : PMF (ℕ → Pair) := if Draws a then nth <$> each 64 fun _ => dither a.transcript.task.roundingRow else pure a.own.2
def Begins (z : Stand G) (j : Party G) (t : Task G) : Prop :=
  t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ z.fallen ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t j).isSome
def stopped (z : Stand G) (c : ℕ) (a : PrepRun G) : Stand G := { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }
/-- A round of four beside the list l of streams for pads. -/
def padOf [Bad] (l : List (Transcript G × Table G)) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    PMF ((Vals × State G) × List (Transcript G × Table G)) :=
  ((l.lookup a.transcript).elim ((unif (Table G)).map fun π => (π, l ++ [(a.transcript, π)])) fun π => pure (π, l)).map
    fun y => (if f.holds (s.last a) then s.roundOn y.1 a f x else (0, s), y.2)
/-- Run c, which is a, goes on with the steps p of four rounds. -/
def briefOf [Bad] (l : List (Transcript G × Table G)) (s : State G) (c : ℕ) (a : OnlineRun G) (x : Vals) (p : PostCommit G Unit) :
    PMF ((Response G × State G) × List (Transcript G × Table G)) := match p.head g with
  | .send f k => (padOf l a f x (s.called g a p)).map fun r => (r.1.2.flew c a f k r.1.1, r.2)
  | _ => pure ((.quiet, s.called g a p), l)
def shortened (s : State G) (c : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) : State G :=
  { s with runs := s.runs.set c (a.left pool ts) ++ [a.short ts msg] }
def fourOf (z : Stand G) (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) : PMF (Response G × Stand G) := letI := Bad.of z.fallen
  match z.s.runs[c]? with
  | some a => match a.result with
    | some (some pool) =>
      if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ a.party ∈ a.transcript.task.signers then
        (briefOf g z.links (shortened z.s c a pool ts msg) z.s.runs.length (a.short ts msg) x
          (fastSigning a.transcript.task a.party pool ts msg)).map fun r =>
            (r.1.1, { z with s := r.1.2, opened := z.opened ++ [(a.party, a.transcript.task, ts.length)], links := r.2 })
      else pure (.quiet, z)
    | _ => pure (.quiet, z)
  | none => pure (.quiet, z)
def onwardOf (z : Stand G) (c : ℕ) (r : Broadcast G) (x : Vals) : PMF (Response G × Stand G) := letI := Bad.of z.fallen
  match z.s.runs[c]?, z.s.fast.waits.lookup c with
  | some a, some k => (briefOf g z.links (z.s.onward c a r) c (a.on r) x (k r 0)).map fun y => (y.1.1, { z with s := y.1.2, links := y.2 })
  | _, _ => pure (.quiet, z)
/-- The states after a move of a session of four rounds. -/
inductive Short (s : State G) : State G → Prop
  | opens (c a pool ts msg y) : s.runs[c]? = some a → a.result = some (some pool) → (shortened s c a pool ts msg).Briefly g s.runs.length
      (a.short ts msg) (fastSigning a.transcript.task a.party pool ts msg) y → Short s y.2
  | goes (c a k r y) : s.runs[c]? = some a → (c, k) ∈ s.fast.waits → (s.onward c a r).Briefly g c (a.on r) (k r 0) y → Short s y.2
def plays (z : Stand G) : (x : Act G) → PMF (x.Reply × Stand G) := letI := Bad.of z.fallen; fun
  | .fall j => pure (if z.May j then (some (z.history j), z.without j) else (none, z))
  | .move (.start j t) => pure (if Begins z j t then (.sent {}, { z with w := z.w.begun Task.plan j t }) else (.quiet, z))
  | .move .look => pure ((z.w.tags, z.w.runs.length), z)
  | .move (.abort c) => pure (match z.w.runs[c]? with
    | none => (.quiet, z)
    | some a => (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
        .disclosed (z.w.own a).streams a.own.2 else .quiet, stopped z c a))
  | .move (.reply c r p) => match z.w.runs[c]?, z.w.hears c r (z.names c p) with
    | some a, some (.inr k) => (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).bind fun w => (dithers a).bind fun v =>
        landed g z w c (heard a r (z.names c p) v) k
    | some a, some (.inl x) => pure (x, stopped z c a)
    | _, _ => pure (.quiet, z)
  | .move (.online (.ora y)) => pure (g y, z)
  | .move (.online .look) => pure ((z.s.tags, z.s.runs.map (·.log.head?.elim .other (·.1.step)), z.s.stored.map fun y => (y.1, y.2.1)), z)
  | .move (.online (.next c r p)) => pure ((nextOf g z.s c r p).1, { z with s := (nextOf g z.s c r p).2 })
  | .move (.online (.sign c ts msg)) =>
    pure ((openOf g z.s c ts msg).1.1, { z with s := (openOf g z.s c ts msg).2, opened := z.opened ++ (openOf g z.s c ts msg).1.2 })
  | .move (.online (.fastSign c ts msg x)) => fourOf g z c ts msg x
  | .move (.online (.fastNext c r x)) => onwardOf g z c r x
  | .move (.online (.peek c r)) => pure (z.s.peeked g c r, z)
/-- The states that one move can reach. -/
inductive Went (z : Stand G) : Stand G → Prop
  | same : Went z z
  | fall (j) : z.May j → Went z (z.without j)
  | start (j t) : Begins z j t → Went z { z with w := z.w.begun Task.plan j t }
  | stop (c a) : z.w.runs[c]? = some a → Went z (stopped z c a)
  | reply (c r p a k w v y) : z.w.runs[c]? = some a → @World.hears (Bad.of z.fallen) G z.w c r (z.names c p) = some (.inr k) →
      w ∈ (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).support → v ∈ (dithers a).support →
      y ∈ (landed g z w c (@heard (Bad.of z.fallen) G a r (z.names c p) v) k).support → Went z y.2
  | next (c r p) : Went z { z with s := (@nextOf G g (Bad.of z.fallen) z.s c r p).2 }
  | sign (c ts msg) : Went z { z with s := (openOf g z.s c ts msg).2, opened := z.opened ++ (openOf g z.s c ts msg).1.2 }
  | three (s o π) : Short g z.s s → Went z { z with s := s, opened := o, links := π }
/-- The session whose streams were drawn at place k. -/
def sessionAt (w : World G) (k : ℕ) : Option (SessionId G) := (w.tables.reverse.map (·.1))[k]?
end MoulinHelped.Adaptive.Apart
