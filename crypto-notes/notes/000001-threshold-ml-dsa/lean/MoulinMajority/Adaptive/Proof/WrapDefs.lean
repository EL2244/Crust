import MoulinMajority.Adaptive.Proof.Sane
import MoulinMajority.Adaptive.Proof.HeldBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.Moves
/-! # The static adversary for a final set C of fallen parties: the two games in one form

A kit holds what differs between the game and the simulator. The game with falls and the static game with a buffer are both written
over a kit. -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
universe u
variable {G : Setup} {α β τ : Type}

/-- Each test of p is matched by a test of q along R, in both directions. -/
def Pair (R : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  (∀ F F', (∀ a b, R a b → F a ≤ F' b) → avg p F ≤ avg q F') ∧ ∀ F F', (∀ a b, R a b → F' b ≤ F a) → avg q F' ≤ avg p F

/-- The move before a step of a signing session, the calls at a first commit, what a party adds to its outputs, and an invariant. -/
structure Kit (G : Setup) (τ : Type) where
  ahead : Transcript G → ℕ → Step → τ → PMF (OutputShares × τ)
  first : World G → PrepRun G → PrepResult G → τ → PMF τ
  add : Task G → Party G → ℕ → τ → PMF OutputShares
  Inv : τ → Prop
abbrev On (τ : Type) := StateT τ PMF
abbrev ownAt (F : Finset (Party G)) (w : World G) (a : PrepRun G) : PartyState G := @World.own (Bad.of F) G w a
abbrev leads (C : Finset (Party G)) (t : Task G) (j : Party G) : Prop := @Task.IsLeader (Bad.of C) G t j
abbrev soundAt (F : Finset (Party G)) (w : World G) (d : Transcript G) : Prop := @World.Sound (Bad.of F) G Task.plan w d
/-- The wide masks of a party that draws them itself. -/
def wideLaw (g : Oracles) (t : Task G) : PMF OutputShares :=
  if t matches .keygen _ then (fixed g drawWideMask).map (Pi.single .wideMask) else pure 0
/-- What the proof asks of a kit. -/
structure Kit.Fine (K : Kit G τ) (g : Oracles) (C : Finset (Party G)) : Prop where
  first_congr : ∀ w w' a a' κ, w'.committed.length = w.committed.length → a'.transcript = a.transcript →
    (∀ j ∉ C, (w'.peerRun a.transcript j).map (ownAt C w') = (w.peerRun a.transcript j).map (ownAt C w)) → K.first w' a' κ = K.first w a κ
  add_in : ∀ t j no x, K.Inv x → j ∈ C → (t.receivers = ∅ → j ∈ G.members t.committee) → K.add t j no x = wideLaw g t
  first_inv : ∀ w a κ x, K.Inv x → ∀ y ∈ (K.first w a κ x).support, K.Inv y
  ahead_inv : ∀ d no s x, K.Inv x → ∀ y ∈ (K.ahead d no s x).support, K.Inv y.2

variable (K : Kit G τ) (g : Oracles) (C : Finset (Party G))
/-- The move v goes to all points of the batch of run a. -/
def bump (s : State G) (a : OnlineRun G) (v : OutputShares) : State G := match a.transcript.task with
  | .batch _ key _ => { s with runs := s.runs.map fun b =>
      if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + zeroOn C key.committee b.party • v) } else b }
  | _ => s
def Kit.hooks : Hooks G (On τ) := ⟨fun p t => (fixed g p).map (·, t), fun _ => pure 0,
  fun a x s t => (K.ahead a.transcript a.own.1 x t).map fun r => (bump C s a r.1, r.2)⟩
def Kit.plus (e : Entry G) : On τ (Entry G) :=
  fun t => (K.add e.transcript.task e.party e.runNo t).map fun v => ({ e with out := e.out + v }, t)

/-! ## The game with falls -/
def Kit.live (F : Finset (Party G)) : Above G where
  σ := State G × τ
  takes t j z := (z.1.share t j).isSome
  enter e z := letI := Bad.of F; ((K.plus e >>= fun e => State.enter (K.hooks g C) e z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
  after x z := letI := Bad.of F; (State.answer (K.hooks g C) x z.1 z.2).map fun r => (r.1.1, r.1.2, r.2)
  lose := id
  Lost _ := False
def Kit.liveMode (F : Finset (Party G)) : Mode G (Laws (K.live g C F)) := letI := Bad.of F
  { mode' Task.plan (K.live g C F) false World.ideal 0 with
    firstCommit := fun w a κ z => (K.first (w.frozen F C) a κ z.2).map fun t => (0, z.1, t) }
/-- A start is taken. -/
def Begins (z : Stand G) (j : Party G) (t : Task G) : Prop :=
  t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ z.fallen ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t j).isSome
def Kit.through (x : Move G) (z : Stand G × τ) : PMF (x.Reply × Stand G × τ) := letI := Bad.of z.1.fallen
  (step Task.plan (K.liveMode g C z.1.fallen) x (z.1.w, z.1.s, z.2)).map fun r => (r.1, { z.1 with w := r.2.1, s := r.2.2.1 }, r.2.2.2)
/-- The host of the game with falls. -/
def Kit.host : Falling G (Stand G × τ)
  | .move (.start j t), z => pure (if Begins z.1 j t then (.sent {}, { z.1 with w := z.1.w.begun Task.plan j t }, z.2) else (.quiet, z))
  | .move (.online (.sign c ts msg)), z => (State.open (K.hooks g C) c ts msg z.1.s z.2).map fun r =>
      (r.1.1.1, { z.1 with s := r.1.2, opened := z.1.opened ++ r.1.1.2 }, r.2)
  | .move (.reply c r p), z => K.through g C (.reply c r (z.1.names c p)) z
  | .move x, z => K.through g C x z
  | .fall j, z => pure (if z.1.May j then (some (z.1.history j), z.1.without j, z.2) else (none, z))

/-- The streams of T at pairs that meet C, and those of T' at all other pairs. -/
def merge (T T' : Table G) : Table G := fun a b => if a ∈ C ∨ b ∈ C then T a b else T' a b
/-- A party outside C has its streams in session I. -/
def Read (w : World G) (I : SessionId G) : Prop := ∃ a ∈ w.runs, a.party ∉ C ∧ a.transcript.sid = some I
/-- The streams of session I become T. -/
def retable (w : World G) (I : SessionId G) (T : Table G) : World G :=
  { w with tables := if (w.tables.lookup I).isSome then w.tables.map (fun y => if y.1 = I then (I, T) else y) else (I, T) :: w.tables }
abbrev hearsAt (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) := @World.hears (Bad.of z.fallen) G z.w c r p
/-- The reply is the first that a party outside C takes in session I. -/
def Opens (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) (I : SessionId G) : Prop := ∃ a ∈ z.w.runs[c]?, a.party ∉ C ∧
  (∃ q, hearsAt z c r (z.names c p) = some (.inr q)) ∧ (took a r).transcript.sid = some I ∧ ¬ Read C z.w I
/-- Before such a reply the streams between parties outside C are drawn again. -/
def fresh : Act G → Stand G → PMF (Stand G)
  | .move (.reply c r p), z => if h : ∃ I, Opens C z c r p I then do
      let T ← (z.w.tables.lookup h.choose).elim (unif (Table G)) pure; let T' ← unif (Table G)
      pure { z with w := retable z.w h.choose (merge C T T') } else pure z
  | _, z => pure z
def Kit.lazy : Falling G (Stand G × τ) := fun x z => (fresh C x z.1).bind fun y => K.host g C x (y, z.2)

/-! ## The static game -/
section
variable [Bad] {m : Type → Type u} [Monad m] (η : Hooks G m) (add : Entry G → m (Entry G))
/-- `Held.shadow` in any universe. -/
def shadow (h : Held G) (p : m (Response G × State G)) (put : List (OnlineRun G) → List (OnlineRun G)) : m (Response G × Held G) :=
  (fun r => (.quiet, { h with s := { h.s with runs := r.2.runs.take h.s.runs.length }, ghosts := put (r.2.runs.drop h.s.runs.length) })) <$> p
/-- `Held.answer` in any universe. -/
def reply : (x : OnlineMove G) → Held G → m (x.Reply × Held G)
  | .next c r p, h => let i := c / 4
    if c % 4 = 0 then (fun y => (y.1, { h with s := y.2 })) <$> State.answer η (.next i r p) h.s
    else if c % 4 = 1 then (if i ∈ h.used then none else h.buf[i]?).elim (pure (.quiet, h)) fun e => do
      let y ← State.enter η (← add (e.rehead r)) h.s; pure (y.1, { h with s := y.2, used := i :: h.used })
    else if c % 4 = 2 then h.buf[i.unpair.1]?.elim (pure (.quiet, h)) fun e => let t := e.transcript.task
      ((t.parties ∪ t.receivers) ∩ G.corrupt).toList.find? (·.val = i.unpair.2) |>.elim (pure (.quiet, h)) fun j =>
        shadow h (State.enter { η with wideMask := fun _ => pure 0 } { e.rehead r with party := j, out := 0 } h.s) (h.ghosts ++ ·)
    else h.ghosts[i]?.elim (pure (.quiet, h)) fun a => shadow h
      (State.answer η (.next h.s.runs.length r p) { h.s with runs := h.s.runs ++ [Held.fitted a r p] }) fun l => h.ghosts.set i (l.headD a)
  | .sign c ts msg, h => let i := c / 2
    if c % 2 = 0 then (fun y => (y.1, { h with s := y.2 })) <$> State.answer η (.sign i ts msg) h.s
    else h.ghosts[i]?.elim (pure (.quiet, h)) fun a => shadow h
      (State.answer η (.sign h.s.runs.length ts msg) { h.s with runs := h.s.runs ++ [a] }) fun l => h.ghosts.set i (l.headD a) ++ l.tail
  | x, h => (fun y => (y.1, { h with s := y.2 })) <$> State.answer η x h.s
end
theorem reply_eq [Bad] {m : Type → Type 1} [Monad m] (η : Hooks G m) (add : Entry G → m (Entry G)) (x : OnlineMove G) (h : Held G) :
    Held.answer η add x h = reply η add x h := by cases x <;> rfl
def Kit.held : Above G where
  σ := Held G × τ
  takes t j z := (z.1.s.share t j).isSome
  enter e z := pure (.quiet, { z.1 with buf := z.1.buf ++ [e.trim] }, z.2)
  after x z := letI := Bad.of C; (reply (K.hooks g C) K.plus x z.1 z.2).map fun r => (r.1.1, r.1.2, r.2)
  lose z := ({ z.1 with lost := true }, z.2)
  Lost z := z.1.lost
def Kit.heldMode : Mode G (Laws (K.held g C)) := letI := Bad.of C
  { mode' Task.plan (K.held g C) true World.ideal 0 with
    firstCommit := fun w a κ z => if ¬ soundAt C w a.transcript then pure (0, (K.held g C).lose z) else
      (K.first w a κ z.2).map fun t => (0, z.1, t) }
/-- The host of the static game. -/
def Kit.static (x : Move G) (z : World G × Held G × τ) : PMF (x.Reply × World G × Held G × τ) :=
  @step (Bad.of C) G Task.plan (K.held g C) (K.heldMode g C) x z
end MoulinMajority.Adaptive.Wrap
