import MoulinMajority.Adaptive.Statement
import MoulinMajority.Adaptive.Proof.Static
import MoulinMajority.Adaptive.Static.Proof.Simulation.Steps
/-! # The steps of the proof

All steps are at one table g of the oracles. The game with falls loses at a first commit that is not sound for the parties that have not
fallen (Checks), and when a resharing splits a key (Splits). For each final set C of fallen parties a static adversary that holds C plays
its parties by the honest code until they fall (Wraps). It meets the static game, in which entries past the commit point wait in a
buffer, and in which shadows of the parties of C make the simulator call the ideal signer when these parties move. The static proof
carries this game to a simulator whose moves are 0 on C (Wides, Sums, Links, Hands), which is then read in the game with falls (Wraps,
Ahead). Last, one party after the other leaves the set that the simulator is told (OneMore). -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α τ : Type} (g : Oracles)

/-! ## The game with falls at a fixed table -/
abbrev Falling (G : Setup) (σ : Type) := (x : Act G) → σ → PMF (x.Reply × σ)
/-- The move from z to z' is a first commit that is not sound for the parties that have not fallen. -/
def Stand.Spoils (z z' : Stand G) : Prop := letI := Bad.of z'.fallen
  z.w.committed.length < z'.w.committed.length ∧ ∃ I ∈ z'.w.committed.getLast?, ∃ a ∈ z'.w.runs,
    a.transcript.sid = some I.1 ∧ a.result.isSome ∧ ¬ z'.w.Sound Task.plan a.transcript
/-- The host with a flag for such moves. -/
def flagged (h : Falling G (Stand G × τ)) : Falling G ((Stand G × τ) × Bool) :=
  fun x z => (h x z.1).map fun r => (r.1, r.2, z.2 || decide (z.1.1.Spoils r.2.1))
def realHost : Falling G (Stand G × Unit) := fun x z => (fixed g (Stand.answer x z.1)).map fun r => (r.1, r.2, ())
def realPay (o : Win) (z : Stand G) : ℝ≥0∞ := fixed g (z.wins true o) true
/-- The shares of parties that have not fallen disagree on a key. -/
def Stand.Split (z : Stand G) : Prop := letI := Bad.of z.fallen; z.s.Split
abbrev SimStand (G : Setup) := Stand G × Notes G × List KeyState
/-- A simulator beside the ideal signer. -/
def boxed (f : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)) : Falling G (SimStand G) :=
  fun x z => (onBox G g (f x (z.1, z.2.1)) z.2.2).map fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)
def simHost (P : Finset (Party G)) : Falling G (SimStand G) := boxed g (Sim.answer P)
def simWin (o : Win) (z : SimStand G) : ℝ≥0∞ := letI := Bad.of z.1.fallen
  if z.1.Counts o then avg (onBox G g (Sim.last o z.1.s) z.2.2) fun r => fixed g (verdict r.1 r.2) true else 0
def SimStand.init : SimStand G := (.init, ⟨[], []⟩, [])
/-- The value of a simulator on the event E of the list of falls, with no flag. -/
def simOn (h : Falling G (SimStand G)) (E : List (Party G) → Prop) (A : Prog (Act G) Act.Reply Win) : ℝ≥0∞ :=
  Hop.val (flagged h) (fun o z => if z.2 = false ∧ E z.1.1.falls then simWin g o z.1 else 0) A (SimStand.init, false)
/-- The value of the game on the final set C, with no flag and no split. -/
def realOn (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win) : ℝ≥0∞ :=
  Hop.val (flagged (realHost g)) (fun o z => if z.2 = false ∧ ¬ z.1.1.Split ∧ z.1.1.fallen = C then realPay g o z.1.1 else 0) A ((.init, ()), false)

/-! ## The simulator that draws late -/
/-- The draws of a first commit. -/
def lateLaw (G : Setup) : PMF (Coins G) := (coinLaw G).map fun ω => { ω with T := 0, dith := 0, wide := 0 }
section
variable [Bad]
def Sim.firstLate (w : World G) (a : PrepRun G) (κ : PrepResult G) : Sims G Unit := fun n => do
  let ω ← sample (lateLaw G); let y ← Sim.opening w a κ n.coins.length ω
  pure ((), ⟨n.coins ++ [ω], n.moved ++ [y]⟩)
def Sim.addLate (e : Entry G) : Sims G (Entry G) := fun n => do
  let t := e.transcript.task
  let v ← if t matches .keygen _ ∧ ¬ t.IsLeader e.party then viaIdeal drawWideMask else pure 0
  pure ({ e with out := e.out + Pi.single .wideMask v +
    (n.moved[e.runNo]?.bind fun y => n.coins[y.k]?.map fun ω => y.added ω t e.party).getD 0 }, n)
end
def Sim.lateMode (F D : Finset (Party G)) : Mode G (StateT (State G) (Sims G)) := { Sim.modeAt F D with
  table := fun _ s n => (fun T => ((T, s), n)) <$> sample (unif _)
  dither := fun _ a s n => (fun v => ((nth v, s), n)) <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow)
  firstCommit := fun w a κ s => (fun _ => (0, s)) <$> @Sim.firstLate G (Bad.of D) (w.frozen F D) a κ
  enter := fun e s => do let e ← @Sim.addLate G (Bad.of D) e; letI := Bad.of F; State.enter (Sim.hooksAt D) e s }
/-- It is told the set C, and patches nothing. -/
def Sim.late (C : Finset (Party G)) : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)
  | .move x, z => let D := z.1.fallen ∪ C
    (fun r => (r.1.1, r.1.2, r.2)) <$> (z.1.move (Sim.hooksAt D) (Sim.lateMode z.1.fallen D) x).run z.2
  | .fall j, z => pure (if z.1.May j then (some (z.1.history j), z.1.without j, z.2) else (none, z))

/-! ## The static game with a buffer and shadows -/
/-- The state after the commit point, the entries that World has passed, those that have been released, the shadows and a mark for a loss. -/
structure Held (G : Setup) where (s : State G) (buf : List (Entry G)) (used : List ℕ) (ghosts : List (OnlineRun G)) (lost : Bool)
def Held.init : Held G := ⟨GameState.init.2, [], [], [], false⟩
/-- The entry with r as the reply to the commit echo. -/
def Entry.rehead (e : Entry G) (r : Broadcast G) : Entry G := { e with transcript := ⟨e.transcript.task, r :: e.transcript.past.tail⟩ }
/-- The entry without the places that its party does not read. -/
def Entry.trim (e : Entry G) : Entry G := { e with out := match e.transcript.task with
  | .reshare .. => fill e.transcript.task e.party 0 e.out | _ => e.out }
section
variable [Bad] {m : Type → Type 1} [Monad m] (η : Hooks G m) (add : Entry G → m (Entry G))
/-- A step p of a shadow, which stands last in the list of runs while it moves. Only what the hooks do to other runs stays. -/
def Held.shadow (h : Held G) (p : m (Response G × State G)) (put : List (OnlineRun G) → List (OnlineRun G)) : m (Response G × Held G) :=
  (fun r => (.quiet, { h with s := { h.s with runs := r.2.runs.take h.s.runs.length }, ghosts := put (r.2.runs.drop h.s.runs.length) })) <$> p
/-- The shadow takes its own entry from the reply. -/
def Held.fitted (a : OnlineRun G) (r : Broadcast G) (p : Private G) : OnlineRun G := { a with log := a.log.modifyHead fun y =>
  (y.1, { y.2 with entry := fun _ => (if y.1.spread then p.received false else r.list) a.party }) }
/-- The number of a move names its kind: a reply to a run, the release of an entry, a new shadow, or a reply to a shadow. -/
def Held.answer : (x : OnlineMove G) → Held G → m (x.Reply × Held G)
  | .next c r p, h => let i := c / 4
    if c % 4 = 0 then (fun y => (y.1, { h with s := y.2 })) <$> State.answer η (.next i r p) h.s
    else if c % 4 = 1 then (if i ∈ h.used then none else h.buf[i]?).elim (pure (.quiet, h)) fun e => do
      let y ← State.enter η (← add (e.rehead r)) h.s; pure (y.1, { h with s := y.2, used := i :: h.used })
    else if c % 4 = 2 then h.buf[i.unpair.1]?.elim (pure (.quiet, h)) fun e => let t := e.transcript.task
      ((t.parties ∪ t.receivers) ∩ G.corrupt).toList.find? (·.val = i.unpair.2) |>.elim (pure (.quiet, h)) fun j =>
        h.shadow (State.enter { η with wideMask := fun _ => pure 0 } { e.rehead r with party := j, out := 0 } h.s) (h.ghosts ++ ·)
    else h.ghosts[i]?.elim (pure (.quiet, h)) fun a => h.shadow
      (State.answer η (.next h.s.runs.length r p) { h.s with runs := h.s.runs ++ [Held.fitted a r p] }) fun l => h.ghosts.set i (l.headD a)
  | .sign c ts msg, h => let i := c / 2
    if c % 2 = 0 then (fun y => (y.1, { h with s := y.2 })) <$> State.answer η (.sign i ts msg) h.s
    else h.ghosts[i]?.elim (pure (.quiet, h)) fun a => h.shadow
      (State.answer η (.sign h.s.runs.length ts msg) { h.s with runs := h.s.runs ++ [a] }) fun l => h.ghosts.set i (l.headD a) ++ l.tail
  | x, h => (fun y => (y.1, { h with s := y.2 })) <$> State.answer η x h.s
variable (G) in
/-- The game's own steps after the commit point. -/
def heldOn (wide : Bool → X Vals) : Above G where
  σ := Held G
  takes t j h := (h.s.share t j).isSome
  enter e h := pure (.quiet, { h with buf := h.buf ++ [e.trim] })
  after x h := fixed g (Held.answer (plainHooks wide) pure x h)
  lose h := { h with lost := true }
  Lost h := h.lost
def heldPay {wide : Bool → X Vals} : Pay (heldOn G g wide) Win := fun o h => lined g o (h.s, h.lost)
def heldMode (k : ℕ) : Mode G (Laws (heldOn G g fun _ => drawWideMask)) := mode' Task.plan _ true World.ideal k
def heldMid (aim : Aim G) : Mode G (Laws (heldOn G g midWide)) := let U := heldOn G g midWide; let μ := mode' Task.plan U true aim G.maxRuns
  { μ with firstCommit := fun w a κ => do
      let v ← μ.firstCommit w a κ; let u ← U.pick (each 1301 fun _ => gauss sW)
      pure (v + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0)) }
def Sim.freeHooks : Hooks G (Sims G) := ⟨fun p n => (·, n) <$> viaIdeal p, fun _ => pure 0, Sim.ahead⟩
variable (G) in
/-- The simulator's steps after the commit point. -/
def freeOn : Above G where
  σ := Held G × Notes G × List KeyState
  takes t j z := (z.1.s.share t j).isSome
  enter e z := pure (.quiet, { z.1 with buf := z.1.buf ++ [e.trim] }, z.2)
  after x z := (onBox G g ((Held.answer Sim.freeHooks Sim.addLate x z.1).run z.2.1) z.2.2).map
    fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)
  lose z := ({ z.1 with lost := true }, z.2)
  Lost z := z.1.lost
def freePay : Pay (freeOn G g) Win := fun o z => if z.1.lost then 0 else simPay g o (z.1.s, z.2.2)
/-- The first commit. A resharing whose number is k or more moves its secrets as the game above does. -/
def freeFirst (k : ℕ) (w : World G) (a : PrepRun G) (κ : PrepResult G) : Laws (freeOn G g) (Party G → OutputShares) := fun z =>
  if ¬ w.Sound Task.plan a.transcript then pure (0, (freeOn G g).lose z) else do
    let r ← onBox G g ((Sim.firstLate w a κ).run z.2.1) z.2.2
    let v ← if a.transcript.task.receivers ≠ ∅ ∧ ¬ ∃ n ∈ w.index a.transcript, n < k then
      (do pure (w.added a κ (← w.handed a κ) (← unif (Table G)))) else pure 0
    pure (v, z.1, r.1.2, r.2)
def freeMode (k : ℕ) : Mode G (Laws (freeOn G g)) := { mode' Task.plan (freeOn G g) true World.ideal 0 with firstCommit := freeFirst g k }
def freeWorth (k : ℕ) (B : Prog (Move G) Move.Reply Win) : ℝ≥0∞ := worth Task.plan (freeMode g k) (freePay g) B (Held.init, ⟨[], []⟩, [])
end

/-! ## The steps -/
def EndsFalls : Prop := ∀ (G : Setup) g (A : Attacker G Win), (fixed g ((gameFalls (Stand.wins true)).play A) true =
    Hop.val (realHost g) (fun o z => realPay g o z.1) (A ()) (.init, ())) ∧
  fixed g ((idealGame G.caps).play ((simulatorFalls G).run A)) true = Hop.val (simHost g ∅) (simWin g) (A ()) SimStand.init
def Checks : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (realHost g)) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤ G.maxRuns * G.sets * .ofReal (2 ^ (-329.2 : ℝ))
def Splits : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (realHost g)) (fun _ z => if z.2 = false ∧ z.1.1.Split ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤ G.maxRuns * G.sets ^ 2 / 2 ^ 690
def Wraps : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win), G.Fit → G.Bears C → letI := Bad.of C
  ∃ B : Prog (Move G) Move.Reply Win, realOn g C A ≤ worth Task.plan (heldMode g 0) (heldPay g) B Held.init ∧
    freeWorth g G.maxRuns B ≤ simOn g (boxed g (Sim.late C)) (·.toFinset = C) A
section
variable [Bad]
def HeldOk : Prop := ∀ (G : Setup) g, (∀ wide, (heldOn G g wide).Ok (heldPay g)) ∧ (freeOn G g).Ok (freePay g)
def WidesHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worth Task.plan (heldMode g G.maxRuns) (heldPay g) B Held.init ≤
  .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worth Task.plan (heldMid g World.ideal) (heldPay g) B Held.init
def SumsHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worth Task.plan (heldMid g World.ideal) (heldPay g) B Held.init ≤
  .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worth Task.plan (heldMid g fun w => w.idealOn Task.blurred) (heldPay g) B Held.init
def LinksHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok →
  worth Task.plan (heldMid g fun w => w.idealOn Task.blurred) (heldPay g) B Held.init ≤ freeWorth g 0 B
def HandsBack : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win) k, G.Ok → freeWorth g k B ≤ freeWorth g (k + 1) B
end
def Ahead : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win), G.Fit → G.Bears C →
  simOn g (boxed g (Sim.late C)) (·.toFinset = C) A ≤ simOn g (simHost g C) (·.toFinset = C) A
/-- The first falls are those of P, and j is next. -/
def Next (P : Finset (Party G)) (j : Party G) (l : List (Party G)) : Prop := (l.take #P).toFinset = P ∧ l[#P]? = some j
def OneMore : Prop := ∀ (G : Setup) g (P : Finset (Party G)) j (A : Prog (Act G) Act.Reply Win), G.Fit → j ∉ P → G.Bears (insert j P) →
  simOn g (simHost g (insert j P)) (Next P j) A ≤ simOn g (simHost g P) (Next P j) A
end MoulinMajority.Adaptive
