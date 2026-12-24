import MoulinHelped.Adaptive.Statement
import MoulinHelped.Adaptive.Proof.Static
import MoulinHelped.Adaptive.Static.Proof.Fast.UpChain
import MoulinHelped.Adaptive.Static.Proof.Simulation.Plan
/-! # The steps of the proof

All steps are at one table g of the oracles. The game with falls loses at a first commit that is not sound for the parties that have not
fallen (Checks), when a false share passes the tag test or the test meets the event Guessed (Splits), and when a MAC or a verdict misses a false
value (Lies). Guessed holds in a resharing if the points of the test do not fit their degree, or if the tag key was opened falsely and the
adversary guessed the blinding value. For each final set C of fallen parties a static adversary that holds C plays
its parties by the honest code until they fall (Wraps). It meets the static game, in which entries past the commit point wait in a
buffer, and in which shadows of the parties of C make the simulator call the ideal signer when these parties move. The static proof
carries this game to a simulator whose moves are 0 on C (Briefs, Wides, Sums, Links, Hands), which is then read in the game with falls (Wraps,
Ahead). Last, one party after the other leaves the set that the simulator is told (OneMore). -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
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
/-- The runs and the stored shares of the parties outside C. -/
def State.outside (C : Finset (Party G)) (s : State G) : State G :=
  { s with runs := s.runs.filter (·.party ∉ C), stored := s.stored.filter (·.1 ∉ C) }
/-- What party j holds in the key generation or resharing with number no. -/
def State.tested (s : State G) (no : ℕ) (j : Party G) : OutputShares :=
  (s.runs.find? fun b => ¬ b.transcript.task matches .batch .. ∧ b.party = j ∧ b.own.1 = no).elim 0 (·.own.2)
/-- Each honest party that tests tags in the session of run a has passed its commit point. -/
def State.Present [Bad] (s : State G) (a : OnlineRun G) : Prop :=
  ∀ j ∈ a.transcript.task.testers \ G.corrupt, ∃ b ∈ s.runs, ¬ b.transcript.task matches .batch .. ∧ b.party = j ∧ b.own.1 = a.own.1
/-- An honest new party has sent round 4 of the tag test in a resharing. The honest points of the test do not fit their degree, or the tag key
was opened falsely and the gap is 0, with the key or with 0 in place of the key. The last two are guesses of the blinding value. -/
def State.Guessed [Bad] (s : State G) : Prop := ∃ a ∈ s.runs, a.party ∉ G.corrupt ∧ a.transcript.task matches .reshare .. ∧ s.Present a ∧
  ∃ y ∈ a.log, ∃ of x u, y.1.step = .tag 4 of x u ∧ let t := a.transcript.task; let o := s.tested a.own.1
    (¬ ∃ c, ∀ j ∈ t.receivers \ G.corrupt, cut (48, 96) (o j .tagTest) = curve (t.degree true) c (G.point j)) ∨
    ∃ b ∈ s.runs, b.party ∉ G.corrupt ∧ b.transcript.task matches .keygen _ ∧ s.Present b ∧
      (∃ z ∈ s.stored, z.1 = b.party ∧ z.2.1.keyNo = of ∧ z.2.1.runNo = b.own.1) ∧
      let made := secretOf b.transcript.task.parties b.transcript.task.f (s.tested b.own.1)
      let key := cut (2944, 1280) fun k => ((made .key k).1, ((made .key k).1.valMinAbs : Fq))
      let tot := secretOf t.receivers (t.degree true) o; let e := element (tot .tagTest); let v := x (Pi.single .keyMask (tot .keyMask))
      let gap := tagKey v * combineBy (e 7) (shareBlock v) - combineBy (e 7) (tagAt v) + (element u 0 - (e 0 * e 1 - e 2))
      let gap' := gap - (tagKey v - element (made .macKeys) 1) * combineBy (e 7) (shareBlock key)
      gap.1 ≠ gap'.1 ∧ (gap.1 = 0 ∨ gap'.1 = 0) ∨ gap.2 ≠ gap'.2 ∧ (gap.2 = 0 ∨ gap'.2 = 0)
/-- The shares of parties that have not fallen disagree on a key, or a tag test among them has met such a case. -/
def Stand.Split (z : Stand G) : Prop := letI := Bad.of z.fallen; (z.s.outside z.fallen).Torn ∨ (z.s.outside z.fallen).Guessed
/-- An honest signer has formed its message on d in round 3 or 4, and a MAC or its verdict has missed a false value. -/
def State.Lied [Bad] (s : State G) : Prop := ∃ a ∈ s.runs, a.party ∉ G.corrupt ∧ ∃ S key K, a.transcript.task = .batch S key K ∧
  ∃ r ∈ Icc 2 3, ∃ d : Transcript G, d.task = a.transcript.task ∧ d.past <:+ a.transcript.past ∧
    (∀ k ≤ r, (a.party, (⟨d.task, d.past.drop k⟩ : Transcript G)) ∈ s.fast.marks.map (·.1)) ∧
    (a.party, (⟨d.task, d.past.drop (r + 1)⟩ : Transcript G)) ∉ s.fast.marks.map (·.1) ∧ ∃ y ∈ a.log,
      let ts := (d.past.getD r {}).request.1; let w := (d.past.getD (r - 1) {}).sum
      let tot := secretOf d.task.parties d.task.f (s.sharesOf a.own.1)
      ∃ τ ∈ ts, let lie := ∃ n < 1536, (w (1536 * ts.idxOf τ + n)).2 ≠ imaged (g (.a key.rho)) τ tot n
        let gap (v : ℕ → Option Moulin.Fp) := MacField.wide (macOf d.task τ tot) + MacField.element (d.past.headD {}).sum ((ts.filter (v · ≠ none)).idxOf τ)
        match y.1.step with
        | .accept v => r = 2 ∧ v τ ≠ none ∧ lie ∧ (gap v).2 = 0
        | .release v => r = 3 ∧ v τ ≠ none ∧ (lie ∨ (gap v).1 = 0 ∧ ∃ y' ∈ a.log, ∃ c, y'.1.step = .testValue c ∧
            ∃ b ∈ s.runs, b.own.1 = a.own.1 ∧ ∃ p ∈ b.result.join, ¬ (v τ = some (testShare d.task p.maskedKey ((c τ).getD 0) τ tot) ∧
              ∑ i ∈ range 120 with Admitted d.task.row ((v τ).getD 0) i, (tot (.noise τ) (1 + i)).1 = 1))
        | _ => False
def Stand.Lied (z : Stand G) : Prop := letI := Bad.of z.fallen; z.s.Lied g
abbrev SimStand (G : Setup) := Stand G × Notes G × List KeyState
/-- A simulator beside the ideal signer. -/
def boxed (f : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)) : Falling G (SimStand G) :=
  fun x z => (onBox G g (f x (z.1, z.2.1)) z.2.2).map fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)
def simHost (P : Finset (Party G)) : Falling G (SimStand G) := boxed g (Sim.answer P)
def simWin (o : Win) (z : SimStand G) : ℝ≥0∞ := letI := Bad.of z.1.fallen
  if z.1.Counts o then avg (onBox G g (Sim.last o z.1.s) z.2.2) fun r => fixed g (verdict r.1 r.2) true else 0
def SimStand.init : SimStand G := (.init, { coins := [], moved := [] }, [])
/-- The value of a simulator on the event E of the list of falls, with no flag. -/
def simOn (h : Falling G (SimStand G)) (E : List (Party G) → Prop) (A : Prog (Act G) Act.Reply Win) : ℝ≥0∞ :=
  Hop.val (flagged h) (fun o z => if z.2 = false ∧ E z.1.1.falls then simWin g o z.1 else 0) A (SimStand.init, false)
/-- The value of the game on the final set C, with no flag and no split. -/
def realOn (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win) : ℝ≥0∞ :=
  Hop.val (flagged (realHost g)) (fun o z => if z.2 = false ∧ ¬ z.1.1.Split ∧ ¬ z.1.1.Lied g ∧ z.1.1.fallen = C then realPay g o z.1.1 else 0) A ((.init, ()), false)

/-! ## The simulator that draws late -/
/-- The draws of a first commit. -/
def lateLaw (G : Setup) : PMF (Coins G) := (coinLaw G).map fun ω => { ω with T := 0, dith := 0, wide := 0, round := 0 }
section
variable [Bad]
def Sim.firstLate (w : World G) (a : PrepRun G) (κ : PrepResult G) : Sims G Unit := fun n => do
  let ω ← sample (lateLaw G); let y ← Sim.opening w a κ n.coins.length ω
  pure ((), { n with coins := n.coins ++ [ω], moved := n.moved ++ [y] })
def Sim.addLate (e : Entry G) : Sims G (Entry G) := fun n => do
  let t := e.transcript.task
  let v ← if t matches .keygen _ ∧ ¬ t.IsLeader e.party then viaIdeal drawWideMask else pure 0
  pure ({ e with out := e.out + Pi.single .wideMask v +
    (n.moved[e.runNo]?.bind fun y => n.coins[y.k]?.map fun ω => y.added ω t e.party).getD 0 }, n)
end
/-- A uniform message, and a uniform value for the mask of the transcript d. -/
def Sim.drawLate (d : Transcript G) : Sims G Vals := fun n => (fun u => (nth u.1, { n with masks := update n.masks d (nth u.2) })) <$>
  sample (unif ((Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)))
def Sim.lateRounds (F D : Finset (Party G)) : Rounds G (Sims G) where
  fresh _ n := (·, n) <$> sample (unif _)
  pad π a f x s := (if a.party ∈ D then pure 0 else Sim.drawLate a.transcript) >>= fun u => Sim.roundAt F D u π a f x s
def Sim.lateMode (F D : Finset (Party G)) : Mode G (StateT (State G) (Sims G)) := { Sim.modeAt F D with
  table := fun _ s n => (fun T => ((T, s), n)) <$> sample (unif _)
  dither := fun _ a s n => (fun v => ((nth v, s), n)) <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow)
  firstCommit := fun w a κ s => (fun _ => (0, s)) <$> @Sim.firstLate G (Bad.of D) (w.frozen F D) a κ
  enter := fun e s => do let e ← @Sim.addLate G (Bad.of D) e; letI := Bad.of F; State.enter (Sim.hooksAt D) e s }
/-- It is told the set C, and patches nothing. -/
def Sim.late (C : Finset (Party G)) : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)
  | .move x, z => let D := z.1.fallen ∪ C
    (fun r => (r.1.1, r.1.2, r.2)) <$> (z.1.move (Sim.hooksAt D) (Sim.lateMode z.1.fallen D) (Sim.lateRounds z.1.fallen D) x).run z.2
  | .fall j, z => pure (if z.1.May j then (some (z.1.history j), z.1.without j, z.2) else (none, z))

/-! ## The static game with a buffer and shadows -/
/-- The state after the commit point, the entries that World has passed, those that have been released, the shadows and a mark for a loss. -/
structure Held (G : Setup) where (s : State G) (buf : List (Entry G)) (used : List ℕ) (ghosts : List (OnlineRun G)) (lost : Bool)
def Held.init : Held G := ⟨GameState.init.2, [], [], [], false⟩
/-- The entry with r as the reply to the commit echo. -/
def Entry.rehead (e : Entry G) (r : Broadcast G) : Entry G := { e with transcript := ⟨e.transcript.task, r :: e.transcript.past.tail⟩ }
/-- The entry without the places that its party does not read. -/
def Entry.trim (e : Entry G) : Entry G := { e with out := match e.transcript.task with
  | .reshare S .. => fun
    | .pad => if e.party ∈ S then e.out .pad - e.out .part else e.out .pad | .keyMask => if e.party ∈ S then 0 else e.out .keyMask | _ => 0
  | _ => e.out }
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
def heldOn (wide : Bool → X Vals) (pad : Pad G) : Above G where
  σ := Held G
  takes t j h := (h.s.share t j).isSome
  enter e h := pure (.quiet, { h with buf := h.buf ++ [e.trim] })
  after x h := fixed g (Held.answer (plainHooks wide pad) pure x h)
  lose h := { h with lost := true }
  Lost h := h.lost
def heldPay {wide : Bool → X Vals} {pad : Pad G} : Pay (heldOn G g wide pad) Win :=
  fun o h => if h.s.Guessed then 0 else lined g o (h.s, h.lost)
/-- The same with no lie. -/
def truePay : Pay (heldOn G g (fun _ => drawWideMask) State.padded) Win := fun o h => if h.s.Lied g then 0 else heldPay g o h
def heldMode (k : ℕ) : Mode G (Laws (heldOn G g (fun _ => drawWideMask) State.padded)) := mode' Task.plan _ true World.ideal k
def heldBare : Mode G (Laws (heldOn G g (fun _ => drawWideMask) State.ideal)) := mode' Task.plan _ true (Aim.unguarded World.ideal) G.maxRuns
def heldMid (aim : Aim G) : Mode G (Laws (heldOn G g midWide State.ideal)) := let U := heldOn G g midWide State.ideal; let μ := mode' Task.plan U true aim G.maxRuns
  { μ with firstCommit := fun w a κ => do
      let v ← μ.firstCommit w a κ; let u ← U.pick (each 1301 fun _ => gauss sW)
      pure (v + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0)) }
def Sim.freeHooks : Hooks G (Sims G) := ⟨fun p n => (·, n) <$> viaIdeal p, fun _ => pure 0, Sim.ahead, fun a f x s =>
  if f.holds (s.last a) then do Sim.say (← Sim.drawLate a.transcript) a f x s else pure (0, s)⟩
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
def freeWorth (k : ℕ) (B : Prog (Move G) Move.Reply Win) : ℝ≥0∞ := worth Task.plan (freeMode g k) (freePay g) B (Held.init, { coins := [], moved := [] }, [])
end

/-! ## The steps -/
def EndsFalls : Prop := ∀ (G : Setup) g (A : Attacker G Win), (fixed g ((gameFalls (Stand.wins true)).play A) true =
    Hop.val (realHost g) (fun o z => realPay g o z.1) (A ()) (.init, ())) ∧
  Hop.val (simHost g ∅) (simWin g) (A ()) SimStand.init ≤ fixed g ((idealGame G.caps).play ((simulatorFalls G).run A)) true
/-- A first commit is not sound for the parties that have not fallen with this chance at most. -/
def Checks : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (realHost g)) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤ G.maxRuns * G.sets * .ofReal (2 ^ (-329.2 : ℝ))
/-- A false share passes the tag test, or the test meets the event Guessed, with this chance at most. -/
def Splits : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (realHost g)) (fun _ z => if z.2 = false ∧ z.1.1.Split ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤ G.maxRuns * G.sets / 2 ^ 335
/-- A MAC or a verdict of four rounds misses a false value with this chance at most. -/
def Lies : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (realHost g)) (fun _ z => if z.2 = false ∧ z.1.1.Lied g ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤ G.maxRuns / 2 ^ 168
def Wraps : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win), G.Fit → G.Bears C → letI := Bad.of C
  ∃ B : Prog (Move G) Move.Reply Win, realOn g C A ≤ worth Task.plan (heldMode g 0) (truePay g) B Held.init ∧
    freeWorth g G.maxRuns B ≤ simOn g (boxed g (Sim.late C)) (·.toFinset = C) A
section
variable [Bad]
def HeldOk : Prop := ∀ (G : Setup) g, (∀ wide pad, (heldOn G g wide pad).Ok (heldPay g)) ∧ (heldOn G g _ _).Ok (truePay g) ∧ (freeOn G g).Ok (freePay g)
def BriefsHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok →
  worth Task.plan (heldMode g G.maxRuns) (truePay g) B Held.init ≤ worth Task.plan (heldBare g) (heldPay g) B Held.init
def WidesHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worth Task.plan (heldBare g) (heldPay g) B Held.init ≤
  .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worth Task.plan (heldMid g (Aim.unguarded World.ideal)) (heldPay g) B Held.init
def SumsHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worth Task.plan (heldMid g (Aim.unguarded World.ideal)) (heldPay g) B Held.init ≤
  .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worth Task.plan (heldMid g (Aim.unguarded fun w => w.idealOn Task.blurred)) (heldPay g) B Held.init
def LinksHeld : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok →
  worth Task.plan (heldMid g (Aim.unguarded fun w => w.idealOn Task.blurred)) (heldPay g) B Held.init ≤ freeWorth g 0 B
/-- The draws at first commits may be taken back. -/
def Back : Prop := ∀ (G : Setup) (α : Type) (U : Above G) (pay : Pay U α) B s, G.Ok → U.Ok pay → (∀ a s, pay a s ≤ 1) →
  worth Task.plan (mode' Task.plan U true World.ideal G.maxRuns) pay B s ≤ worth Task.plan (mode' Task.plan U true World.ideal 0) pay B s
def HandsBack : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win) k, G.Ok → freeWorth g k B ≤ freeWorth g (k + 1) B
end
def Ahead : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win), G.Fit → G.Bears C →
  simOn g (boxed g (Sim.late C)) (·.toFinset = C) A ≤ simOn g (simHost g C) (·.toFinset = C) A
/-- The first falls are those of P, and j is next. -/
def Next (P : Finset (Party G)) (j : Party G) (l : List (Party G)) : Prop := (l.take #P).toFinset = P ∧ l[#P]? = some j
def OneMore : Prop := ∀ (G : Setup) g (P : Finset (Party G)) j (A : Prog (Act G) Act.Reply Win), G.Fit → j ∉ P → G.Bears (insert j P) →
  simOn g (simHost g (insert j P)) (Next P j) A ≤ simOn g (simHost g P) (Next P j) A
end MoulinHelped.Adaptive
