import MoulinHelped.Adaptive.Counted.Calls
import MoulinHelped.Adaptive.Further
/-! # The simulator with stored tables

The simulator for falls, behind the front, as two layers. The book keeps the draws of each session under its identifier and the
records of the sessions that have passed their commit point. The steps play the parties, name each session by its identifier, and at a fall
visit the committed sessions of one committee and the rounds of four in which the party signs. Beside the state of the game they keep
the tables that serve rounds of four. -/
open Common Moulin Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- The calls of the steps: a call of the ideal signer, the draws for a new session, a read and a change of them, and a new record,
a read of a record and a move added to it. -/
inductive Note (G : Setup)
  | box (x : IdealSigner.Call) | fresh (I : SessionId G) | coins (I : SessionId G)
  | recoin (I : SessionId G) (dith : Party G → Fin 64 → Pair) (wide : Party G → Fin 1301 → ℤ)
  | mark (no : ℕ) (y : Moved G) | marked (no : ℕ) | bump (no : ℕ) (v : OutputShares)
abbrev Note.Reply : Note G → Type
  | box x => x.Reply | fresh _ => Table G | coins _ => Option (Coins G) | marked _ => Option (Moved G) | _ => Unit
def Note.isOra : Note G → Bool | box x => x.isOra | _ => false
/-- The draws by session, without the streams, and the records by their number in the order of commits. -/
structure Book (G : Setup) where (coins : List (SessionId G × Coins G)) (marks : ℕ → Option (Moved G))
def Book.answer : (x : Note G) → Book G → OverIdeal (x.Reply × Book G)
  | .box x, b => (·, b) <$> call x
  | .fresh I, b => (fun ω => (ω.T, { b with coins := (I, { ω with T := 0 }) :: b.coins })) <$> sample (coinLaw G)
  | .coins I, b => pure (b.coins.lookup I, b)
  | .recoin I e v, b => pure ((), { b with coins := b.coins.map fun y => if y.1 = I then (I, { y.2 with dith := e, wide := v }) else y })
  | .mark no y, b => pure ((), { b with marks := update b.marks no (some y) })
  | .marked no, b => pure (b.marks no, b)
  | .bump no v, b => pure ((), { b with marks := update b.marks no ((b.marks no).map fun y => { y with total := y.total + v, secret := y.secret + v }) })
def book (G : Setup) : Layer Unit (Note.Reply (G := G)) Box.Output Unit IdealSigner.Call.Reply Box.Output :=
  ⟨Book G, Empty, Nothing, fun _ => pure (), fun _ => pure ((), ⟨[], fun _ => none⟩), fun x b => lowered (b.answer x), fun o _ => pure o⟩

/-- Programs that call the book. -/
abbrev Over (G : Setup) := Prog (Note G) Note.Reply
def up (p : OverIdeal α) : Over G α := p.via fun x => call (Note.box x)
section
variable [Bad]
def ahead (a : OnlineRun G) (x : Step) (s : State G) : Over G (State G) := do
  let .batch _ key _ := a.transcript.task | pure s
  let some y ← call (Note.marked a.own.1) | pure s
  let M ← if x matches .accept _ then up (viaIdeal (call (Ora.a key.rho))) else pure 0
  let v ← up (Sim.step key a (a.transcript.past.getD 1 {}).request y.secret x M)
  call (Note.bump a.own.1 v)
  pure { s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b }
def hooks : Hooks G (Over G) := ⟨fun p => up (viaIdeal p), fun _ => pure 0, ahead, fun _ _ _ s => pure (0, s)⟩
/-- The dithers of party j in the session I. -/
def dithers (I : SessionId G) (j : Party G) : Over G (ℕ → Pair) := (·.elim 0 fun ω => nth (ω.dith j)) <$> call (Note.coins I)
/-- The first commit in the session I. -/
def opening (I : SessionId G) (w : World G) (a : PrepRun G) (κ : PrepResult G) : Over G (Party G → OutputShares) := do
  let some ω ← call (Note.coins I) | pure 0
  call (Note.mark w.committed.length (← up (Sim.opening w a κ 0 ω)))
  pure 0
/-- The entry with what the party adds as it passes the commit point of the session I. -/
def adding (I : SessionId G) (e : Entry G) : Over G (Entry G) := do
  let some y ← call (Note.marked e.runNo) | pure e
  let some ω ← call (Note.coins I) | pure e
  pure { e with out := e.out + Moved.added { y with crew := I.1.holders } ω e.transcript.task e.party }
/-- The surroundings of a move in the session I. -/
def around (I : SessionId G) : Mode G (StateT (State G) (Over G)) where
  table _ s := (·, s) <$> call (Note.fresh I)
  dither _ a s := (·, s) <$> dithers I a.party
  takes t j s := pure ((s.share t j).isSome, s)
  firstCommit w a κ s := (·, s) <$> opening I w a κ
  enter e s := do State.enter hooks (← adding I e) s
  online := State.answer hooks
end
/-- The tables for rounds of four: the value for the mask and the true sum of each transcript, each message less its pads with fallen
parties, what the calls have added to each batch, which draws are spent, and the run and the step behind each message. -/
structure Side (G : Setup) where
  (masks sums : Transcript G → Vals) (sent : Transcript G → Party G → Vals) (extra : ℕ → OutputShares)
  (used : ℕ × Party G × Fin 32 × Fin 4 → Bool × Bool) (spoke : Transcript G → Party G → Option (ℕ × Outgoing G OutputShares))
def Side.init : Side G := ⟨0, 0, 0, 0, fun _ => (false, false), fun _ _ => none⟩
def Side.notes (y : Side G) : Notes G := ⟨[], [], y.masks, y.sent, y.sums, y.extra⟩
abbrev Links (G : Setup) := List (Transcript G × Table G)
abbrev Spare (G : Setup) := Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)
/-- The draws for the next round of run a, as they were made. -/
def spare (w : World G) (a : OnlineRun G) : Over G (Spare G) := w.committed[a.own.1]?.elim (pure 0) fun I =>
  (·.elim 0 fun ω => if I.1.1.attempts ≠ 0 ∧ a.transcript.task = I.1.1.afterCommit ∧ a.party ∈ I.1.1.signers then
    ω.round a.party a.place.1 a.place.2 else 0) <$> call (Note.coins I.1)
section
variable [Bad]
/-- The round on the transcript of run a closes with the step f. -/
def close (a : OnlineRun G) (f : Outgoing G OutputShares) (s : State G) (n : Side G) : Over G (Vals × Side G) := do
  let d := a.transcript; let no := a.own.1
  let .batch _ key _ := d.task | pure (0, n)
  let some y ← call (Note.marked no) | pure (0, n)
  let M ← if f.step matches .accept _ then up (viaIdeal (call (Ora.a key.rho))) else pure 0
  let v ← up (Sim.step key a (d.past.headD {}).request (y.secret + n.extra no) f.step M)
  let extra := n.extra no + v; let mask := n.notes.mask d (y.secret + extra) f.step
  pure (∑ i ∈ d.task.signers \ G.corrupt, (f.body (additiveShares d.task i (s.sharesOf no i + vanishing d.task.committee i • extra))).sum + mask,
    { n with extra := update n.extra no extra, sums := update n.sums d ((f.body (update (y.secret + extra) .part 0)).sum + mask) })
/-- The message of run number c, where u is uniform and x is the pad that the adversary names. -/
def say (c : ℕ) (u : Vals) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (n : Side G) : Over G ((Vals × State G) × Side G) := do
  let d := a.transcript
  let (y, n) ← if s.Last a then (fun r => (r.1 - ∑ i ∈ (d.task.signers \ G.corrupt).erase a.party, r.2.sent d i, r.2)) <$> close a f s n else pure (u, n)
  pure (s.formed a f (y + x), { n with
    sent := update n.sent d (update (n.sent d) a.party y), spoke := update n.spoke d (update (n.spoke d) a.party (some (c, f))) })
/-- A round of run number c. The first step on a transcript takes its streams and its mask from the draws of the run. -/
def round (w : World G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (l : Links G × Side G) :
    Over G ((Vals × State G) × Links G × Side G) := do
  let d := a.transcript; let p := (a.own.1, a.party, a.place); let u := l.2.used p
  let v ← spare w a
  let l : Links G × Side G := if (l.1.lookup d).isSome then l else (l.1 ++ [(d, if u.1 then 0 else v.1)],
    { l.2 with masks := update l.2.masks d (if u.1 then 0 else nth v.2.2), used := update l.2.used p (true, u.2) })
  if f.holds (s.last a) then
    (fun r => (r.1, l.1, r.2)) <$> say c (if u.2 then 0 else nth v.2.1) a f x s { l.2 with used := update l.2.used p ((l.2.used p).1, true) }
  else pure ((0, s), l)
/-- The hooks of a move of run number c in a phase of four rounds. -/
def shortHooks (w : World G) (c : ℕ) : Hooks G (StateT (Links G × Side G) (Over G)) :=
  ⟨fun p l => (·, l) <$> up (viaIdeal p), fun _ l => pure (0, l), fun _ _ s l => pure (s, l), round w c⟩
end
/-- The session in which a move takes place. Only a reply reads it. -/
def session (w : World G) : Move G → SessionId G := fun x => (match x with
  | .reply c r _ => w.runs[c]?.bind fun a => Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩
  | _ => none).getD (.keygen 0, fun _ => none, 0)

section
variable (D : Finset (Party G)) (j : Party G) (S : SessionView G) (d : Transcript G)
open Patch
/-- The streams after the move of the deals. -/
def shifted (total : OutputShares) (T : Table G) : Table G := T + shift D j d (delta d total)
/-- The pads of the openings move so that each padded sum stays, where h is the least holder outside D and j. -/
def repadded (h : Party G) (e : Party G → Fin 64 → Pair) (T T' : Table G) : Table G := letI := Bad.of D; let t := d.task
  T' + ∑ n : Fin 32, movePads (if t.slots = 0 ∨ n.val = 7 then t.dealers.toFinset else t.parties) (.opening n) h
    fun i => (speech D S d T e i n).sum - (speech D S d T' e i n).sum
/-- The dithers after the roles have passed. -/
def passed (e : Party G → Fin 64 → Pair) (i : Party G) (c : Fin 64) : Pair := if Live d c then e (source D j d i) c else e i c
/-- The pads of the rounding move so that each rounded pair goes with its role and each rounding message stays. -/
def rerounded (h : Party G) (e : Party G → Fin 64 → Pair) (T T₃ : Table G) : Table G := letI := Bad.of D; let t := d.task
  let X (T : Table G) (i : Party G) := t.plan.additiveShare t i (holds D S d T e i)
  let T₄ := T₃ + movePads t.rounders .rounding h fun i => cut (2816 * t.candidates, 0)
    (ofP fun n => X T (if Live d (n / 2816) then source D j d i else i) n - X T₃ i n)
  T₄ + movePads t.rounders .rounding h fun i =>
    t.plan.roundingMessage t i (holds D S d T e i) - t.plan.roundingMessage t i (holds D S d T₄ (passed D j d e) i)
/-- The role of the wide masks passes from j. -/
def Role (t : Task G) : Prop := letI := Bad.of D; t.attempts = 0 ∧ t.IsLeader j
/-- The streams with j take up the further pads and the move of the wide masks. -/
def relate (h : Party G) (y : Moved G) (ω : Coins G) (T₅ : Table G) : Table G := letI := Bad.of D; let t := d.task
  T₅ + (fun a b => if a ∈ t.holders \ D ∧ b ∈ t.holders \ D ∧ (a = j ∨ b = j) then lateOf ω.π a b else 0) +
    if Role D j t then movePads t.holders .online h (Pi.single j (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))) else 0
/-- The draws of the session after the fall of j, from its streams T. No cover moves. -/
def mended (y : Moved G) (ω : Coins G) (T : Table G) : Coins G := (d.task.holders \ insert j D).min.elim { ω with T := T } fun h =>
  { ω with T := relate D j d h y ω (rerounded D j S d h ω.dith T (repadded D S d h ω.dith T (shifted D j d y.total T)))
           dith := passed D j d ω.dith, wide := if Role D j d.task then ω.wide ∘ Equiv.swap j h else ω.wide }
/-- The move of the pads that keeps each share of the deposit of the ready batch p. κ is the result of the steps, share gives the stored
shares, y is the record, and x is what rounds of four have added. -/
def redeposit (h : Party G) (κ : PrepResult G) (share : Party G → Vals) (y : Moved G) (x : OutputShares) (p : ReadyBatch)
    (e : Party G → Fin 64 → Pair) (T : Table G) : Table G := letI := Bad.of D; let t := d.task
  movePads t.holders .online h (deposit D j t.afterCommit p
    (fun i => update (κ.out i (holds D S d T e i) + zeroOn D t.committee i • y.first) .key (cut (2944, 1280) (share i))) (y.total - y.first + x))
end
/-- The state in which the session I has the streams T and the dithers e. -/
def replace (w : World G) (I : SessionId G) (T : Table G) (e : Party G → Fin 64 → Pair) : World G := { w with
  tables := w.tables.map fun y => if y.1 = I then (I, T) else y
  runs := w.runs.map fun a => if a.party ∈ a.transcript.task.rounders ∧ a.transcript.sid = some I ∧ 2 ≤ a.transcript.past.length ∧
    a.transcript.task.attempts ≠ 0 then { a with own := (a.own.1, nth (e a.party)) } else a }
/-- The patch of the session I, which is number no in the order of commits. -/
def patch (j : Party G) (extra : ℕ → OutputShares) (z : Stand G) (x : ℕ × SessionId G) : Over G (Stand G) := do
  let D := z.fallen; let no := x.1; let I := x.2
  let some a := z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome | pure z
  let some κ := a.result | pure z
  let some y ← call (Note.marked no) | pure z
  let some ω ← call (Note.coins I) | pure z
  let S := z.w.sessionView Task.plan a.transcript; let T := (z.w.tables.lookup I).getD 0; let t := I.1
  let ω' := mended D j S a.transcript { y with total := y.total + extra no } ω T
  let Inside (b : OnlineRun G) := b.own.1 = no ∧ G.committee b.party = G.committee j
  let move := (z.s.runs.findSome? fun b : OnlineRun G => if Inside b then b.result.join else none).elim 0 fun p =>
    (t.holders \ insert j D).min.elim 0 fun h =>
      redeposit D j S a.transcript h κ (fun i => (z.s.share t.afterCommit i).getD 0) y (extra no) p ω.dith T
  call (Note.recoin I ω'.dith ω'.wide)
  pure { z with
    w := replace z.w I (ω'.T + move) fun i => if i ∈ D then ω.dith i else ω'.dith i
    s := { z.s with runs := z.s.runs.map fun b : OnlineRun G =>
      if (Inside b) then { b with own := (no, Patch.handOver D j t y ω b.party b.own.2 +
        (zeroOn D t.committee b.party - zeroOn (insert j D) t.committee b.party) • extra no +
        (Pi.single .pad (padAmong move t.holders b.party) : OutputShares)) } else b } }
/-- The key generations and batches of committee ρ that have passed their commit point, with their numbers, oldest first. -/
def due (l : List (SessionId G × (Party G → OutputShares))) (ρ : ℕ) : List (ℕ × SessionId G) :=
  (l.zipIdx.filter fun y => y.1.1.1.committee = ρ ∧ y.1.1.1.receivers = ∅).map fun y => (y.2, y.1.1)
/-- The run of party i that formed a message on d, with the step that it sent. -/
def sender (z : Stand G × Side G) (d : Transcript G) (i : Party G) : Option (OnlineRun G × Outgoing G OutputShares) :=
  (z.2.spoke d i).bind fun y => z.1.s.runs[y.1]?.map fun a => ({ a with transcript := d }, y.2)
/-- The patch of the round on the transcript d at the fall of j. -/
def patchRound (j : Party G) (z : Stand G × Side G) (d : Transcript G) : Over G (Stand G × Side G) := letI := Bad.of (insert j z.1.fallen)
  let H := d.task.signers \ insert j z.1.fallen; let π := (z.1.links.lookup d).getD 0
  H.min.elim (pure z) fun h => do
    let pads := padAmong π (insert j H) j
    let (want, n) ← match sender z d j, sender z d h with
      | some (a, f), _ => pure (z.2.sent d j - (f.body (additiveShares d.task j a.own.2)).sum, z.2)
      | none, some (a, f) =>
        if ∀ i ∈ H, (z.2.spoke d i).isSome then (fun r => (r.1 - ∑ i ∈ H, r.2.sent d i, r.2)) <$> close a f z.1.s z.2 else pure (pads, z.2)
      | none, none => pure (pads, z.2)
    let π' := π + (letI := Bad.of z.1.fallen; movePads {j, h} .online h (Pi.single j (want - pads)))
    let left (i : Party G) := if i ∈ H ∧ (n.spoke d i).isSome then n.sent d i - padAmong π' {i, j} i else 0
    pure ({ z.1 with links := z.1.links.map fun y => if y.1 = d then (d, π') else y }, { n with sent := update n.sent d left })
/-- The transcripts of the rounds of four in which j signs, oldest first. -/
def linked (l : Links G) (j : Party G) : List (Transcript G) := (l.filter fun y => j ∈ y.1.task.signers).map (·.1)
/-- No round of four is played in the other moves. -/
def noRounds {m : Type → Type 1} [Monad m] : Rounds G m := ⟨fun _ => pure 0, fun _ _ _ _ s => pure (0, s)⟩
def answer : (x : Act G) → Stand G × Side G → Over G (x.Reply × Stand G × Side G)
  | .move (.online (.fastSign c ts msg x)), (z, n) => letI := Bad.of z.fallen
      (fun r => (r.1.1.1, { z with s := r.1.2, opened := z.opened ++ r.1.1.2, links := r.2.1 }, r.2.2)) <$>
        State.openFour (shortHooks z.w z.s.runs.length) c ts msg x z.s (z.links, n)
  | .move (.online (.fastNext c r x)), (z, n) => letI := Bad.of z.fallen
      (fun r => (r.1.1, { z with s := r.1.2, links := r.2.1 }, r.2.2)) <$> State.answer (shortHooks z.w c) (.fastNext c r x) z.s (z.links, n)
  | .move x, (z, n) => letI := Bad.of z.fallen; (fun r => (r.1, r.2, n)) <$> z.move hooks (around (session z.w x)) noRounds x
  | .fall j, (z, n) => if z.May j then do
        let z ← (due z.w.committed (G.committee j)).foldlM (patch j n.extra) z
        let y ← (linked z.links j).foldlM (patchRound j) (z, n)
        pure (some (y.1.history j), y.1.without j, y.2)
      else pure (none, z, n)
/-- The runs that have begun, each with its party and task. -/
def begun (z : Stand G) : List (Party G × Task G) := z.w.runs.map fun a => (a.party, a.transcript.task)
def ending (o : Win) (z : Stand G) : Over G Box.Output :=
  up (letI := Bad.of z.fallen; Sim.last o z.s)
def low (p : Over G α) : Prog (Note G ⊕ Empty) (Two Note.Reply Nothing) α := p.via fun y => call (Sum.inl y)
/-- The steps, with the front and the trimming of the output. -/
def steps (G : Setup) (all : Bool) : Layer Unit (Counted.Call.Reply (G := G)) Win Unit (Note.Reply (G := G)) Box.Output :=
  ⟨Stand G × Side G, Empty, Nothing, fun _ => pure (), fun _ => pure ((), .init, .init),
    fun x z => low ((fun r => (x.shown (begun z.1) r.1, r.2)) <$> answer x.act z), fun o z => low (ending (trim all o) z.1)⟩
/-- The two layers have the distribution of the simulator behind the front. -/
def SameLaw : Prop := ∀ (G : Setup) all (A : Counted.Adversary G Win), G.Fit →
  Quantum.Same ((trimmedFalls G all).run ((Counted.front G Win).run A) ()) (((steps G all).comp (book G)).run A ())
end MoulinHelped.Adaptive.Stored
