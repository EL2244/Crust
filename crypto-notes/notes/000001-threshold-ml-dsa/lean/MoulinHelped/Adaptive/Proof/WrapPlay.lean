import MoulinHelped.Adaptive.Proof.WrapDefs
/-! # The static adversary for a final set C of fallen parties: its moves, and the relation between the two games -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β τ : Type} (K : Kit G τ) (g : Oracles) (C : Finset (Party G))

/-! ## What the adversary knows -/
def veilT (T : Table G) : Table G := merge C T 0
def veilP (a : PrepRun G) : PrepRun G := if a.party ∈ C then a else { a with own := (a.own.1, 0) }
def veilO (a : OnlineRun G) : OnlineRun G := if a.party ∈ C then a else { a with own := (a.own.1, 0) }
def veilW (w : World G) : World G := { w with runs := w.runs.map (veilP C), tables := w.tables.map fun y => (y.1, veilT C y.2) }
def veilS (s : State G) : State G :=
  { s with
    runs := s.runs.map (veilO C), stored := s.stored.map fun y => (y.1, y.2.1, if y.1 ∈ C then y.2.2 else 0)
    fast.marks := s.fast.marks.filter (·.1.1 ∈ C) }
def veilL (l : Pads G) : Pads G := l.map fun y => (y.1, veilT C y.2)
/-- The state with all hidden parts blank. -/
def veil (z : Stand G) : Stand G := { z with w := veilW C z.w, s := veilS C z.s, links := veilL C z.links }
/-- The blank state, and for each entry of the buffer the number of the run that it comes from. -/
structure Mind (G : Setup) where (z : Stand G) (slots : List ℕ)
abbrev Calls (G : Setup) := Prog (Move G) Move.Reply
def body : Response G → Message G | .sent b => b | _ => {}
def blank : Private G := ⟨fun _ => none, 0, ∅⟩

/-! ## After the commit point -/
/-- The number of run c among the runs of parties outside C, and among those of C. -/
def num (s : State G) (c : ℕ) : ℕ := (s.runs.take c).countP (·.party ∉ C)
def gnum (s : State G) (c : ℕ) : ℕ := (s.runs.take c).countP (·.party ∈ C)
/-- The state after run c, which is a, has gone on with p and has said ρ. -/
def given (s : State G) (c : ℕ) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) (ρ : Response G) : State G :=
  let s' := s.called g a p
  match p.head g with
  | .send f k => let y := a.send f (body ρ) k s'.tags; { s' with runs := s'.runs.set c y.1, tags := y.2 }
  | .done b => { s' with runs := s'.runs.modify c (·.ready b) }
  | _ => s'
/-- Run c goes on with p, while x moves it or its shadow in the static game. -/
def drive (s : State G) (c : ℕ) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) (x : Calls G (Response G)) :
    Calls G (Response G × State G) := do
  let ρ' ← x; let ρ := if a.party ∈ C then (s.ends g c a p).1 else ρ'
  pure (ρ, veilS C (given g s c a p ρ))
/-- The tags of parties of C outside F that fail are spoiled. -/
def spoil (F : Finset (Party G)) (a : OnlineRun G) (tags : List (Tag G)) (r : Broadcast G) (p : Private G) : Private G :=
  let l := a.log.head?.elim r.list fun y => if y.1.spread then p.received false else r.list
  { p with spoiled := p.spoiled ∪ (C \ F).filter fun j => ∀ y ∈ tags, ¬ (y.1 = j ∧ y.2.1 = a.transcript ∧ y.2.2 a.party = l j) }
def heardO (a : OnlineRun G) (r : Broadcast G) : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
def nextB (F : Finset (Party G)) (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G) : Calls G (Response G × State G) :=
  s.runs[c]?.elim (pure (.quiet, s)) fun a => (@Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r p).elim (pure (.quiet, s)) fun y =>
    let s' := { s with runs := s.runs.set c (heardO a r) }
    let x : Calls G (Response G) :=
      call (Move.online (.next (if a.party ∈ C then 4 * gnum C s c + 3 else 4 * num C s c) r (spoil C F a s.tags r p)))
    y.elim (fun v => if a.party ∈ C then pure (v, s') else (fun _ => (v, s')) <$> x) fun q => drive g C s' c (heardO a r) q x
/-- The attempts that the least signers outside C have opened. -/
def spent (l : List (Party G × Task G × ℕ)) : ℕ := ((l.filter fun y => spends C y.2.1 y.1).map (·.2.2)).sum
def signB (z : Stand G) (c : ℕ) (ts : List ℕ) (msg : Bytes) : Calls G (Option (Response G × Stand G)) :=
  z.s.runs[c]?.elim (pure (some (.quiet, z))) fun a => a.result.join.elim (pure (some (.quiet, z))) fun pool =>
    if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, pool.image n ≠ none then
      let o := z.opened ++ [(a.party, a.transcript.task, ts.length)]
      if G.maxAttempts < spent C o then pure none else
      let left : ReadyBatch := { pool with image := fun n => if n ∈ ts then none else pool.image n }
      let b : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
      (fun y => some (y.1, { z with s := y.2, opened := o })) <$>
        drive g C { z.s with runs := z.s.runs.set c { a with result := some (some left) } ++ [b] } z.s.runs.length b
          ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
          (call (Move.online (.sign (if a.party ∈ C then 2 * gnum C z.s c + 1 else 2 * num C z.s c) ts msg)))
    else pure (some (.quiet, z))
/-- Run c, which is a, goes on with the steps p of four rounds, while ask moves it in the static game with a named pad. -/
def turnB (F : Finset (Party G)) (s : State G) (l : Pads G) (c : ℕ) (a : OnlineRun G) (x : Vals) (p : PostCommit G Unit)
    (ask : Vals → Calls G (Response G)) : Calls G (Response G × State G × Pads G) := let s' := s.called g a p; let d := a.transcript
  match p.head g with
  | .send f k => do
    let y ← (l.lookup d).elim ((fun π => (veilT C π, l ++ [(d, veilT C π)])) <$> sample (unif (Table G))) fun π => pure (π, l)
    let ρ ← ask (x + outer C F d y.1 a.party)
    let r := if a.party ∈ C then (if f.holds (s'.last a) then @State.roundOn G (Bad.of F) y.1 a f x s' else (0, s')) else ((body ρ).sum, s')
    pure ((r.2.flew c a f k r.1).1, veilS C (r.2.flew c a f k r.1).2, y.2)
  | _ => (fun _ => (.quiet, veilS C s', l)) <$> ask x
/-- A session of four rounds opens. The shadow of a party of C opens one of six rounds, which spends the same attempts. -/
def briefB (z : Stand G) (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) : Calls G (Option (Response G × Stand G)) :=
  z.s.runs[c]?.elim (pure (some (.quiet, z))) fun a => a.result.join.elim (pure (some (.quiet, z))) fun pool =>
    if Briefs a pool ts then
      let o := z.opened ++ [(a.party, a.transcript.task, ts.length)]
      if G.maxAttempts < spent C o then pure none else
      (fun y => some (y.1, { z with s := y.2.1, opened := o, links := y.2.2 })) <$>
        turnB g C z.fallen (briefed z.s c a pool ts msg) z.links z.s.runs.length (a.short ts msg) x
          (fastSigning a.transcript.task a.party pool ts msg) fun v =>
            if a.party ∈ C then call (Move.online (.sign (2 * gnum C z.s c + 1) ts msg)) else call (Move.online (.fastSign (num C z.s c) ts msg v))
    else pure (some (.quiet, z))
def onwardB (z : Stand G) (c : ℕ) (r : Broadcast G) (x : Vals) : Calls G (Response G × Stand G) :=
  z.s.runs[c]?.elim (pure (.quiet, z)) fun a => (z.s.fast.waits.lookup c).elim (pure (.quiet, z)) fun k =>
    (fun y => (y.1, { z with s := y.2.1, links := y.2.2 })) <$> turnB g C z.fallen (z.s.onward c a r) z.links c (a.on r) x (k r 0) fun v =>
      if a.party ∈ C then pure .quiet else call (Move.online (.fastNext (num C z.s c) r v))
/-- The entry e, on the reply r. Entry number i of the buffer is released, or it gives a shadow. -/
def enterB (s : State G) (e : Entry G) (i : ℕ) (r : Broadcast G) : Calls G (Response G × State G) := do
  let v ← if e.party ∈ C then sample (wideLaw g e.transcript.task) else pure 0
  let a := Entry.run { e with out := e.out + v } s 0
  drive g C (s.add a) s.runs.length a e.flow
    (call (Move.online (.next (if e.party ∈ C then 4 * Nat.pair i e.party + 2 else 4 * i + 1) r blank)))

/-! ## Before the commit point -/
/-- A member of j's committee outside C that does not lead its key generations. -/
def spare (j : Party G) : Party G :=
  if h : ∃ i ∈ G.members (G.committee j) \ C, ¬ leads C (.keygen (G.committee j)) i then h.choose else j
/-- The runs of the kind of t at leaders. -/
def led (w : World G) (t : Task G) : ℕ := w.runs.countP fun a => leads C a.transcript.task a.party ∧ a.transcript.task.cap.1 = t.cap.1
def startB (z : Stand G) (j : Party G) (t : Task G) : Calls G (Option (Response G × Stand G)) :=
  if Begins z j t then
    if leads C t j ∧ t.cap.2 ≤ led C z.w t then pure none else
    (fun _ => some (.sent {}, { z with w := z.w.begun Task.plan j t })) <$>
      (call (if j ∈ C then Move.start (spare C j) (.keygen (G.committee j)) else .start j t) : Calls G _)
  else pure (some (.quiet, z))
def abortB (z : Stand G) (c : ℕ) : Calls G (Response G × Stand G) := z.w.runs[c]?.elim (pure (.quiet, z)) fun a =>
  let z' := { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }
  if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
    (if a.party ∈ C then pure (.disclosed (ownAt z.fallen z.w a).streams a.own.2, z') else (·, z') <$> call (Move.abort c))
  else pure (.quiet, z')
/-- Some state behind the blank state w is sound for the parties outside F. -/
def Extra (F : Finset (Party G)) (w : World G) (d : Transcript G) : Prop :=
  ∃ w', @World.TidyF G (Bad.of F) Task.plan w' ∧ @World.Seen (Bad.of F) G w' ∧ veilW C w' = w ∧ soundAt F w' d
/-- The streams of a new session. -/
def draws (w : World G) (d : Transcript G) : Calls G (World G) := d.sid.elim (pure w) fun I =>
  if (w.tables.lookup I).isSome then pure w else (fun T => { w with tables := (I, veilT C T) :: w.tables }) <$> sample (unif (Table G))
/-- The private part for the static game, which names all streams with C. -/
def told (o : PartyState G) (p : Private G) : Private G :=
  { p with named := fun i => if i ∈ C then some (o.streams i) else p.named i, spoiled := ∅ }
/-- The number of a run in session I at a party outside C that enters. -/
def helper (w : World G) (I : SessionId G) : ℕ :=
  w.runs.findIdx fun b => b.party ∉ C ∧ b.party ∈ I.1.holders ∪ I.1.receivers ∧ b.transcript.sid = some I
/-- Run c, which is a, passes the commit point on the reply r. If its party lies outside C, the static game has had the reply. -/
def passB (b : Mind G) (w : World G) (c : ℕ) (a : PrepRun G) (κ : PrepResult G) (r : Broadcast G) : Calls G (Option (Response G × Mind G)) :=
  let a := { a with result := some κ }; let w := { w with runs := w.runs.set c a }
  a.transcript.sid.elim (pure (some (.quiet, { b with z := { b.z with w := w } }))) fun I => do
    let new := ¬ (w.committed.lookup I).isSome
    let w' := if new then { w with committed := w.committed ++ [(I, 0)] } else w
    let slots ← if a.party ∉ C then pure (if c ∈ b.slots then b.slots else b.slots ++ [c]) else
      if new then (fun _ => b.slots ++ [helper C w I]) <$> (call (Move.reply (helper C w I) r blank) : Calls G _) else pure b.slots
    if new ∧ ¬ Extra C b.z.fallen w' a.transcript then pure none else
    let i := if a.party ∉ C then slots.idxOf c else slots.findIdx fun n => w.runs[n]?.bind (·.transcript.sid) = some I
    (fun y => some (y.1, ⟨{ b.z with w := w', s := y.2 }, slots⟩)) <$> enterB g C b.z.s (@World.entryAt (Bad.of b.z.fallen) G w' I a κ) i r
def replyB (b : Mind G) (c : ℕ) (r : Broadcast G) (p : Private G) : Calls G (Option (Response G × Mind G)) :=
  let z := b.z; let p := z.names c p
  z.w.runs[c]?.elim (pure (some (.quiet, b))) fun a => (hearsAt z c r p).elim (pure (some (.quiet, b))) fun y => y.elim
    (fun v => pure (some (v, { b with z := { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } } }))) fun q => do
    let w ← draws C z.w (took a r).transcript
    let v ← if a.party ∈ C ∧ Draws a then nth <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow) else pure a.own.2
    let a' := @heard (Bad.of z.fallen) G a r p v
    let ρ ← if a.party ∉ C ∧ c ∉ b.slots then call (Move.reply c r (told C (ownAt z.fallen w a') p)) else pure Response.quiet
    match q with
    | .send s k =>
      let m := if a.party ∈ C then s.body (ownAt z.fallen w a') else body ρ
      let y := a'.send s m k w.tags
      pure (some (.sent m, { b with z := { z with w := { w with runs := w.runs.set c y.1, tags := y.2 } } }))
    | .done κ => passB g C b w c a' κ r
    | _ => pure (some (.quiet, { b with z := { z with w := { w with runs := w.runs.set c a' } } }))
/-- The answer to one act. With none the static adversary gives up. -/
def play : (x : Act G) → Mind G → Calls G (Option (x.Reply × Mind G))
  | .move (.start j t), b => (·.map fun y => (y.1, { b with z := y.2 })) <$> startB C b.z j t
  | .move (.reply c r p), b => replyB g C b c r p
  | .move (.abort c), b => (fun y => some (y.1, { b with z := y.2 })) <$> abortB C b.z c
  | .move .look, b => pure (some ((b.z.w.tags, b.z.w.runs.length), b))
  | .move (.online (.ora x)), b => pure (some (g x, b))
  | .move (.online .look), b => let s := b.z.s
    pure (some ((s.tags, s.runs.map (·.log.head?.elim .other (·.1.step)), s.stored.map fun y => (y.1, y.2.1)), b))
  | .move (.online (.next c r p)), b => (fun y => some (y.1, { b with z := { b.z with s := y.2 } })) <$> nextB g C b.z.fallen b.z.s c r p
  | .move (.online (.sign c ts msg)), b => (·.map fun y => (y.1, { b with z := y.2 })) <$> signB g C b.z c ts msg
  | .move (.online (.fastSign c ts msg x)), b => (·.map fun y => (y.1, { b with z := y.2 })) <$> briefB g C b.z c ts msg x
  | .move (.online (.fastNext c r x)), b => (fun y => some (y.1, { b with z := y.2 })) <$> onwardB g C b.z c r x
  | .move (.online (.peek c r)), b => pure (some (b.z.s.peeked g c r, b))
  | .fall j, b => pure (if b.z.May j then (if j ∈ C then some (some (b.z.history j), { b with z := b.z.without j }) else none) else some (none, b))
/-- An output of value 0. -/
def junk : Win := .key 0 (fun _ => 16, 0)
/-- The output with the place of its share among those of parties outside C. -/
def moved (s : State G) (o : Win) : Win := let n := (s.stored.take o.place).countP (·.1 ∉ C)
  match o with | .forged _ m σ => .forged n m σ | .key _ k => .key n k | .shareModP _ x => .shareModP n x | .shareModQ _ x => .shareModQ n x
def final (z : Stand G) (o : Win) : Win := if z.fallen = C ∧ z.Counts o then moved C z.s o else junk
/-- The static adversary, where fin gives its output from the blank state, and stop is its output if it gives up. -/
def wrapWith (fin : Stand G → α → β) (stop : β) : Prog (Act G) Act.Reply α → Mind G → Calls G β
  | .ret o, b => .ret (fin b.z o)
  | .draw p k, b => .draw p fun y => wrapWith fin stop (k y) b
  | .ask x k, b => play g C x b >>= fun y => match y with | none => .ret stop | some y => wrapWith fin stop (k y.1) y.2
def wrap : Prog (Act G) Act.Reply Win → Mind G → Calls G Win := wrapWith g C (final C) junk

/-! ## The relation -/
/-- The static run a' follows b. It is never ended at the commit point. -/
structure Twin (b a' : PrepRun G) : Prop where
  same : a' = { b with wait := a'.wait }
  waits : b.wait.isSome → a'.wait = b.wait
  stays : ∀ s k, (steps Task.plan b).after b.transcript.gots = .send s k → s.step matches .commit → a'.wait = some k
/-- The static run a' has passed, and b has passed or may still pass. -/
structure Early (b a' : PrepRun G) : Prop where
  party : a'.party = b.party ∧ a'.transcript.task = b.transcript.task ∧ a'.transcript.sid = b.transcript.sid
  named : a'.own.1.named = b.own.1.named
  own : b.wait.isSome → a'.own.1.received = b.own.1.received ∧ a'.own.2 = b.own.2
/-- Before the commit point. -/
structure Near (F : Finset (Party G)) (w w' : World G) (slots : List ℕ) : Prop where
  len : w'.runs.length = w.runs.length
  tags : w'.tags = w.tags.filter (·.1 ∉ C)
  committed : w'.committed = w.committed
  read : ∀ I, Read C w I → ∃ T ∈ w.tables.lookup I, ∃ T' ∈ w'.tables.lookup I, T = merge C T T'
  unread : ∀ I, ¬ Read C w I → w'.tables.lookup I = none
  runs : ∀ c, ∀ a ∈ w.runs[c]?, ∀ a' ∈ w'.runs[c]?,
    if a.party ∈ C then a'.transcript.past = [] ∧ ¬ leads C a'.transcript.task a'.party
    else if c ∈ slots then Early (w.freeze F C a) a' else Twin (w.freeze F C a) a'
/-- Entry number i of the buffer comes from run c. -/
structure Slot (w w' : World G) (h : Held G) (i c : ℕ) (a a' : PrepRun G) (κ : PrepResult G) (I : SessionId G) : Prop where
  run : w.runs[c]? = some a ∧ w'.runs[c]? = some a' ∧ a.party ∉ C
  kept : a'.result = some κ ∧ a'.transcript.sid = some I
  entry : h.buf[i]? = some (@World.entryAt (Bad.of C) G w' I a' κ).trim
  used : i ∈ h.used → a.wait = none
  mate : ∃ b ∈ w.runs, b.result = some κ ∧ b.transcript.sid = some I ∧ b.transcript.past.tail = a'.transcript.past.tail
/-- The buffer. -/
structure Buffer (w w' : World G) (slots : List ℕ) (h : Held G) : Prop where
  len : h.buf.length = slots.length ∧ slots.Nodup ∧ ∀ i ∈ h.used, i < slots.length
  slot : ∀ i c, slots[i]? = some c → ∃ a a' κ I, Slot C w w' h i c a a' κ I
  cover : ∀ I ∈ w.committed.map (·.1), ∃ c ∈ slots, w.runs[c]?.bind (·.transcript.sid) = some I
/-- The shadow γ follows the run a for as long as a can move. -/
structure Ghost (a γ : OnlineRun G) : Prop where
  once : a.wait.isSome → a.result = none
  same : a.wait.isSome ∨ a.result.join.isSome → γ.party = a.party ∧ γ.transcript = a.transcript ∧ γ.own.1 = a.own.1 ∧ γ.wait = a.wait ∧
    γ.result = a.result ∧ γ.log.head?.map (·.1) = a.log.head?.map (·.1)
/-- The sessions of four rounds, where u is their state in the static game. -/
structure Sides (s : State G) (l : Pads G) (u : FastState G) : Prop where
  marks : u.marks = s.fast.marks.filter (·.1.1 ∉ C)
  waits : ∀ c a, s.runs[c]? = some a → a.party ∉ C → u.waits.lookup (num C s c) = s.fast.waits.lookup c
  bound : ∀ y ∈ u.waits, y.1 < s.runs.countP (·.party ∉ C)
  idle : ∀ y ∈ s.fast.waits, ∃ a, s.runs[y.1]? = some a ∧ a.wait = none ∧ a.result = none ∧ a.party ∈ a.transcript.task.signers
  linked : ∀ d, Used C s d → (l.lookup d).isSome
  pads : K.keeps → ∀ d, u.pads.lookup d = if Used C s d then (l.lookup d).map (inner C d) else none
/-- After the commit point. -/
structure Far (s : State G) (links : Pads G) (opened : List (Party G × Task G × ℕ)) (h : Held G) : Prop where
  runs : h.s.runs = s.runs.filter (·.party ∉ C)
  tags : h.s.tags = s.tags.filter (·.1 ∉ C)
  stored : h.s.stored = s.stored.filter (·.1 ∉ C)
  sessions : h.s.sessions ⊆ s.sessions
  spent : h.s.attemptsSpent = spent C opened ∧ spent C opened ≤ G.maxAttempts
  ghosts : List.Forall₂ Ghost (s.runs.filter (·.party ∈ C)) h.ghosts
  fast : Sides K C s links h.s.fast
/-- The number of a run names its task in the list L. -/
def Home (L : List (Task G)) (no : ℕ) (t : Task G) (j : Party G) : Prop :=
  ∃ t' ∈ L[no]?, t = t'.afterCommit ∧ (t.receivers = ∅ → j ∈ G.members t.committee)
def Homes (L : List (Task G)) (s : State G) : Prop := ∀ b ∈ s.runs, Home L b.own.1 b.transcript.task b.party
def tasks (w : World G) : List (Task G) := w.committed.map (·.1.1)
/-- The relation between the game with falls, the static adversary and the static game. -/
structure Good (z : Stand G × τ) (b : Mind G) (y : World G × Held G × τ) : Prop where
  mind : b.z = veil C z.1
  same : y.2.2 = z.2 ∧ K.Inv z.2
  sane : z.1.Sane ∧ z.1.fallen ⊆ C
  near : Near C z.1.fallen z.1.w y.1 b.slots
  buffer : Buffer C z.1.w y.1 b.slots y.2.1
  far : Far K C z.1.s z.1.links z.1.opened y.2.1
  homes : Homes (tasks z.1.w) z.1.s
  lost : y.2.1.lost = false
/-- The caps, read at C. -/
def CappedAt (z : Stand G) : Prop := (∀ t : Task G, led C z.w t ≤ t.cap.2) ∧ spent C z.opened ≤ G.maxAttempts
/-- The game with falls pays nothing from here on. -/
def Dead (z : (Stand G × τ) × Bool) : Prop := z.2 = true ∨ ¬ z.1.1.fallen ⊆ C ∨ ¬ CappedAt C z.1.1
/-- Both games are over, or both give one reply and stay related. -/
def Fits {x : Act G} (l : x.Reply × (Stand G × τ) × Bool) (r : Option (x.Reply × Mind G) × World G × Held G × τ) : Prop :=
  (Dead C l.2 ∧ (r.1 = none ∨ r.2.2.1.lost = true)) ∨ ∃ b, r.1 = some (l.1, b) ∧ l.2.2 = false ∧ Good K C l.2.1 b r.2
/-- The claim for one act. -/
def Follows (x : Act G) : Prop := ∀ z b y, Good K C z b y →
  Pair (Fits K C) (flagged (K.lazy g C) x (z, false)) (lawWith (K.static g C) (play g C x b) y)
/-- The premises of all steps. -/
structure Set : Prop where
  fit : G.Fit
  bears : G.Bears C
  fine : K.Fine g C
end MoulinHelped.Adaptive.Wrap
