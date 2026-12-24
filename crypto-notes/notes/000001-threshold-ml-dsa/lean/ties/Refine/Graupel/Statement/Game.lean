import Refine.Graupel.Statement.Party
import Graupel.Statement.Game
import Mathlib.Probability.ProductMeasure
/-! # The security game, played on the crate's calls

An honest machine keeps the crate's values and passes the network's bytes to the crate's calls. The dealer and the
loading of the table stay those of the model. The oracles are one table O, drawn at the start, on which the hashes of
the crate, the adversary and the verifier all read. The claim turns each adversary on this game into one on the model's
game, which makes no more oracle calls and wins at least as often. Adversaries are classical.

The machine has duties that the crate leaves to its caller. It draws a fresh seed for each batch, remembers each
identifier that it has made, never copies or restores a state, gives up a run when the network lets it time out, and
tells the network that a call failed but not why. It never calls set_mark, which is the caller's to call once the
committee has confirmed a new share. The caps on blocks and attempts are a rule of the game, where an attempt counts once and blocks are summed over all honest
parties, and no machine tests them. The machine forms tasks, requests and approvals from typed commands, and the claims
on parties cover other bytes. In a Deployment, load and store stand for code that is not translated, and so do the
hashes of a table and of a block. The relayed adversary runs store, file and decode, so each solver of the model's bound
runs them too, beside the deployment's hash, PRF and evaluator, in time that no claim counts. The machines do not run
KeyShare::decode, and may hold a key or a hash of a committee that is zero, which it refuses (for keys, by hand, a
chance under 2 ^ -242 at 128 parties, which no claim counts). -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe
  Finset Function MeasureTheory

abbrev Table' := (z : Oracle) → z.Ans
/-- The crate's hashes for each table of the oracles, an engine, and the way from the dealer's output to Rust values.
R is the hash of reports. All shares of a key carry one mark and one report, so file, the key file's M', is public. -/
structure Deployment where
  {E : Evaluator} {Eng Blk Att : Type} (T N : ℕ) (sizes : 2 ≤ T ∧ T ≤ N ∧ N ≤ 128)
  (σ : Reading) (F : Primitives E) (X : Table' → Ext)
  (oracles : ∀ O, Oracles (X O) σ O) (hashes : ∀ O, Hashes (X O) F.hash) (prfs : ∀ O, Prfs (X O) F.prf)
  (I : engine.Engine Eng Blk Att) (load : Table → table.Table Eng) (law : ∀ t, Law I (load t).engine E σ F.hash t)
  (ring : ∀ t, IsRing (load t).ring) (signing : ∀ t, HoldsCiphertext (load t).signing_row (t.bodiesOk.2.1, t.halvesOk.2.1))
  (R : Bytes → Digest) (reports : ∀ O, Reports (X O) R) (file : Table → Bytes) (store : Secrets → key.KeyShare)
  (stored : ∀ O (p : Secrets) (hT : p.T = T) (hN : p.N = N) (hi : p.id.val < N) (hA : p.table.A = O (.expandA p.table.ρ)),
    p.handle = F.hash (.sharing p.table.toPublished T N) →
    Setting.HoldsShare ⟨X O, σ, O, F, oracles O, hashes O, prfs O, p, hT ▸ hN ▸ ⟨sizes.1, sizes.2.1, sizes.2.2, hi⟩, hA,
      I, load p.table, law p.table, R, reports O, file p.table, ring _, signing _⟩ (store p) ∧ (store p).group.table = (load p.table).hash)

/-! ## An honest machine -/
/-- The value that a machine keeps for a run. -/
inductive Held (Eng Blk Att : Type)
  | idle | committed (x : party.CoinCommitted) | opened (x : party.CoinOpened)
  | bound (x : party.NoncesCommitted Eng Blk Att) | requested (x : party.WOpened Eng Blk Att)
  | told (x : party.StatisticShared Eng Blk Att)
/-- The machine of a party of the key holds its share and the table. It knows each identifier under which it has made a
batch, and holds the batch while no run does. -/
structure Machine (Eng Blk Att : Type) where
  (share : Option key.KeyShare) (table : Table) (handle : Digest) (run : ℕ → Held Eng Blk Att)
  (batch : Digest → Option (Option (party.Batch Eng Blk Att)))

namespace Deployment
variable (D : Deployment)
abbrev Held := Refine.Graupel.Held D.Eng D.Blk D.Att
abbrev Machine := Refine.Graupel.Machine D.Eng D.Blk D.Att
def machine (p : Secrets) : D.Machine :=
  ⟨if p.id.val < D.N then some (D.store p) else none, p.table, p.handle, fun _ => .idle, fun _ => none⟩
/-- Bytes as a vector, if their length fits a machine word with room for the prefix of a message. -/
def vector (x : Bytes) : Option (alloc.vec.Vec U8) :=
  if h : x.length + 321 ≤ Usize.max then some (.from (unbytes x) (by simp; omega)) else none
/-- The reply, the notes and the new state. The network learns of a refusal or an abort only that no reply comes. -/
abbrev Outcome := (Option Bytes × List (Note types)) × D.Machine
variable {D} in
/-- What a call of the crate leaves. By the claims on parties no call panics. -/
def after {α ε : Type} (call : Result (core.result.Result α ε)) (ok : α → D.Outcome) (err : D.Outcome) : D.Outcome :=
  if h : ∃ y, call = .ok (.Ok y) then ok h.choose else err
/-- One step of run r, on a command, on bytes, or on none when the network lets the run time out. -/
def step (X : Ext) (r : ℕ) (x : Command types ⊕ Option Bytes) (seed : Seed) (m : D.Machine) : D.Outcome :=
  let tb := D.load m.table
  let put (h : D.Held) : D.Machine := { m with run := update m.run r h }
  let keep (rid : Digest) (b) (m' : D.Machine) : D.Machine := { m' with batch := update m'.batch rid (some b) }
  let refuse : D.Outcome := ((none, []), m); let stop : D.Outcome := ((none, []), put .idle)
  let send (y : alloc.vec.Vec U8) (m' : D.Machine) : D.Outcome := ((some (bytes y.val), []), m')
  match m.run r, x with
  | .idle, .inl (.other (.inl t)) => match m.share, vector (taskBytes m.handle t) with
    | some k, some v => after (@party.start X _ k tb v.deref (arr 48#usize seed)) (fun y => send y.2 (put (.committed y.1))) refuse
    | _, _ => refuse
  | .idle, .inl (.sign ⟨h, S, msg, .inr (rid, I)⟩) =>
    match m.batch rid, vector (requestBytes rid I), vector (numbers S), vector msg with
    | some (some b), some v, some s, some f =>
      if h = ⟨m.table.pk, committee D.T D.N⟩ then
        after (@party.Batch.open_w X _ _ _ D.I b v.deref ⟨arr 64#usize m.handle, s, f⟩)
          (fun y => ((some (bytes y.2.val), [.release (dig y.1.view)]), keep rid none (put (.requested y.1)))) refuse
      else refuse
    | _, _, _, _ => refuse
  | .idle, _ | _, .inl _ => refuse
  | .requested st, .inr none => after (.Ok (E := Unit) <$> party.WOpened.abandon D.I st)
      (fun b => ((none, []), keep (dig b.id) (some b) (put .idle))) stop
  | .told st, .inr none => after (.Ok (E := Unit) <$> party.StatisticShared.abandon D.I st)
      (fun b => ((none, []), keep (dig b.id) (some b) (put .idle))) stop
  | _, .inr none => stop
  | h, .inr (some y) => match vector y, h with
    | none, _ | _, .idle => refuse
    | some v, .committed st => after (party.CoinCommitted.open_coin st v.deref) (fun y => send y.2 (put (.opened y.1))) stop
    | some v, .opened st => after (@party.CoinOpened.commit_nonces X _ _ _ D.I st tb v.deref) (fun y =>
        if m.batch (dig y.1.batch) = none then send y.2 (keep (dig y.1.batch) none (put (.bound y.1))) else stop) stop
    | some v, .bound st => after (@party.NoncesCommitted.finish X _ _ _ D.I st v.deref)
        (fun b => ((some [], []), keep (dig b.id) (some b) (put .idle))) stop
    | some v, .requested st => after (@party.WOpened.share_statistic X _ _ _ D.I st tb v.deref)
        (fun y => send y.2 (put (.told y.1))) stop
    | some v, .told st => after (@party.StatisticShared.respond X _ _ _ D.I st tb v.deref)
        (fun y => send y.2 (keep (dig y.1.id) (some y.1) (put .idle))) stop

/-! ## The game -/
abbrev Steps := ℕ → Command types ⊕ Option Bytes → Seed → D.Machine → D.Outcome
/-- The model's scheme with other machines, whose step is f. -/
abbrev schemeWith (f : D.Steps) : Scheme types Oracle Oracle.Ans where
  In := Option Bytes
  Out := Option Bytes
  State := D.Machine
  Coins := Seed
  setup := (fun d => (d.1, fun i => D.machine (d.2 i).secrets, ())) <$> deal D.F D.T D.N
  card _ i := i
  given pub h := h = ⟨pub.pk, committee D.T D.N⟩
  coins := unif Seed
  step _ r x seed m := pure (f r x seed m)
  ideal _ _ x := x.elim
  verify := (scheme D.F D.T D.N).verify
/-- The caps of the model, on a list of commands. -/
def Capped (commands : List (Command types)) : Prop :=
  (commands.map fun | .other (.inl t) => t.extra.val + 1 | _ => 0).sum ≤ 2 ^ 64 ∧
  {x : Digest × Attempt | ∃ r I, .sign r ∈ commands ∧ r.aux = .inr (x.1, I) ∧ x.2 ∈ I}.ncard ≤ 2 ^ 60
def modelWith (f : D.Steps) : Model (D.schemeWith f) where
  tolerates c B := #B < c.T
  allows w _ _ x := Capped (x.getLeft?.toList ++ w.events.filterMap fun | .step _ _ (.inl c) .. => some c | _ => none)
/-- The moves of an adversary. They are named on machines that never answer, so that an adversary cannot depend on the
table of the oracles. -/
abbrev Moves := Move (D.schemeWith fun _ _ _ m => ((none, []), m))
abbrev Attacker := Table × (Party → Option D.Machine) → Prog D.Moves Move.Reply (Forgery types)
/-- The same move on machines with the step f. -/
def pass (f : D.Steps) : (x : D.Moves) → Prog (Move (D.schemeWith f)) Move.Reply x.Reply
  | .oracle z => call (Q := Move (D.schemeWith f)) (R := Move.Reply) (.oracle z)
  | .step i r x => call (Q := Move (D.schemeWith f)) (R := Move.Reply) (.step i r x)
  | .corrupt i => call (Q := Move (D.schemeWith f)) (R := Move.Reply) (.corrupt i)
  | .ideal _ x => x.elim
/-- One run of party c started on the request r, noted its release on the view y.1, and replied to the bytes y.2.1 and,
later, to the bytes y.2.2, which are not empty. The log holds the newest event first. -/
def Finished (f : D.Steps) (w : Log (D.schemeWith f)) (y : Digest × Bytes × Bytes) (c : Party) (r : Request types) : Prop :=
  y.2.2 ≠ [] ∧ ∃ run m m', w.Started c run (.sign r) ∧ w.Noted c run (.release y.1) ∧
    List.Sublist [.step c run (.inr (some y.2.2)) (some m') [], .step c run (.inr (some y.2.1)) (some m) []] w.events
/-- No request for the message reached the moment at all its honest signers with the same inputs. -/
def Unsigned (f : D.Steps) : Moment → Log (D.schemeWith f) → Forgery types → Prop
  | .opened, w, x => ∀ y, (D.modelWith f).New w (w.Released y) true 4 x
  | .answered, w, x => ∀ y, (D.modelWith f).New w (D.Finished f w y) true 4 x
/-- A valid signature on a message that does not count as signed. -/
def goal (f : D.Steps) (moment : Moment) : Goal (D.schemeWith f) (Forgery types) :=
  (D.modelWith f).forged 4 (D.Unsigned f moment)
/-- The chance of a forgery on the crate's calls, when the oracles are the table O. -/
def forgeAt (moment : Moment) (C : Finset Party) (A : D.Attacker) (O : Table') : ℝ :=
  let f := D.step (D.X O)
  (D.modelWith f).adv (.fixed O) C (D.goal f moment) fun v => (A v).via (D.pass f)

/-! ## The reduction to the model's game -/
/-- What the public messages show of a run. -/
inductive Phase
  | idle | committed (t : Task) | opened (t : Task) | bound (t : Task) (rid : Digest)
  | requested (t : Task) (rid : Digest) (I : Finset Attempt) | told (t : Task) (rid : Digest) (I : Finset Attempt)
/-- The corrupt parties, the commands so far, the phase of each run, the task of each batch that no run holds, and the
key file's M' that the parties may sign. -/
structure Record where
  (corrupt : Party → Prop) (commands : List (Command types)) (run : Party → ℕ → Phase)
  (ready : Party → Digest → Option Task) (file : Bytes)
/-- A value with the property, or else d. -/
def choose {α : Type} (P : α → Prop) (d : α) : α := if h : ∃ x, P x then h.choose else d
/-- The message of the model that the bytes encode, or else one that fails the test of its shape. -/
def decode : Phase → Bytes → Input
  | .idle, _ => .coinCommitments fun _ => none
  | .committed t, x => .coinCommitments (choose (fun L => On (· ∈ t.signers) L ∧ x = row (entries L)) fun _ => none)
  | .opened t, x => .coinOpeners (choose (fun o => On (· ∈ t.signers) o ∧ x = row (entries o)) fun _ => none)
  | .bound t _, x => .bodies (choose (fun b => Shaped t b ∧ x = bodiesBytes t b) fun _ => (0, fun _ => none))
  | .requested t _ I, x =>
      .openers (choose (fun o => (∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a)) ∧ x = byParty o) fun _ _ => none)
  | .told _ _ I, x =>
      .values (choose (fun v => On (· ∈ I) v ∧ x = valuesBytes v) fun _ => if I = ∅ then some 0 else none)
/-- The phase after the model's answer, and the batch that it frees or takes. -/
def Record.next (w : Record) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (y : Output) : Record :=
  let put (p : Phase) : Record := { w with run := update w.run i (update (w.run i) r p) }
  let mark (rid : Digest) (t : Option Task) (w' : Record) : Record :=
    { w' with ready := update w'.ready i (update (w'.ready i) rid t) }
  match w.run i r, x, y with
  | _, _, .refused => w
  | .idle, .inl (.other (.inl t)), .coinCommitment _ => put (.committed t)
  | .committed t, _, .coinOpener _ => put (.opened t)
  | .opened t, _, .commitments rid _ => put (.bound t rid)
  | .bound t rid, _, .done => mark rid (some t) (put .idle)
  | .idle, .inl (.sign ⟨_, _, _, .inr (rid, I)⟩), .openers .. =>
      (w.ready i rid).elim w fun t => mark rid none (put (.requested t rid I))
  | .requested t rid _, _, .valueShares y => put (.told t rid (support y))
  | .told t rid _, _, .responseShares _ => mark rid (some t) (put .idle)
  | _, _, _ => put .idle
/-- The count of signers, which the length of the last reply reads. -/
def Phase.signers : Phase → ℕ | .told t .. => #t.signers | _ => 0
/-- The crate takes a request if the machine holds the batch, M' fits a machine word, and an M' that starts with 255 is
the key file's. The machine passes any M' that the operator approves. Approval's constructors, which form M' from a
context and a message or from a key file, have claims of their own (Approves). -/
def Passes (w : Record) (i : Party) : Command types → Prop
  | .sign ⟨_, _, msg, .inr (rid, _)⟩ => (w.ready i rid).isSome ∧ msg.length + 321 ≤ Usize.max ∧
      (msg.head? = some 255 → msg = w.file)
  | _ => True
/-- Answers each move by at most one move in the model's game. -/
def host : (x : D.Moves) → Record → Prog (Move (scheme D.F D.T D.N)) Move.Reply (x.Reply × Record)
  | .oracle z, w => (·, w) <$> call (Q := Move (scheme D.F D.T D.N)) (R := Move.Reply) (.oracle z)
  | .corrupt _, w => pure (none, w)
  | .ideal _ x, _ => x.elim
  | .step i r x, w =>
    let forward (x : Command types ⊕ Input) (w' : Record) :=
      (fun y => (y.map fun y => (reply (w.run i r).signers y.1, y.2), y.elim w fun y => w'.next i r x y.1)) <$>
        call (Q := Move (scheme D.F D.T D.N)) (R := Move.Reply) (.step i r x)
    match x with
    | .inl c => if Capped (c :: w.commands) then
        forward (.inl (if Passes w i c then c else .other (.inr (0, ∅)))) { w with commands := c :: w.commands }
      else pure (none, w)
    | .inr x => if w.corrupt i then pure (none, w) else match w.run i r, x with
      | .idle, _ => pure (some (none, []), w)
      | .requested t rid _, none | .told t rid _, none => pure (some (none, []), Record.next
          { w with run := update w.run i (update (w.run i) r (.bound t rid)) } i r (.inr (decode .idle [])) .done)
      | _, none => pure (some (none, []), w.next i r (.inr (decode .idle [])) .dropped)
      | p, some y => if y.length + 321 ≤ Usize.max then forward (.inr (decode p y)) w else pure (some (none, []), w)
/-- The adversary on the model's game. It runs A once. -/
def relay (A : D.Attacker) : _root_.Graupel.Adversary D.F D.T D.N := fun v => Prod.fst <$>
  (A (v.1, fun i => (v.2 i).map fun s => D.machine s.secrets)).serve D.host
    ⟨fun i => (v.2 i).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file v.1⟩
end Deployment

instance (z : Oracle) : MeasurableSpace z.Ans := ⊤
/-- Each entry of the table is drawn from its distribution, apart from all others. -/
def tables : Measure Table' := Measure.infinitePi fun z => (Oracle.dist z).toMeasure
/-- **The bound carries to the code,** at both moments at which a message may count as signed. At each table the
adversary forges on the crate's calls at most as often as the relayed one on the model's steps. The mean of the latter over tables is the chance that the model's theorem bounds. The
relayed adversary makes no more oracle calls, and no more other moves. -/
def Carried : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset Party) (A : D.Attacker),
  let g (O : Table') := (model D.F D.T D.N).adv (.fixed O) C (goal D.F D.T D.N moment) (D.relay A)
  (∀ O, D.forgeAt moment C A O ≤ g O) ∧ Measurable g ∧ ∫ O, g O ∂tables = forge D.F D.T D.N moment C (D.relay A) ∧
  (∀ n, (∀ v, (A v).Calls Move.isOracle n) → ∀ v, (D.relay A v).Calls Move.isOracle n) ∧
  ∀ m, (∀ v, (A v).Calls (!Move.isOracle ·) m) → ∀ v, (D.relay A v).Calls (!Move.isOracle ·) m
end Refine.Graupel
