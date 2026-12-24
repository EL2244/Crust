import Refine.GraupelReshare.Statement.Party
import Refine.Graupel.Statement.Game
/-! # The security game across resharing, played on the calls of both crates

An honest machine signs by the machine of Refine.Graupel.Statement.Game, and passes the bytes of a run of resharing to
the calls of graupel-reshare. The dealer of the first sharing, the loading of the table and the drawing of lasting keys
stay those of the model. The oracles are one table W, drawn at the start. The claim turns each adversary on this game
into one on the model's game, which makes no more calls and wins at least as often. Adversaries are classical, and
corruption is static. The relay runs store, file and the hash and parses public bytes, and the solvers run the PRF and
the evaluator, in time that no bound counts.

Beside its duties in signing, the machine draws a fresh seed for each run and refuses to reshare on a line in which an
ML-KEM key stands twice. It passes the name of the share that it holds, in one step with the write, and never removes a
share. On this name the crate refuses a second share. A new party learns the handle of the old group key from the
network, and the crate tests it against the request. The crate itself tests the keys of the request's two committees,
and no bound holds the chance that two keys of other committees meet.
The machine never takes the last call of a move, which marks the stored share, since the model has no such step. So
a deployment that takes that call is outside this game, for key files and for ordinary messages. Marked/Statement has the call. The cap on requests is a rule of the game.

The dealt key has two names in the model, the input sharing and the input group with the table's hash as its handle,
and the crate hashes both as one string. The model's term on collisions counts this pair only if a run of resharing
ends with the table's hash as its handle. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function MeasureTheory
open Refine.Graupel.Deployment (vector Phase)

abbrev Tables := (z : Oracles) → z.Ans
/-- The part of a table that signing reads, and a table with that part replaced. -/
abbrev Tables.signing (W : Tables) : Table' := fun z => W (.inl z)
def Tables.with (W : Tables) (O : Table') : Tables | .inl z => O z | .inr z => W (.inr z)
/-- The calls of both crates for each table, ML-KEM, an engine, and the way from the dealer's output to Rust values. The
dealer stores a share with the hash of its committee, the order number 0, the table's hash as its handle, the mark, and
zeros for its origin and its own pair key. It deals to
committee 0 alone, and stored is asked at each size so that signer below exists. valid asks that the key of every seed passes the crate's test, which for ML-KEM-1024 fails with a chance near 2 ^ -113 by a heuristic count (2 ^ 256 values of d, each blank with a chance under 2 ^ -369). -/
structure Deployment where
  {E : Evaluator} {L : Line} {Eng Blk Att : Type}
  (sizes : ∀ r : L.Place, 2 ≤ L.t r ∧ L.t r ≤ L.n r ∧ L.n r ≤ 128) (short : L.last < 2 ^ 64)
  (M : Mlkem) (valid : ∀ s, M.valid (M.ek s)) (σ : Reading) (F : Prims E L Capsule) (X : Tables → graupel_reshare.Ext)
  (oracles : ∀ W, Refine.Graupel.Oracles (X W).toExt σ W.signing) (hashes : ∀ W, Refine.Graupel.Hashes (X W).toExt F.base.hash)
  (prfs : ∀ W, Refine.Graupel.Prfs (X W).toExt F.base.prf) (R : Bytes → Digest) (reports : ∀ W, Reports (X W).toExt R)
  (kems : ∀ W, Kems (X W) M) (runHashes : ∀ W, Hashes (X W) fun x => F.hash (.inr x)) (weighs : ∀ W, Weighs (X W) W)
  (runPrfs : ∀ W, Prfs (X W) F.prf)
  (I : graupel.engine.Engine Eng Blk Att) (load : Table → graupel.table.Table Eng)
  (law : ∀ t, Law I (load t).engine E σ F.base.hash t) (ring : ∀ t, IsRing (load t).ring)
  (signing : ∀ t, HoldsCiphertext (load t).signing_row (t.bodiesOk.2.1, t.halvesOk.2.1))
  (zero : ∀ t (z : Fin 3), ∃ c ∈ (load t).zero_rows.val[z.val]?, HoldsCiphertext c (zeroRow t z))
  (key_id : ∀ W t (g : graupel.key.GroupKey) x, bytes g.public_key.val = t.pk.encode → g.table = (load t).hash →
    bytes x.val = groupBytes g → (X W).hash_key_id x ⦃ d =>
      dig d = F.hash (.inr (.group t.toPublished g.threshold.val g.parties.val (dig g.handle))) ⦄)
  (file : Digest → L.Place → Table → Bytes) (store : Digest → Secrets → graupel.key.KeyShare)
  (registered : ∀ d p, dig (store d p).committee = d ∧ (store d p).order.val = 0 ∧
    (store d p).group.handle = (load p.table).hash ∧ dig (store d p).origin = 0 ∧ (store d p).mark ∧
    (p.id.val < p.N → Are (((store d p).pair_keys.val.val.drop (32 * p.id)).take 32) (0 : Key)))
  (stored : ∀ d (r : L.Place) W (p : Secrets) (hT : p.T = L.t r) (hN : p.N = L.n r) (hi : p.id.val < L.n r)
    (hA : p.table.A = W.signing (.expandA p.table.ρ)), p.handle = F.base.hash (.sharing p.table.toPublished (L.t r) (L.n r)) →
    Refine.Graupel.Setting.HoldsShare ⟨(X W).toExt, σ, W.signing, F.base, oracles W, hashes W, prfs W, p,
      hT ▸ hN ▸ ⟨(sizes r).1, (sizes r).2.1, (sizes r).2.2, hi⟩, hA, I, load p.table, law p.table, R, reports W,
      file d r p.table, ring _, signing _⟩ (store d p) ∧ (store d p).group.table = (load p.table).hash)

namespace Deployment
variable (D : Deployment)
abbrev τ := Reshare.types D.L Capsule
abbrev model := Reshare.scheme (kem := D.M.kem) D.F
def names (ek : Seat D.L → Capsule) (r : D.L.Place) : Digest := D.F.hash (.inr (roster (kem := D.M.kem) ek r))
/-- The deployment of signing for committee r, beside the oracle of the weights in W. The machines read its step. Shares of
later committees carry no mark. -/
def signer (W : Tables) (ek : Seat D.L → Capsule) (r : D.L.Place) : Refine.Graupel.Deployment where
  T := D.L.t r
  N := D.L.n r
  sizes := D.sizes r
  σ := D.σ
  F := D.F.base
  X O := (D.X (W.with O)).toExt
  oracles O := D.oracles (W.with O)
  hashes _ := D.hashes _
  prfs _ := D.prfs _
  I := D.I
  load := D.load
  law := D.law
  ring := D.ring
  signing := D.signing
  R := D.R
  reports _ := D.reports _
  file t := if r = 0 then D.file (D.names ek r) r t else []
  store p := if r = 0 then D.store (D.names ek r) p else { D.store (D.names ek r) p with mark := false }
  stored O p hT hN hi hA hh := by
    obtain ⟨⟨a, b, c, d, e, f, g⟩, t⟩ := D.stored (D.names ek r) r (W.with O) p hT hN hi hA hh
    split_ifs
    exacts [⟨⟨a, b, c, d, e, f, g⟩, t⟩, ⟨⟨a, b, c, d, e, f, rfl⟩, t⟩]

/-! ## An honest machine -/
/-- The value that a machine keeps for a run of resharing. -/
inductive Kept
  | idle | oldGreeted (x : graupel_reshare.OldGreeted) | oldJoined (x : graupel_reshare.OldJoined)
  | newGreeted (x : graupel_reshare.NewGreeted) | newJoined (x : graupel_reshare.NewJoined)
  | added (x : graupel_reshare.NewAdded) | weighed (x : graupel_reshare.NewWeighed) | listed (x : graupel_reshare.NewListed)
/-- The machine of signing, the seed of the ML-KEM key, the secret for coins, all encapsulation keys, the handle that the
network offered last, and the runs of resharing. -/
structure Machine where
  (sign : Refine.Graupel.Machine D.Eng D.Blk D.Att) (host : Host) (hk : Key) (ek : Seat D.L → Capsule) (offered : Digest)
  (runs : ℕ → Kept)
/-- The machine for a first state of the model. -/
def machine (x : D.model.State) : D.Machine :=
  let none' : Refine.Graupel.Machine D.Eng D.Blk D.Att := ⟨none, x.1.table, 0, fun _ => .idle, fun _ => none⟩
  ⟨x.1.held.elim none' fun s => { none' with
      share := if s.secrets.id.val < D.L.n 0 then some (D.store (x.1.names 0) { s.secrets with keys := x.2.1.held }) else none
      handle := s.secrets.handle }, x.2.1.dk, x.2.1.hk, x.2.2, 0, fun _ => .idle⟩
/-- The network sends bytes for a run, lets it time out, or offers the handle of a group key. -/
inductive Sent | bytes (x : Bytes) | timeout | offer (handle : Digest)
abbrev Outcome := (Option Bytes × List (Note D.τ)) × D.Machine
/-- A value with the property, if there is one. -/
def some' {α : Type} (P : α → Prop) : Option α := if h : ∃ x, P x then some h.choose else none
/-- No ML-KEM key stands twice on the line. -/
def Apart (ek : Seat D.L → Capsule) : Prop :=
  ∀ s s' : Seat D.L, s.2.val < D.L.n s.1 → s'.2.val < D.L.n s'.1 → ek s = ek s' → s = s'
/-- The request that a command to reshare names. -/
def request (pk : PK) : Command D.τ → Option (Reshare.Request D.L)
  | .reshare h new (.inr (S, d)) => let q : Reshare.Request D.L := ⟨.ofNat _ h.com.label, d, S, .ofNat _ new.label⟩
      if h = ⟨pk, Reshare.committee q.old⟩ ∧ new = Reshare.committee q.new then some q else none
  | _ => none
/-- The command of signing that a command names at seat s. -/
def signed (pk : PK) (s : Seat D.L) : Command D.τ → Option (Command _root_.Graupel.types)
  | .other (.inl (.inl t)) => some (.other (.inl t))
  | .sign ⟨h, S, msg, .inl (.inr x)⟩ => if h = ⟨pk, Reshare.committee s.1⟩ ∧ ∀ s' ∈ S, s'.1 = s.1 then
      some (.sign ⟨⟨pk, _root_.Graupel.committee (D.L.t s.1) (D.L.n s.1)⟩, S.image (·.2), msg, .inr x⟩) else none
  | _ => none
variable {D} in
/-- What a call leaves. By the claims on participants no call panics. The kind of an abort stays in the machine. -/
def after {α ε : Type} (call : Result (core.result.Result α ε)) (ok : α → D.Outcome) (err : D.Outcome) : D.Outcome :=
  (some' fun y => call = .ok (.Ok y)).elim err ok
variable {D} in
/-- The name of the share that a machine holds, if it holds one: the hashes of group key and committee, and the number. -/
def Machine.standing (m : D.Machine) : Slice (Str 129#usize) :=
  .from (m.sign.share.map fun k => .from ((arr 64#usize m.sign.handle).val ++ k.committee.val ++ [k.party]) (by simp)).toList
    (by cases m.sign.share <;> simp <;> scalar_tac)
/-- Round 1 on the request q. An old signer passes its share, and a new party the group key under the offered handle. -/
def start (W : Tables) (s : Seat D.L) (r : ℕ) (q : Reshare.Request D.L) (seed : Seed) (m : D.Machine) : D.Outcome :=
  let refuse : D.Outcome := ((none, []), m)
  let send (y : alloc.vec.Vec U8) (h : Kept) : D.Outcome := ((some (bytes y.val), []), { m with runs := update m.runs r h })
  let tb := D.load m.sign.table
  let joins (old new : graupel_reshare.Committee) (x : Slice U8) : D.Outcome :=
    match some' fun k : graupel.key.GroupKey => dig k.handle = m.offered ∧ k.threshold.val = D.L.t q.old ∧
        k.parties.val = D.L.n q.old ∧ bytes k.public_key.val = m.sign.table.pk.encode ∧ k.table = tb.hash,
      some' (Names · s.2) with
    | some k, some i => if D.Apart m.ek ∧ s.1 = q.new ∧ s.2.val < D.L.n s.1 then
        after (@graupel_reshare.start_new (D.X W) _ (arr 64#usize m.host) (arr 32#usize m.hk) i m.standing k tb old new x
          (arr 48#usize seed)) (fun y => send y.2 (.newGreeted y.1)) refuse
      else refuse
    | _, _ => refuse
  match some' (Seats m.ek · q.old), some' (Seats m.ek · q.new), vector (taskOf (D.names m.ek) q), m.sign.share with
  | some old, some new, some x, some k => if D.Apart m.ek ∧ s.1 = q.old then
      after (@graupel_reshare.start_old (D.X W) k (arr 64#usize m.host) old new x.deref (arr 48#usize seed))
        (fun y => send y.2 (.oldGreeted y.1)) refuse
    else joins old new x.deref
  | some old, some new, some x, none => joins old new x.deref
  | _, _, _, _ => refuse
/-- Rounds 2 to 7 on the bytes x. A stored share starts the machine of signing under the identifier of its group key. -/
def advance (W : Tables) (r : ℕ) (x : Slice U8) (m : D.Machine) : D.Outcome :=
  let X := D.X W; let tb := D.load m.sign.table
  let put (h : Kept) : D.Machine := { m with runs := update m.runs r h }
  let stop : D.Outcome := ((none, []), put .idle)
  let send (y : alloc.vec.Vec U8) (h : Kept) : D.Outcome := ((some (bytes y.val), []), put h)
  match m.runs r with
  | .idle => ((none, []), m)
  | .oldGreeted st => after (@graupel_reshare.OldGreeted.join X st x) (fun y => send y.2 (.oldJoined y.1)) stop
  | .oldJoined st => after (@graupel_reshare.OldJoined.deal X st tb.ring x) (send · .idle) stop
  | .newGreeted st => after (@graupel_reshare.NewGreeted.join X st x) (fun y => send y.2 (.newJoined y.1)) stop
  | .newJoined st => after (@graupel_reshare.NewJoined.add X st tb.ring x) (fun y => send y.2 (.added y.1)) stop
  | .added st => after (@graupel_reshare.NewAdded.weigh X st x) (fun y => send y.2 (.weighed y.1)) stop
  | .weighed st => after (@graupel_reshare.NewWeighed.list X _ st tb x) (fun y => send y.2 (.listed y.1)) stop
  | .listed st =>
      after (@graupel_reshare.NewListed.store X st tb.ring m.standing x) (fun y =>
        after (.Ok (E := Unit) <$> @graupel.key.GroupKey.id X.toExt y.1.group) (fun d =>
          ((some (bytes y.2.2.val.val), [.key m.sign.table.pk]),
            { put .idle with sign := ⟨some y.1, m.sign.table, dig d, fun _ => .idle, fun _ => none⟩ })) stop) stop
/-- One step of run r at seat s. -/
def step (W : Tables) (s : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Sent) (seed : Seed) (m : D.Machine) : D.Outcome :=
  let sign (x : Command _root_.Graupel.types ⊕ Option Bytes) : D.Outcome :=
    let y := (D.signer W m.ek s.1).step (D.X W).toExt r x seed m.sign
    ((y.1.1, y.1.2.filterMap fun | .release v => some (.release v) | _ => none), { m with sign := y.2 })
  match x, m.runs r with
  | .inl c, _ => (D.request m.sign.table.pk c).elim
      ((D.signed m.sign.table.pk s c).elim ((none, []), m) fun c => sign (.inl c)) fun q => D.start W s r q seed m
  | .inr (.offer h), _ => ((none, []), { m with offered := h })
  | .inr .timeout, .idle => sign (.inr none)
  | .inr (.bytes y), .idle => sign (.inr (some y))
  | .inr .timeout, _ => ((none, []), { m with runs := update m.runs r .idle })
  | .inr (.bytes y), _ => (vector y).elim ((none, []), m) fun v => D.advance W r v.deref m

/-! ## The game -/
abbrev Steps := Seat D.L → ℕ → Command D.τ ⊕ Sent → Seed → D.Machine → D.Outcome
/-- The model's scheme with other machines, whose step is f. -/
abbrev schemeWith (f : D.Steps) : Scheme D.τ Oracles Oracles.Ans where
  In := Sent
  Out := Option Bytes
  State := D.Machine
  Coins := Seed
  setup := (fun d => (d.1, fun s => D.machine (d.2.1 s), ())) <$> D.model.setup
  card _ s := s
  given pub h := h = ⟨pub.1.pk, Reshare.committee 0⟩
  coins := unif Seed
  step s r x seed m := pure (f s r x seed m)
  ideal _ _ x := x.elim
  verify := D.model.verify
/-- The caps of the model, on a list of commands. -/
def Capped (commands : List (Command D.τ)) : Prop :=
  (commands.map fun | .other (.inl (.inl t)) => t.extra.val + 1 | _ => 0).sum ≤ 2 ^ 64 ∧
  {x : Digest × Attempt | ∃ r I, .sign r ∈ commands ∧ r.aux = .inl (.inr (x.1, I)) ∧ x.2 ∈ I}.ncard ≤ 2 ^ 60 ∧
  (commands.map fun | .reshare .. => 1 | _ => 0).sum ≤ 2 ^ 32
def modelWith (f : D.Steps) : Model (D.schemeWith f) where
  tolerates c B := #B < c.T
  allows w _ _ x := D.Capped (x.getLeft?.toList ++ w.events.filterMap fun | .step _ _ (.inl c) .. => some c | _ => none)
/-- The moves of an adversary, named on machines that never answer. -/
abbrev Moves := Move (D.schemeWith fun _ _ _ _ m => ((none, []), m))
abbrev Attacker := D.τ.Pub × (Seat D.L → Option D.Machine) → Prog D.Moves Move.Reply (Forgery D.τ)
/-- The same move on machines with the step f. -/
def pass (f : D.Steps) : (x : D.Moves) → Prog (Move (D.schemeWith f)) Move.Reply x.Reply
  | .oracle z => call (Q := Move (D.schemeWith f)) (R := Move.Reply) (.oracle z)
  | .step i r x => call (Q := Move (D.schemeWith f)) (R := Move.Reply) (.step i r x)
  | .corrupt i => call (Q := Move (D.schemeWith f)) (R := Move.Reply) (.corrupt i)
  | .ideal _ x => x.elim
/-- One run of machine c started on the request r, noted its release on the view y.1, and replied to the bytes y.2.1
and, later, to the bytes y.2.2, which are not empty. The log holds the newest event first. -/
def Finished (f : D.Steps) (w : Log (D.schemeWith f)) (y : Digest × Bytes × Bytes) (c : Seat D.L)
    (r : Threshold.Request D.τ) : Prop :=
  y.2.2 ≠ [] ∧ ∃ run m m', w.Started c run (.sign r) ∧ w.Noted c run (.release y.1) ∧
    List.Sublist [.step c run (.inr (.bytes y.2.2)) (some m') [], .step c run (.inr (.bytes y.2.1)) (some m) []] w.events
def Unsigned (f : D.Steps) : Moment → Log (D.schemeWith f) → Forgery D.τ → Prop
  | .opened, w, x => ∀ y, (D.modelWith f).New w (w.Released y) true 4 x
  | .answered, w, x => ∀ y, (D.modelWith f).New w (D.Finished f w y) true 4 x
/-- A valid signature on a message that does not count as signed. -/
def goal (f : D.Steps) (moment : Moment) : Goal (D.schemeWith f) (Forgery D.τ) :=
  (D.modelWith f).forged 4 (D.Unsigned f moment)
/-- The chance of a forgery on the crates' calls, when the oracles are the table W. -/
def forgeAt (moment : Moment) (C : Finset (Seat D.L)) (A : D.Attacker) (W : Tables) : ℝ :=
  (D.modelWith (D.step W)).adv (.fixed W) C (D.goal (D.step W) moment) fun v => (A v).via (D.pass (D.step W))

/-! ## The reduction to the model's game -/
/-- The round whose message a run of resharing awaits. -/
inductive Round | two | three | four | five | six | seven
/-- The bytes x are a message of the shape that participant me awaits. -/
def Due (q : Reshare.Request D.L) (me : Number) (x : Bytes) : Round → Msg Capsule → Prop
  | .two, .greetings u caps => On (· ∈ members q) u ∧ On (q.Keyed me) caps ∧ x = row (entries u) ++ row (entries caps)
  | .three, .tags t | .six, .tags t => On (fun k => (q.New k ∨ q.Old k ∧ me.val < 128) ∧ k ≠ me) t ∧ x = row (entries t)
  | .four, .points p t => On (fun k => q.Old k ∧ k ≠ me) t ∧
      On (fun j => j ∈ q.signers ∧ me.party ∉ Reshare.low (D.L.t q.new)) p ∧ x = row (entries t) ++ pointsBytes p
  | .five, .bytes b => On (·.val < D.L.n q.new) b ∧ x = row (entries b)
  | .seven, .lists l => On (·.val < D.L.n q.new) l ∧ x = listsBytes l
  | _, _ => False
/-- The round after a reply. -/
def Round.next (me : Number) : Round → Option Round
  | .two => some (if me.val < 128 then .three else .four) | .four => some .five | .five => some .six | .six => some .seven
  | .three | .seven => none
/-- The public values, the commands so far, the record of signing for each committee, the handle offered to each
machine, and the request, number and round of each open run of resharing. -/
structure Record where
  (pub : D.τ.Pub) (commands : List (Command D.τ)) (sign : D.L.Place → Refine.Graupel.Deployment.Record)
  (offered : Seat D.L → Digest) (runs : Seat D.L → ℕ → Option (Reshare.Request D.L × Number × Round))
variable {D} in
def Record.put (w : D.Record) (s : Seat D.L) (r : ℕ) (x : Option (Reshare.Request D.L × Number × Round)) : D.Record :=
  { w with runs := update w.runs s (update (w.runs s) r x) }
variable {D} in
def Record.signing (w : D.Record) (s : Seat D.L) (f : Refine.Graupel.Deployment.Record → Refine.Graupel.Deployment.Record) :
    D.Record := { w with sign := update w.sign s.1 (f (w.sign s.1)) }
/-- The machine takes the command to a crate, and the crate does not refuse it by a test that the model lacks. -/
def Passes (w : D.Record) (s : Seat D.L) (c : Command D.τ) : Prop :=
  (∀ q ∈ D.request w.pub.1.pk c, D.Apart w.pub.2 ∧ (s.1 ≠ q.old →
    D.F.hash (.inr (.group w.pub.1.toPublished (D.L.t q.old) (D.L.n q.old) (w.offered s))) = q.handle)) ∧
  ∀ c' ∈ D.signed w.pub.1.pk s c, Refine.Graupel.Deployment.Passes (w.sign s.1) s.2 c'
/-- The bytes of a reply of the model. -/
def told (n : ℕ) : Output ⊕ Reply Capsule → Option Bytes := Sum.elim (reply n) said
/-- Answers each move by at most one move in the model's game. -/
def host : (x : D.Moves) → D.Record → Prog (Move D.model) Move.Reply (x.Reply × D.Record)
  | .oracle z, w => (·, w) <$> call (Q := Move D.model) (R := Move.Reply) (.oracle z)
  | .corrupt _, w => pure (none, w)
  | .ideal _ x, _ => x.elim
  | .step s r x, w =>
    let phase := (w.sign s.1).run s.2 r
    let forward (x : Command D.τ ⊕ Input ⊕ Msg Capsule) (next : Output ⊕ Reply Capsule → D.Record) :=
      (fun y => (y.map fun y => (told phase.signers y.1, y.2), y.elim w fun y => next y.1)) <$>
        call (Q := Move D.model) (R := Move.Reply) (.step s r x)
    let silent (w' : D.Record) : Prog (Move D.model) Move.Reply _ := pure (some (none, []), w')
    match x with
    | .inl c => let w' := { w with commands := c :: w.commands }
      if ¬ D.Capped (c :: w.commands) then pure (none, w)
      else if ¬ D.Passes w s c then forward (.inl (.other (.inr (∅, 0)))) fun _ => w'
      else forward (.inl c) fun
        | .inl y => (D.signed w.pub.1.pk s c).elim w' fun c' => w'.signing s (·.next s.2 r (.inl c') y)
        | .inr (.greeting ..) => w'.put s r ((D.request w.pub.1.pk c).map fun q =>
            (q, if s.1 = q.old then oldNo s.2 else newNo s.2, .two))
        | .inr _ => w'
    | .inr x => if (w.sign s.1).corrupt s.2 then pure (none, w) else match x, w.runs s r with
      | .offer h, _ => silent { w with offered := update w.offered s h }
      | .timeout, some _ => silent (w.put s r none)
      | .bytes y, some (q, me, round) => if Usize.max < y.length + 321 then silent w else
          (some' (D.Due q me y round)).elim (silent (w.put s r none)) fun m => forward (.inr (.inr m)) fun
            | .inr .dropped => w.put s r none
            | _ => w.put s r ((round.next me).map fun round => (q, me, round))
      | .timeout, none => silent (w.signing s fun u => match phase with
          | .idle => u
          | .requested t rid _ | .told t rid _ => Refine.Graupel.Deployment.Record.next
              { u with run := update u.run s.2 (update (u.run s.2) r (.bound t rid)) } s.2 r
              (.inr (Refine.Graupel.Deployment.decode .idle [])) .done
          | _ => u.next s.2 r (.inr (Refine.Graupel.Deployment.decode .idle [])) .dropped)
      | .bytes y, none => if phase = .idle ∨ Usize.max < y.length + 321 then silent w else
          let x := Refine.Graupel.Deployment.decode phase y
          forward (.inr (.inl x)) fun y => y.getLeft?.elim w fun y => w.signing s (·.next s.2 r (.inr x) y)
/-- The adversary on the model's game. It runs A once. -/
def relay (A : D.Attacker) : Reshare.Adversary (kem := D.M.kem) D.F := fun v => Prod.fst <$>
  (A (v.1, fun s => (v.2 s).map D.machine)).serve D.host
    ⟨v.1, [], fun r => ⟨fun i => (v.2 (r, i)).isSome, [], fun _ _ => .idle, fun _ _ => none,
      if r = 0 then D.file (D.names v.1.2 0) 0 v.1.1 else []⟩, fun _ => 0, fun _ _ => none⟩
end Deployment

instance (z : Oracles) : MeasurableSpace z.Ans := ⊤
/-- Each entry of the table is drawn from its distribution, apart from all others. -/
def tables : Measure Tables := Measure.infinitePi fun z => (Oracles.dist z).toMeasure
/-- **The bound carries to the code,** at both moments at which a message may count as signed. At each table the
adversary forges on the crates' calls at most as often as the relayed one on the model's steps. The mean of the latter
over tables is the chance that the model's theorems bound. The relayed adversary makes no more moves of either kind. -/
def Carried : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset (Seat D.L)) (A : D.Attacker),
  let g (W : Tables) := (Reshare.model (kem := D.M.kem) D.F).adv (.fixed W) C (Reshare.goal (kem := D.M.kem) D.F moment) (D.relay A)
  (∀ W, D.forgeAt moment C A W ≤ g W) ∧ Measurable g ∧
  ∫ W, g W ∂tables = Reshare.forge (kem := D.M.kem) D.F moment C (D.relay A) ∧
  (∀ n, (∀ v, (A v).Calls Move.isOracle n) → ∀ v, (D.relay A v).Calls Move.isOracle n) ∧
  ∀ m, (∀ v, (A v).Calls (!Move.isOracle ·) m) → ∀ v, (D.relay A v).Calls (!Move.isOracle ·) m
end Refine.GraupelReshare
