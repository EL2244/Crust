import Refine.Rime87.Statement.Calls
import Rime.Mldsa87.Model.FlagsGame
import Rime.Mldsa87.Model.WantedGame
/-! # The forgery game, played with the translated calls

The adversary is that of the model's game on both hashes, but its messages are strings of bytes, and the translated code
answers them. The host gives each call fresh bytes, and keeps one state for each step under its handle, as the model's
process does. It hands a request the state under the request's first 64 bytes, and the call uses that state up. The log
follows what crosses the wire, a failed draw at Commit, and an approved Reveal whose Sign in the same call fails. In suite 4
it counts an attempt as released when its accept bit is sent, and Respond adds nothing. A panic, an overflow, a call that
does not return, and an answer of Recover, Reveal or Sign to bytes that do not decode count as a win. No game takes place if an honest seed gives no identity key, since such a party draws another seed.
SHAKE256 and SHAKE128 are random tables here, while F, the identity keys' ML-DSA-87 and ML-KEM are fixed functions, as in the model.

The adversary sees that a call refused, and not why, since the model has no reasons. Under wanted attempts the host drops
the picks, which follow from public values by about 16 K + T + 2 hash calls of the adversary's own for each Sign request,
beside those of Check. As in the model, it names one
description, at a row and a number of attempts that are fixed before the game, and the corrupt parties are fixed at the start. A host that copies a state, repeats fresh bytes or uses a
seed under a second description is outside the game. The host runs neither Signer::hedged nor unless_stuck, which callers must run.
Under the group's identifier, the weak win is a signature on a message on which no honest party bound a session, and the
released win one on no attempt that each honest signer answered. Strong forgery is left out. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
/-- Whether a call of SHAKE256 shows a whole stream of the fixed length that covers what the specification reads, or the bytes
that it reads at that input alone. The claims on the static game hold for both. -/
class Shown where whole : Bool
variable [Form] [Shown]
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α : Type}

/-! ## Tables -/
abbrev face := Model.both (coding φ κ) Shown.whole
abbrev Tables := (z : (face φ κ).Z) → (face φ κ).V z
instance (z : (face φ κ).Z) : MeasurableSpace ((face φ κ).V z) := ⊤
variable {φ κ}
/-- The streams of the tables. SHAKE128 is read at the inputs of ExpandA alone. -/
def Tables.oracles (g : Tables φ κ) : Oracles φ κ :=
  ⟨fun y => Whole.stream (g (.inr (.o y))), fun y => if h : ∃ p, spotBytes p = y then Whole.stream (g (.inl h.choose)) else 0⟩
/-- A value that meets P, if there is one. -/
def decode (P : α → Prop) : Option α := if h : ∃ y, P y then some h.choose else none

/-! ## The game -/
/-- With a Reveal request the adversary names the signer set u, the context c and the message e that the application
approves, and the host gives them to the call under the name of the process's key, under which the log files them. So the test
of this name always passes here, and no bound rests on it. An approval for one key that reaches a process of another key is
outside the game, and only the claims on calls say that the code refuses it. -/
inductive Call (φ : Fns) {ρ : Row} (κ : Caps ρ.n)
  | name (p : Description (G φ κ)) | start (i : Fin ρ.n) | deliver (m : ℕ) (b : Slice U8) | recover (i : Fin ρ.n) (b : Slice U8)
  | ack (i : Fin ρ.n) (gid : Dig) | pair (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8)
  | offer (m : ℕ) | commit (m : ℕ) (b : Slice U8) | reveal (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8) | sign (m : ℕ) (b : Slice U8)
  | respond (m : ℕ) (b : Slice U8)
abbrev Replies (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Two (face φ κ).Rep fun _ : Call φ κ => Option Bytes
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world87 κ) → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) α
/-- The states under handles. A state after Reveal comes with the session that its request named. -/
structure Kept (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (offered : Dig → Option session.Offer) (committed : Dig → Option session.Committed)
  (revealed : Dig → Option (session.Revealed × Masked.Session ρ (φ.world87 κ))) (flagged : Dig → Option session.Flagged)
/-- A process comes with its party and with the group that the model's Check gives on its recovery data. -/
structure State (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Model.Keys ρ (φ.world87 κ)) (description : Option (Description (G φ κ)))
  (runs : List (Fin ρ.n × Option keygen.KeyGen)) (processes : List (session.Signer × Fin ρ.n × Group (G φ κ)))
  (kept : ℕ → Kept φ κ) (log : Model.Log ρ (φ.world87 κ)) (crashed : Bool)
def slice (b : Bytes) : Result (Slice U8) := alloc.vec.Vec.deref <$> vec b
def handle (b : Slice U8) : Dig := fixed 64 b.val
def State.note (s : State φ κ) (m : ℕ) (k : Kept φ κ) (gid : Dig) (i : Fin ρ.n) (l : List (Note (G φ κ))) : State φ κ :=
  { s with kept := update s.kept m k, log := l.map (gid, i, ·) ++ s.log }
variable (O : Oracles φ κ)
/-- The session that a Reveal request names. -/
def named (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes) :
    Masked.Session ρ (φ.world87 κ) :=
  let mu := value (oracle O) () (digest hf g.pk (format ctx msg)); ⟨S, mu, hs O (.session g.gid mu S (cms ·) sum), cms, sum⟩
/-- The points of the attempts whose bits are set in the reply out to a Sign request with the seeds sd. -/
def answered (g : Group (G φ κ)) (c : Masked.Session ρ (φ.world87 κ)) (sd : Fin ρ.n → Seed) (out : Bytes) : List (ℕ × Bytes) :=
  let pk := value (oracle O) () (Masked.picks g hf c (∑ j ∈ c.S.1, (hs O (.commit g.gid j (sd j))).2))
  (List.finRange ρ.K).filterMap fun k : Fin ρ.K =>
    if (out.getD (k.val / 8) 0).val.testBit (k.val % 8) then (pk k).map (k.val, ·.point) else none
/-- The bytes b are a Sign request of the mode, with the seeds y.1 and, under the option, the wanted attempts y.2. -/
def IsSign (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (y : (Fin ρ.n → Seed) × (Fin ρ.K → Bool)) : Prop :=
  b = signBytes hd S y.1 ++ if Form.mode = .wanted then flagBytes y.2 else []
/-- What the host and the front read from bytes. The parts of a value that its bytes leave free are zero, but without the option of wanted attempts all attempts are wanted. -/
def ReadsReply (i : Fin ρ.n) (n : ℕ) (b : Bytes) (y : Reply (G φ κ)) : Prop :=
  (Fits i n y ∧ replyBytes i y = b) ∧ ∀ e x, y = .three e x → ∀ j ∉ below (G := G φ κ) i, x j = ((0 : B 1568), [])
def ReadsReveal (i : Fin ρ.n) (b : Bytes) (y : Masked.Req ρ (φ.world87 κ)) : Prop :=
  IsReveal i b y ∧ ∀ hd S cms sum ctx msg, y = .reveal hd S cms sum ctx msg → ∀ j ∉ S.1, cms j = 0
def ReadsSign (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (y : (Fin ρ.n → Seed) × (Fin ρ.K → Bool)) : Prop :=
  IsSign hd S b y ∧ (∀ j ∉ S.1, y.1 j = 0) ∧ (Form.mode ≠ .wanted → y.2 = fun _ => true)
variable [X : rime.Ext]
/-- The call that answers a Sign request in the mode, alone or at once with Reveal, and the state that waits for Respond. -/
def signing (x : session.Signer) (z : session.Revealed) (b : Slice U8) : Result (Option (alloc.vec.Vec U8 × Option session.Flagged)) :=
  match Form.mode with
  | .plain => (fun | .Ok out => some (out, none) | .Err _ => none) <$> session.Signer.sign x z b
  | .flags => (fun | .Ok (next, out) => some (out, some next) | .Err _ => none) <$> session.Signer.flag x z b
  | .wanted => (fun | .Ok (out, _) => some (out, none) | .Err _ => none) <$> wanted.Signer.sign_wanted x z b
def pairing (x : session.Signer) (q : session.Pending) (k : Std.Array U8 64#usize) (u : U16) (c e other : Slice U8) :
    Result (Option (alloc.vec.Vec U8 × Option session.Flagged)) :=
  if Form.mode = .flags then (fun | .Ok (next, out) => some (out, some next) | .Err _ => none) <$> pair.Signer.reveal_and_flag x q k u c e other
  else (fun | .Ok out => some (out, none) | .Err _ => none) <$> pair.Signer.reveal_and_sign x q k u c e other
/-- One call on the fresh bytes r and f. -/
def serve (r : Key) (f : Seed) : Call φ κ → State φ κ → Result (Option Bytes × State φ κ)
  | .name p, s => .ok (none, if s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, s.vk j = some (p.keys j) then { s with description := p } else s)
  | .start i, s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else do
      let d ← slice (paramsBytes (wire φ κ) p)
      let y ← keygen.KeyGen.start (arr _ (s.seed i)) d (arr _ r)
      match y with
      | .Ok (a, m) => .ok (bytes m.val, { s with runs := s.runs ++ [(i, some a)] })
      | .Err _ => .ok (none, { s with runs := s.runs ++ [(i, none)] })
  | .deliver m b, s => match s.runs[m]? with
    | some (i, some a) => do
      let y ← keygen.KeyGen.reply a b
      match y with
      | .Ok (.Round a' out) => .ok (bytes out.val, { s with runs := s.runs.set m (i, some a') })
      | .Ok (.Certified out) => .ok (bytes out.val, { s with runs := s.runs.set m (i, none) })
      | .Err _ => .ok (none, { s with runs := s.runs.set m (i, none) })
    | _ => .ok (none, s)
  | .recover i b, s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else do
      let d ← slice (paramsBytes (wire φ κ) p)
      let y ← session.Signer.recover (arr _ (s.seed i)) d b
      match y with
      | .Ok x =>
        ((decode (IsRecord p (bytes b.val))).bind fun y => run O () (check p y)).elim (.fail .panic) fun g =>
          .ok (some [], { s with processes := s.processes ++ [(x, i, g)] })
      | .Err _ => .ok (none, s)
  | .ack i gid, s => if i ∈ κ.C then .ok (none, s) else do
      let c ← slice (ascii "ack")
      let m ← slice gid.bytes
      let y ← describe.identity_sign (arr _ (s.seed i)) c m (arr _ r)
      match y with
      | .Ok out => .ok (bytes out.val, s)
      | .Err _ => .ok (none, s)
  | .offer m, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) => do
      let (o, out) ← session.Signer.offer x (arr _ f)
      let k := s.kept m
      .ok (bytes out.val, s.note m { k with offered := update k.offered (fixed 64 out.val) o } g.gid i [.offer])
  | .commit m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.offered (handle b)).elim (.ok (none, s)) fun o => do
      let k' := { k with offered := update k.offered (handle b) none }
      let y ← session.Signer.commit x o b (arr _ f)
      match y with
      | .Ok (c, o', out) => .ok (bytes out.val, s.note m { k' with
          offered := update k'.offered (fixed 64 (out.val.drop (out.length - 64))) o'
          committed := update k.committed (handle b) c } g.gid i [.offer, .commit])
      | .Err e => .ok (none, s.note m k' g.gid i (if why e = .nobody then [.commit] else []))
  | .reveal m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← session.Signer.read_reveal x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | .Ok q, some (.reveal _ S cms sum ctx msg) => do
        let y ← session.Signer.reveal x q (arr _ g.gid) u c e
        let z := named O g S cms sum ctx msg
        match y with
        | .Ok (next, out) => .ok (bytes out.val, s.note m { k' with revealed := update k.revealed (handle b) (some (next, z)) } g.gid i
            [.bind S z.ssid (format (bytes c.val) (bytes e.val))])
        | .Err _ => .ok (none, s.note m k' g.gid i [])
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | .pair m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← pair.Signer.read_pair x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 48))) with
      | .Ok (q, other), some (.reveal _ S cms sum ctx msg) => do
        let y ← pairing x q (arr _ g.gid) u c e other.deref
        let z := named O g S cms sum ctx msg
        let bound := s.note m { k' with revealed := update k.revealed (handle b) none } g.gid i
          [.bind S z.ssid (format (bytes c.val) (bytes e.val))]
        match y with
        | some (out, next) =>
          let sd : Fin ρ.n → Seed := fun j => if j = i then fixed 48 out.val else fixed 48 other.val
          .ok (bytes out.val, bound.note m { bound.kept m with flagged := update k.flagged (handle b) next } g.gid i
            [.answer z.ssid (answered O g z sd (bytes (out.val.drop 48)))])
        | none => .ok (none, if Approves u c e S ctx msg then bound else s.note m k' g.gid i [])
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | .sign m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.revealed (handle b)).elim (.ok (none, s)) fun (z, c) => do
      let k' := { k with revealed := update k.revealed (handle b) none }
      let y ← signing x z b
      match y with
      | some (out, next) =>
        (decode (ReadsSign (handle b) c.S (bytes b.val))).elim (.fail .panic) fun w =>
          .ok (bytes out.val, s.note m { k' with flagged := update k.flagged (handle b) next } g.gid i
            [.answer c.ssid (answered O g c w.1 (bytes out.val))])
      | none => .ok (none, s.note m k' g.gid i [])
  | .respond m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.flagged (handle b)).elim (.ok (none, s)) fun z => do
      let k' := { k with flagged := update k.flagged (handle b) none }
      let y ← session.Signer.respond_to x z b
      match y with
      | .Ok out => .ok (bytes out.val, s.note m k' g.gid i [])
      | .Err _ => .ok (none, s.note m k' g.gid i [])
omit X in
/-- The value of a call that returns. -/
def returned (r : Result α) : Option α := decode (r = .ok ·)
/-- The identity key of each honest party, if its seed gives one. -/
def identities (seed : Fin ρ.n → Key) : Result (Fin ρ.n → Option (B 2592)) := each ρ.n fun j => if j ∈ κ.C then .ok none else do
  let y ← describe.identity_key (arr _ (seed j))
  match y with | .Ok k => .ok (some (fixed 2592 k.val)) | .Err _ => .ok none
omit X
/-- What the judge reads of the state: the description, the parties of the runs, and the log. -/
def State.judged (s : State φ κ) : Model.State ρ (φ.world87 κ) :=
  ⟨s.seed, s.vk, s.description, s.runs.map (·.1, none), [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, s.log⟩
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Player φ κ (Model.Output ρ (φ.world87 κ) × ℕ))
/-- The chance of a win on the tables g, for an adversary that reports a count of its calls. -/
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => z.2.crashed || value (oracle g.oracles) () (Model.final k least weak z.1 z.2.judged)) true
/-- Its mean from above, over tables that are drawn whole. -/
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least weak A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal
/-- The adversary with a count of its own calls of the hashes. -/
def tallied (A : Player φ κ α) : Player φ κ (α × ℕ) := fun vk => (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0

/-! ## The adversary of the model's game -/
/-- What the front keeps: the description, the party and round of each run, the party of each process, the handles whose
states the code has dropped (at Commit 0, Reveal 1 and Sign 2), the signers of each revealed session, and the
responses that wait for Respond. -/
structure Front (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (description : Option (Description (G φ κ))) (runs : List (Fin ρ.n × ℕ)) (processes : List (Fin ρ.n))
  (dropped : ℕ → ℕ → Dig → Bool) (signers : ℕ → Dig → Option (SignerSet (G φ κ)))
  (held : ℕ → Dig → Option (Fin ρ.K → Option (Vec 7 Fq)))
def Front.mark (s : Front φ κ) (m step : ℕ) (hd : Dig) (b : Bool) : Front φ κ :=
  { s with dropped := update s.dropped m (update (s.dropped m) step (update (s.dropped m step) hd b)) }
/-- What the mode shows of the model's responses z, and the front that holds them for Respond. -/
def shown (want : Fin ρ.K → Bool) (z : Fin ρ.K → Option (Vec 7 Fq)) : Bytes :=
  match Form.mode with | .plain => answerBytes z | .flags => flagBytes fun k => (z k).isSome | .wanted => answerBytes (cut want z)
def Front.hold (s : Front φ κ) (m : ℕ) (hd : Dig) (z : Option (Fin ρ.K → Option (Vec 7 Fq))) : Front φ κ :=
  { s with held := update s.held m (update (s.held m) hd (z.filter fun _ => Form.mode = .flags)) }
abbrev Below (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Model.Move ρ (φ.world87 κ)) (Model.Replies (face φ κ))
def move (y : Model.Move ρ (φ.world87 κ)) : Below φ κ y.Reply := call (Sum.inr y)
/-- The front passes each call of a hash on. It decodes each message and passes it on as two moves at most. -/
def front (vk : Model.Keys ρ (φ.world87 κ)) : (y : (face φ κ).O ⊕ Call φ κ) → Front φ κ → Below φ κ (Replies φ κ y × Front φ κ)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr (.name p), s => (fun _ => (none, if s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
      then { s with description := p } else s)) <$> move (.name p)
  | .inr (.start i), s => (fun e => (e.map messageBytes,
      if s.description.isSome ∧ i ∉ κ.C then { s with runs := s.runs ++ [(i, 1)] } else s)) <$> move (.start i)
  | .inr (.deliver m b), s => (s.runs[m]?).elim (pure (none, s)) fun (i, n) =>
      let y := (decode (ReadsReply i n (bytes b.val))).getD (if n = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => none)
      (fun e => (e.map messageBytes, { s with runs := s.runs.set m (i, n + 1) })) <$> move (.deliver m y)
  | .inr (.recover i b), s => (s.description.bind fun p => decode (IsRecord p (bytes b.val))).elim (pure (none, s)) fun y =>
      (fun e => if e then (some [], { s with processes := s.processes ++ [i] }) else (none, s)) <$> move (.recover i y)
  | .inr (.ack i gid), s => (fun e => (e.map B.bytes, s)) <$> move (.ack i gid)
  | .inr (.pair m b u c e), s =>
      match (s.processes[m]?).bind fun i => (i, ·) <$> decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 48))) with
      | some (i, .reveal hd S cms sum ctx msg) =>
        if Approves u c e S ctx msg ∧ s.dropped m 1 hd = false ∧ ρ.t = 2 ∧ 48 ≤ b.length then
          move (.request m (.reveal hd S cms sum ctx msg)) >>= fun y => y.elim (pure (none, s)) fun own =>
            (fun y => (y.map fun z => own.bytes ++ shown (fun _ => true) z, y.elim s fun z => s.hold m hd z)) <$>
              move (.request m (.sign hd fun j => if j = i then own else fixed 48 (b.val.drop (b.length - 48))))
        else pure (none, s.mark m 1 (handle b) true)
      | _ => pure (none, s.mark m 1 (handle b) true)
  | .inr (.offer m), s => (fun e => (e.map B.bytes, e.elim s (s.mark m 0 · false))) <$> move (.request m .offer)
  | .inr (.commit m b), s => if b.length ≠ 96 ∨ s.dropped m 0 (handle b) then pure (none, s.mark m 0 (handle b) true) else
      (fun e => (e.map commitBytes, e.elim s fun x => (s.mark m 0 x.2.2 false).mark m 1 (handle b) false)) <$>
        move (.request m (.commit (handle b) (fixed 32 (b.val.drop 64))))
  | .inr (.reveal m b u c e), s =>
      match (s.processes[m]?).bind fun i => decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | some (.reveal hd S cms sum ctx msg) =>
        if Approves u c e S ctx msg ∧ s.dropped m 1 hd = false then (fun y => (y.map B.bytes, y.elim s fun _ =>
            { s.mark m 2 hd false with signers := update s.signers m (update (s.signers m) hd S) })) <$>
          move (.request m (.reveal hd S cms sum ctx msg))
        else pure (none, s.mark m 1 (handle b) true)
      | _ => pure (none, s.mark m 1 (handle b) true)
  | .inr (.sign m b), s =>
      match s.dropped m 2 (handle b), (s.signers m (handle b)).bind fun S => decode (ReadsSign (handle b) S (bytes b.val)) with
      | false, some w => (fun e => (e.map (shown w.2), e.elim s fun z => s.hold m (handle b) z)) <$> move (.request m (.sign (handle b) w.1))
      | _, _ => pure (none, s.mark m 2 (handle b) true)
  | .inr (.respond m b), s => pure ((s.held m (handle b)).bind fun z =>
      (decode fun want => bytes b.val = (handle b).bytes ++ flagBytes want ∧ (Finset.univ.filter (want ·)).card ≤ 4).map fun want =>
        responsesBytes (cut want z), s.hold m (handle b) none)
def Front.start : Front φ κ := ⟨none, [], [], fun _ _ _ => false, fun _ _ => none, fun _ _ => none⟩
def toModel (A : Player φ κ α) : Model.Player (face φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) Front.start

/-- An adversary wins against the code with at most the chance with which it wins the model's game behind the front, with
or without a cap on its calls of the hashes. The chances with no cap are equal if each seed gives a key. The front adds
no call of a hash, and at most doubles the messages. What it decodes is unique (Unique).
Under the option of wanted attempts this holds for the weak win, since the code releases fewer attempts than the model. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ k least weak, (Form.mode = .wanted → weak = true) → ∀ A : Player φ κ (Model.Output ρ (φ.world87 κ)),
    chance code k least weak (fun vk => (·, 0) <$> A vk) ≤ Model.chance tests (face φ κ) k least weak (toModel A) ∧
    chance code k least weak (tallied A) ≤ Model.printed tests (face φ κ) k least weak (toModel A) ∧
    ((∀ x, φ.made x) → chance code k least weak (fun vk => (·, 0) <$> A vk) = Model.chance tests (face φ κ) k least weak (toModel A)) ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)
/-- Each string of bytes that the host or the front decodes has one value at most, so a parser computes it. -/
def Unique : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (b : Bytes),
  (∀ i n, Set.Subsingleton {y | ReadsReply (φ := φ) (κ := κ) i n b y}) ∧ (∀ p : Description (G φ κ), Set.Subsingleton {y | IsRecord p b y}) ∧
  (∀ i, Set.Subsingleton {y | ReadsReveal (φ := φ) (κ := κ) i b y}) ∧ (∀ hd S, Set.Subsingleton {y | ReadsSign (φ := φ) (κ := κ) hd S b y}) ∧
  Injective (flagBytes (K := ρ.K))
/-- On a Respond request that decodes, and on a Sign request that decodes for a revealed session that the front has not marked as dropped, the front answers as
the layers of the model's own games do, and then encodes: with accept
bits first as Flags.relay, on the responses that it holds, and at Sign under wanted attempts as Wanted's back. The order for two signers has no clause here. -/
def Follows : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) vk m (b : Slice U8) (s : Front φ κ),
  let held (s : Front φ κ) : Model.Flags.Kept ρ := fun x => s.held x.1 x.2
  let asked (y : Call φ κ) : Model.Flags.Below ρ (φ.world87 κ) (face φ κ).Rep (Option Bytes × Model.Flags.Kept ρ) :=
    ((fun r => (r.1, held r.2)) <$> front vk (.inr y) s).via fun x => call (Sum.inl x)
  (∀ S y, s.dropped m 2 (handle b) = false → s.signers m (handle b) = some S → ReadsSign (handle b) S (bytes b.val) y →
    (Form.mode = .flags → asked (.sign m b) =
      (fun r => (r.1.map flagBytes, r.2)) <$> Model.Flags.relay (.request m (.sign (handle b) y.1)) (held s)) ∧
    (Form.mode = .wanted → Prod.fst <$> front vk (.inr (.sign m b)) s =
      (fun e => (Model.Wanted.Move.back (.request m (.sign (handle b) y.1 y.2)) e).map answerBytes) <$> move (.request m (.sign (handle b) y.1)))) ∧
  ∀ want, bytes b.val = (handle b).bytes ++ flagBytes want → asked (.respond m b) =
    (fun r => (r.1.map responsesBytes, r.2)) <$> Model.Flags.relay (.request m (.respond (handle b) want)) (held s)
/-- A signature that FIPS 204's Verify accepts, within the bounds of the crate mldsa, under the key of a group gives a point to the model's judge. -/
def Judged : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) (g : Group (G φ κ)) (ctx msg sig : Bytes), g.A = O.matrix g.rho →
  Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode msg sig ctx = some (some true) →
  ctx.length < 256 ∧ (value (oracle O) () (pointOf hf g.pk (format ctx msg) sig)).isSome
end Rime.Mldsa87.MaskedForm.Tie
