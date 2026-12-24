import Refine.RimeOpen.Statement.Calls
import Refine.RimeOpen.Statement.Keys
import Rime.OpenForm.Model.Game
import Refine.Rime.Statement.Game
/-! # The forgery game of the open form, played with the translated calls

This is the game of Refine/Rime/Statement/Game.lean for suite 9, with the same host, tables and limits. The adversary's
messages are strings of bytes, the host hands a request the state under its first 64 bytes, and the call uses that state
up. A panic, an overflow, a call that does not return, an answer of Recover, Commit, Reveal or Sign to bytes that do not
decode, and a Reveal for another signer set than the approved one count as a win. The adversary sees that a call refused, and not why.

The log follows the requests and the replies, and no reason of a refusal. A Commit that names the party counts also if it
refuses. A Sign whose seeds and signatures pass their checks gives away the points of all live attempts with a pick, as in Open.step,
also if it then refuses. No game takes place if an honest seed gives no identity key, and the game is void once the seed
of an honest session key gives no key, since the model always has one. No claim bounds the chance of these events. -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) {α : Type}

/-! ## Tables and readings -/
abbrev face := Model.both (coding φ κ)
abbrev Tables := (z : (face φ κ).Z) → (face φ κ).V z
instance (z : (face φ κ).Z) : MeasurableSpace ((face φ κ).V z) := ⊤
variable {φ κ}
def Tables.oracles (g : Tables φ κ) : Oracles φ κ :=
  ⟨fun y => Whole.stream (g (.inr (.o y))), fun y => if h : ∃ p, spotBytes p = y then Whole.stream (g (.inl h.choose)) else 0⟩
/-- What a Reveal request holds after the handle. -/
structure Asked (ℓ : Line) where (pick : Key) (cms : Fin ℓ.n → Dig) (padded : Fin ℓ.K → Wrap ℓ.t) (ctx msg : Bytes)
abbrev Asked.req (y : Asked ℓ) (hd : Dig) : Req ℓ (φ.world κ) := .reveal hd y.pick y.cms y.padded y.ctx y.msg
/-- What the host and the front read from bytes. The parts of a value that its bytes leave free are zero. -/
def ReadsReply (i : Fin ℓ.n) (n : ℕ) (b : Bytes) (y : Reply (G φ κ)) : Prop :=
  (Fits i n y ∧ replyBytes i y = b) ∧ ∀ e x, y = .three e x → ∀ j ∉ below (G := G φ κ) i, x j = ((0 : B 1568), [])
def ReadsCommit (hd : Dig) (i : Fin ℓ.n) (b : Bytes) (y : Key × SignerSet (G φ κ)) : Prop := b = commitRequestBytes hd y.1 y.2 ∧ i ∈ y.2.1
def ReadsAsk (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (y : Asked ℓ) : Prop := IsAsk S b (y.req hd) ∧ ∀ j ∉ S.1, y.cms j = 0
def ReadsSign (hd : Dig) (S : SignerSet (G φ κ)) (i : Fin ℓ.n) (b : Bytes) (y : (Fin ℓ.n → Seed) × (Fin ℓ.n → B 4627)) : Prop :=
  b = signRequestBytes hd S i y.1 y.2 ∧ (∀ j ∉ S.1, y.1 j = 0) ∧ ∀ j ∉ S.1.erase i, y.2 j = 0
/-- The seeds and signatures of the order for two signers, from the party's own seed and the other signer's bytes. -/
def paired (i : Fin ℓ.n) (own : Seed) (other : List U8) : (Fin ℓ.n → Seed) × (Fin ℓ.n → B 4627) :=
  (fun j => if j = i then own else fixed 48 other, fun _ => fixed 4627 (other.drop 48))

/-! ## The game -/
/-- With a Reveal request the adversary names the signer set u, the context c and the message e that the application
approves, and the host gives them to the call under the name of the process's key. So the test of this name always passes
here, and no bound rests on it. -/
inductive Call (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n)
  | name (p : Description (G φ κ)) | start (i : Fin ℓ.n) | deliver (m : ℕ) (b : Slice U8) | recover (i : Fin ℓ.n) (b : Slice U8)
  | ack (i : Fin ℓ.n) (gid : Dig) | offer (m : ℕ) | commit (m : ℕ) (b : Slice U8) | reveal (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8)
  | sign (m : ℕ) (b : Slice U8) | pair (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8)
abbrev Replies (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) := Two (face φ κ).Rep fun _ : Call φ κ => Option Bytes
abbrev Player (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) (α : Type) :=
  Outer.Keys ℓ (φ.world κ) → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) α
/-- The states under handles, with the signers and the session that their requests named. -/
structure Kept (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where
  (offered : Dig → Option open.OpenOffer) (committed : Dig → Option (open.OpenCommitted × SignerSet (G φ κ)))
  (revealed : Dig → Option (open.OpenRevealed × SignerSet (G φ κ) × Content ℓ))
/-- A process comes with its party and with the group that the model's Check gives on its recovery data. -/
structure State (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where
  (seed : Fin ℓ.n → Key) (vk : Outer.Keys ℓ (φ.world κ)) (description : Option (Description (G φ κ)))
  (runs : List (Fin ℓ.n × Option keygen.KeyGen)) (processes : List (session.Signer × Fin ℓ.n × Group (G φ κ)))
  (kept : ℕ → Kept φ κ) (log : Outer.Log ℓ (φ.world κ)) (crashed void : Bool)
def State.note (s : State φ κ) (m : ℕ) (k : Kept φ κ) (gid : Dig) (i : Fin ℓ.n) (l : List (Note (G φ κ))) : State φ κ :=
  { s with kept := update s.kept m k, log := l.map (gid, i, ·) ++ s.log }
variable (O : Oracles φ κ)
/-- FIPS 204's hash as the model reads it. -/
def stockHash (y : Bytes) : X (T φ κ) Out := call (Ora.f y)
/-- The session that a Reveal request names. -/
def named (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (y : Asked ℓ) : Content ℓ :=
  let mu := value (oracle O) () (digest stockHash g.pk (format y.ctx y.msg))
  ⟨mu, y.pick, hs O (.ct g.gid mu S y.pick (y.cms ·) y.padded), y.cms, y.padded⟩
/-- What a Sign request to party i gives away: the points of the live attempts, if its seeds and signatures pass. -/
def given (g : Group (G φ κ)) (i : Fin ℓ.n) (S : SignerSet (G φ κ)) (c : Content ℓ) (y : (Fin ℓ.n → Seed) × (Fin ℓ.n → B 4627)) :
    List (Note (G φ κ)) :=
  let o (j : Fin ℓ.n) := hs O (.cm g.gid j S (y.1 j))
  if (∀ j ∈ S.1, (o j).1 = c.cms j) ∧ ∀ j ∈ S.1.erase i, ∃ v ∈ g.vs j,
      φ.verify v (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (y.2 j) = true then
    [.answer c.ct (points c.pick (value (oracle O) () (picks g stockHash c (∑ j ∈ S.1, (o j).2))))] else []
/-- The seed of the session key of a run that starts on the fresh bytes r. -/
def sessionSeed (p : Description (G φ κ)) (seed r : Key) : Key :=
  (hk O (.rootKey (hk O (.dealDraw (hk O (.draw (hk O (.run seed (pid O p) r)) (pid O p) .role)) .root)))).2
variable [X : rime.Ext]
/-- One call on the fresh bytes r and f. -/
def serve (r : Key) (f : Seed) : Call φ κ → State φ κ → Result (Option Bytes × State φ κ)
  | .name p, s => .ok (none, if s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, s.vk j = some (p.keys j) then { s with description := p } else s)
  | .start i, s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else
      if ¬ φ.made (sessionSeed O p (s.seed i) r) then .ok (none, { s with void := true }) else do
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
  | .recover i b, s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else
      let data := decode (IsRecord p (bytes b.val))
      if ∃ z ∈ data.bind fun y => run O () (recover p (s.seed i) i y), ¬ φ.made z.2.ks then .ok (none, { s with void := true }) else do
      let d ← slice (paramsBytes (wire φ κ) p)
      let y ← session.Signer.recover (arr _ (s.seed i)) d b
      match y with
      | .Ok x =>
        (data.bind fun y => run O () (check p y)).elim (.fail .panic) fun g =>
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
      let y ← open.Signer.open_offer x (arr _ f)
      let k := s.kept m
      match y with
      | .Ok (o, out) => .ok (bytes out.val, s.note m { k with offered := update k.offered (fixed 64 out.val) o } g.gid i [.offer])
      | .Err _ => .ok (none, s)
  | .commit m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.offered (handle b)).elim (.ok (none, s)) fun o => do
      let k' := { k with offered := update k.offered (handle b) none }
      let y ← open.Signer.open_commit x o b (arr _ f)
      match y, decode (ReadsCommit (φ := φ) (κ := κ) (handle b) i (bytes b.val)) with
      | .Ok (c, o', out), some w => .ok (bytes out.val, s.note m { k' with
          offered := update k'.offered (fixed 64 (out.val.drop (out.length - 64))) o'
          committed := update k.committed (handle b) (some (c, w.2)) } g.gid i [.offer, .commit])
      | .Ok _, none => .fail .panic
      | .Err _, w => .ok (none, s.note m k' g.gid i (w.elim [] fun _ => [.commit]))
  | .reveal m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun (w, S) => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← open.Signer.read_open_reveal x w b
      match y, decode (ReadsAsk (handle b) S (bytes b.val)) with
      | .Ok q, some a => do
        let y ← open.Signer.open_reveal x q (arr _ g.gid) u c e
        match y with
        | .Ok (next, out) => if u.val ≠ setNo S.1 then .fail .panic else .ok (bytes out.val, s.note m { k' with revealed := update k.revealed (handle b) (some (next, S, named O g S a)) }
            g.gid i [.bind S (named O g S a).ct (format (bytes c.val) (bytes e.val))])
        | .Err _ => .ok (none, s.note m k' g.gid i [])
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | .sign m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.revealed (handle b)).elim (.ok (none, s)) fun (z, S, c) => do
      let k' := { k with revealed := update k.revealed (handle b) none }
      let y ← open.Signer.open_sign x z b
      match y, decode (ReadsSign (handle b) S i (bytes b.val)) with
      | .Ok out, some w => .ok (bytes out.val, s.note m k' g.gid i (given O g i S c w))
      | .Ok _, none => .fail .panic
      | .Err _, w => .ok (none, s.note m k' g.gid i (w.elim [] (given O g i S c)))
  -- The log reads the Reveal inside the call from a call of Reveal alone, whose value nobody is shown.
  | .pair m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun (w, S) => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← open.Signer.read_open_pair x w b
      match y, decode (ReadsAsk (handle b) S ((bytes b.val).take (b.length - 4675))) with
      | .Ok (q, other), some a => do
        let inner ← open.Signer.open_reveal x q (arr _ g.gid) u c e
        let y ← open.Signer.open_reveal_and_sign x q (arr _ g.gid) u c e other.deref
        if (y matches .Ok _) ∧ u.val ≠ setNo S.1 then .fail .panic else
        .ok (match y with | .Ok out => some (bytes out.val) | .Err _ => none, match inner with
          | .Ok (_, own) => s.note m { k' with revealed := update k.revealed (handle b) none } g.gid i
              (given O g i S (named O g S a) (paired i (fixed 48 own.val) other.val) ++
                [.bind S (named O g S a).ct (format (bytes c.val) (bytes e.val))])
          | .Err _ => s.note m k' g.gid i [])
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
omit X
/-- What the judge reads of the state: the description, the parties of the runs, and the log. -/
def State.judged (s : State φ κ) : Outer.State ℓ (φ.world κ) :=
  ⟨s.seed, s.vk, s.description, s.runs.map (·.1, none), [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, s.log⟩
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (win : Win)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => if s.void then .pure (none, s) else (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Player φ κ (Forgery (G φ κ)))
/-- The chance of a win on the tables g. -/
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ℓ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, false⟩).map
      fun z => z.2.crashed || !z.2.void && value (oracle g.oracles) () (Outer.final k least win z.1 z.2.judged)) true
/-- Its mean from above, over tables that are drawn whole. -/
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least win A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal

/-! ## The adversary of the model's game -/
/-- What the front keeps: the description, the party and round of each run, the party of each process, and the signers
under each handle after Commit and after Reveal. -/
structure Front (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) where
  (description : Option (Description (G φ κ))) (runs : List (Fin ℓ.n × ℕ)) (processes : List (Fin ℓ.n))
  (committed revealed : ℕ → Dig → Option (SignerSet (G φ κ)))
abbrev Below (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) := Prog ((face φ κ).O ⊕ Outer.Move ℓ (φ.world κ)) (Outer.Replies (face φ κ))
def move (y : Outer.Move ℓ (φ.world κ)) : Below φ κ y.Reply := call (Sum.inr y)
/-- A request that the code refuses before the model's step uses the state up. -/
def drop (s : Front φ κ) (m step : ℕ) (b : Slice U8) : Below φ κ (Option Bytes × Front φ κ) := (fun _ => (none, s)) <$> move (.drop m step (handle b))
/-- The Reveal request in the bytes b' with its signers, if the application approved it. -/
def approved (s : Front φ κ) (m : ℕ) (hd : Dig) (b' : Bytes) (u : U16) (c e : Slice U8) : Option (SignerSet (G φ κ) × Asked ℓ) :=
  ((s.committed m hd).bind fun S => (S, ·) <$> decode (ReadsAsk hd S b')).filter fun y =>
    u.val = setNo y.1.1 ∧ bytes c.val = y.2.ctx ∧ bytes e.val = y.2.msg
/-- The front passes each call of a hash on. It decodes each message and passes it on as two moves at most. -/
def front (vk : Outer.Keys ℓ (φ.world κ)) : (y : (face φ κ).O ⊕ Call φ κ) → Front φ κ → Below φ κ (Replies φ κ y × Front φ κ)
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
  | .inr (.offer m), s => (fun e => (e.map B.bytes, s)) <$> move (.request m .offer)
  | .inr (.commit m b), s => ((s.processes[m]?).bind fun i => decode (ReadsCommit (handle b) i (bytes b.val))).elim (drop s m 0 b) fun w =>
      (fun e => (e.map commitBytes, e.elim s fun _ => { s with committed := update s.committed m (update (s.committed m) (handle b) w.2) })) <$>
        move (.request m (.commit (handle b) w.1 w.2))
  | .inr (.reveal m b u c e), s => (approved s m (handle b) (bytes b.val) u c e).elim (drop s m 1 b) fun w =>
      (fun y => (y.map revealBytes, y.elim s fun _ => { s with revealed := update s.revealed m (update (s.revealed m) (handle b) w.1) })) <$>
        move (.request m (w.2.req (handle b)))
  | .inr (.sign m b), s => ((s.processes[m]?).bind fun i => (s.revealed m (handle b)).bind fun S =>
      decode (ReadsSign (handle b) S i (bytes b.val))).elim (drop s m 2 b) fun w =>
      (fun y => (y.map signBytes, s)) <$> move (.request m (.sign (handle b) w.1 w.2))
  | .inr (.pair m b u c e), s => ((s.processes[m]?).bind fun i => (i, ·) <$> (approved s m (handle b) ((bytes b.val).take (b.length - 4675))
      u c e).filter fun _ => ℓ.t = 2 ∧ 4675 ≤ b.length).elim (drop s m 1 b) fun w =>
      move (.request m (w.2.2.req (handle b))) >>= fun y => y.elim (pure (none, s)) fun own =>
        let z := paired w.1 own.1 (b.val.drop (b.length - 4675))
        (fun y => (y.map fun r => revealBytes own ++ signBytes r, s)) <$> move (.request m (.sign (handle b) z.1 z.2))
def Front.start : Front φ κ := ⟨none, [], [], fun _ _ => none, fun _ _ => none⟩
def toModel (A : Player φ κ α) : Outer.Player (face φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) Front.start

/-- The two calls of the game that read no description: the identity key of a seed, and the signature on a name of a key. -/
def Acknowledges [rime.Ext] (O : Oracles φ κ) : Prop := ∀ s (gid : Slice U8) fresh (c : Slice U8), gid.length = 64 → bytes c.val = ascii "ack" →
  describe.identity_sign s c gid fresh ⦃ r => Matches r (run O () (signAs (T := T φ κ) (key s) "ack" (fixed 64 gid.val) (key fresh)))
    .nobody fun m y => bytes m.val = B.bytes (n := 4627) y ⦄
def Identifies : Prop := ∀ [rime.Ext] (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ), Computes φ O → Acknowledges O ∧
  ∀ s, describe.identity_key s ⦃ r => let xi := hk O (.identity (key s))
    if φ.made xi then Gives r fun k => bytes k.val = (φ.pub xi).bytes else Refuses r .nobody ⦄
/-- An adversary wins against the code with at most the chance with which it wins the model's game behind the front. The
chances are equal if each seed gives a key. The front adds no call of a hash, and at most doubles the messages. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ k least win (A : Player φ κ (Forgery (G φ κ))),
    chance code k least win A ≤ Outer.chance (face φ κ) k least win (toModel A) ∧
    ((∀ x, φ.made x) → chance code k least win A = Outer.chance (face φ κ) k least win (toModel A)) ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)
/-- Each string of bytes that the host or the front decodes has one value at most, so a parser computes it. -/
def Unique : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (b : Bytes),
  (∀ i n, Set.Subsingleton {y | ReadsReply (φ := φ) (κ := κ) i n b y}) ∧ (∀ p : Description (G φ κ), Set.Subsingleton {y | IsRecord p b y}) ∧
  ∀ hd i (S : SignerSet (G φ κ)), Set.Subsingleton {y | ReadsCommit (φ := φ) (κ := κ) hd i b y} ∧ Set.Subsingleton {y | ReadsAsk hd S b y} ∧
    Set.Subsingleton {y | ReadsSign hd S i b y}
/-- A signature that FIPS 204's Verify accepts under the key of a group gives a point to the model's judge. Verify has the bounds
of the crate mldsa on its loops: 336 candidates for an entry of the matrix, and 256 bytes for the challenge. -/
def Points : Prop := ∀ (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ) (g : Group (G φ κ)) (ctx msg sig : Bytes), g.A = O.matrix g.rho →
  Fips204.verify Fips204.ml65 (xof O) Refine.Mldsa.used g.pk.encode msg sig ctx = some (some true) →
  ctx.length < 256 ∧ (value (oracle O) () (pointOf stockHash g.pk (format ctx msg) sig)).isSome
/-- The judge accepts what the crate accepts: if group takes the bytes b, its last test takes the signature under the group's
key, no party bound this message under the key's name, and the run kept the counts, then b decodes and the weak win holds. -/
def Judged : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ), Computes φ O →
  ∀ (p : Description (G φ κ)) (d b : Slice U8) x pk gid (c e sig : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    group.group d b = .ok (.Ok x) → group.Group.public_key x = .ok pk → group.Group.impl.gid x = .ok gid →
    ext.verify_stock .MlDsa65 pk c e sig = .ok true → ∃ y, IsRecord p (bytes b.val) y ∧
      ∀ k least (s : Outer.State ℓ (φ.world κ)), s.description = some p → Outer.Within k least s →
        (∀ i S ct, (dig gid, i, .bind S ct (format (bytes c.val) (bytes e.val))) ∉ s.log) → value (oracle O) ()
          (Outer.final k least .weak ⟨y, bytes c.val, bytes e.val, bytes sig.val, bytes sig.val⟩ s) = true
end Rime.Tie.OpenTie.Code
