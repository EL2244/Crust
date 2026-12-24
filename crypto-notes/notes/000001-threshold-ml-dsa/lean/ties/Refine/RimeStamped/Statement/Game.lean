import Refine.RimeStamped.Statement.Calls
import Refine.Rime87.Statement.Game
/-! # The forgery game of the stamped form, played with the translated calls

This is the game of Refine/Rime87/Statement/Game.lean for suite 10, with whole streams alone and with no count of hash calls in the win. The adversary's
messages are strings of bytes, the host hands a request the state under its first 64 bytes, and the call uses that state
up. A panic, an overflow, a call that does not return, and an answer of Recover, Commit, Bind or Sign to bytes that do not
decode count as a win. The adversary sees that a call refused, and not why.

The log follows the requests and the replies. A Commit that names the party counts also if its draw fails. An approved Sign
that answers counts as a session with the attempts whose bits are set. This holds also where the signer's secret coin ended
the session, which the model does not log, so the chance here may lie below the model's. A second log leaves out the notes
of a Sign that the signer's coin ended. The game reads this coin by the private function stays, which no host can call. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
open Stamped (Batch)
export MaskedForm.Tie (decode slice handle returned)
variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α : Type}

/-! ## Tables and readings -/
abbrev face := Model.both (coding φ κ) true
abbrev Tables := (z : (face φ κ).Z) → (face φ κ).V z
instance (z : (face φ κ).Z) : MeasurableSpace ((face φ κ).V z) := ⊤
variable {φ κ}
/-- The streams of the tables. SHAKE128 is read at the inputs of ExpandA alone. -/
def Tables.oracles (g : Tables φ κ) : Oracles φ κ :=
  ⟨fun y => Whole.stream (g (.inr (.o y))), fun y => if h : ∃ p, spotBytes p = y then Whole.stream (g (.inl h.choose)) else 0⟩
/-- What the host and the front read from bytes. The parts of a value that its bytes leave free are zero. -/
def ReadsReply (i : Fin ρ.n) (n : ℕ) (b : Bytes) (y : Reply (G φ κ)) : Prop :=
  (Fits i n y ∧ replyBytes i y = b) ∧ ∀ e x, y = .three e x → ∀ j ∉ below (G := G φ κ) i, x j = ((0 : B 1568), [])
def ReadsCommit (hd : Dig) (i : Fin ρ.n) (b : Bytes) (y : Key × SignerSet (G φ κ)) : Prop := b = commitRequestBytes hd y.1 y.2 ∧ i ∈ y.2.1
def ReadsBind (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (c : Batch ρ) : Prop := b = hd.bytes ++ listedBytes S c ∧ ∀ j ∉ S.1, c.cms j = 0
def ReadsAsk (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (y : Asked ρ) : Prop := IsAsk S b hd y ∧ ∀ j ∉ S.1, y.sd j = 0

/-! ## The game -/
/-- With a Sign request the adversary names the signer set u, the context c and the message e that the application approves,
and the host gives them to the call under the name of the process's key. So the test of this name always passes here, and no
bound rests on it. An approval for one key that reaches a process of another key is outside the game, and only the claims on
calls say that the code refuses it. -/
inductive Call (φ : Fns) {ρ : Row} (κ : Caps ρ.n)
  | name (p : Description (G φ κ)) | start (i : Fin ρ.n) | deliver (m : ℕ) (b : Slice U8) | recover (i : Fin ρ.n) (b : Slice U8)
  | ack (i : Fin ρ.n) (gid : Dig) | offer (m : ℕ) | commit (m : ℕ) (b : Slice U8) | bind (m : ℕ) (b : Slice U8)
  | sign (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8)
abbrev Replies (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Two (face φ κ).Rep fun _ : Call φ κ => Option Bytes
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world87 κ) → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) α
/-- The states under handles, with the signers and the batch that their requests named. -/
structure Kept (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (offered : Dig → Option session.Offer) (drawn : Dig → Option (once.Drawn × SignerSet (G φ κ)))
  (bound : Dig → Option (once.Bound × SignerSet (G φ κ) × Batch ρ))
/-- A process comes with its party and with the group that the model's Check gives on its recovery data. -/
structure State (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Model.Keys ρ (φ.world87 κ)) (description : Option (Description (G φ κ)))
  (runs : List (Fin ρ.n × Option keygen.KeyGen)) (processes : List (session.Signer × Fin ρ.n × Group (G φ κ)))
  (kept : ℕ → Kept φ κ) (log : Model.Log ρ (φ.world87 κ)) (crashed : Bool) (second : Model.Log ρ (φ.world87 κ))
/-- The notes l go to the log, and the notes l' to the second log. -/
def State.note (s : State φ κ) (m : ℕ) (k : Kept φ κ) (gid : Dig) (i : Fin ρ.n) (l : List (Note (G φ κ))) (l' := l) : State φ κ :=
  { s with kept := update s.kept m k, log := l.map (gid, i, ·) ++ s.log, second := l'.map (gid, i, ·) ++ s.second }
variable (O : Oracles φ κ)
/-- The notes of a Sign request y that was answered by out: the session, and the points of the attempts whose bits are set. -/
def answered (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (c : Batch ρ) (y : Asked ρ) (out : Bytes) : List (Note (G φ κ)) :=
  [.bind S (sessionOf O g S c y) (format (stamped O g S c y) y.msg), .answer (sessionOf O g S c y) ((List.finRange ρ.K).filterMap fun k : Fin ρ.K =>
    if (out.getD (k.val / 8) 0).val.testBit (k.val % 8) then (pickAt O g S c y k).map (k.val, ·.point) else none)]
variable [X : rime.Ext]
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
      let y ← once.Signer.commit_once x o b (arr _ f)
      match y, decode (ReadsCommit (φ := φ) (κ := κ) (handle b) i (bytes b.val)) with
      | .Ok (c, o', out), some w => .ok (bytes out.val, s.note m { k' with
          offered := update k'.offered (fixed 64 (out.val.drop (out.length - 64))) o'
          drawn := update k.drawn (handle b) (some (c, w.2)) } g.gid i [.offer, .commit])
      | .Ok _, none => .fail .panic
      | .Err _, w => .ok (none, s.note m k' g.gid i (w.elim [] fun _ => [.commit]))
  | .bind m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.drawn (handle b)).elim (.ok (none, s)) fun (w, S) => do
      let k' := { k with drawn := update k.drawn (handle b) none }
      let y ← once.Signer.bind x w b
      match y, decode (ReadsBind (handle b) S (bytes b.val)) with
      | .Ok (next, out), some c =>
        .ok (bytes out.val, s.note m { k' with bound := update k.bound (handle b) (some (next, S, c)) } g.gid i [])
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | .sign m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.bound (handle b)).elim (.ok (none, s)) fun (w, S, t) => do
      let k' := { k with bound := update k.bound (handle b) none }
      let y ← once.Signer.ask x w b
      match y, decode (ReadsAsk (handle b) S (bytes b.val)) with
      | .Ok q, some a => do
        let y ← once.Signer.sign_once x q (arr _ g.gid) u c e
        match y with
        | .Ok out => if ¬ Approves u c e S a then .fail .panic else
            .ok (bytes out.val, s.note m k' g.gid i (answered O g S t a (bytes out.val))
              (if returned (once.Signer.stays x q.b.x.tk) = some 0#u8 then [] else answered O g S t a (bytes out.val)))
        | .Err _ => .ok (none, s.note m k' g.gid i [])
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
/-- The identity key of each honest party, if its seed gives one. -/
def identities (seed : Fin ρ.n → Key) : Result (Fin ρ.n → Option (B 2592)) := each ρ.n fun j => if j ∈ κ.C then .ok none else do
  let y ← describe.identity_key (arr _ (seed j))
  match y with | .Ok k => .ok (some (fixed 2592 k.val)) | .Err _ => .ok none
omit X
/-- What the judge reads of the state: the description, the parties of the runs, and the log. -/
def State.judged (s : State φ κ) : Model.State ρ (φ.world87 κ) :=
  ⟨s.seed, s.vk, s.description, s.runs.map (·.1, none), [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, s.log⟩
/-- The same with the second log. -/
def State.unended (s : State φ κ) : Model.State ρ (φ.world87 κ) := { s.judged with log := s.second }
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (pair : Bool)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Player φ κ (Model.Output ρ (φ.world87 κ)))
/-- The chance of a win on the tables g, if the judge reads the state by read, and void is the verdict where an honest seed
gives no key. -/
def winsBy (read : State φ κ → Model.State ρ (φ.world87 κ)) (void : Bool) (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure void else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, []⟩).map
      fun z => z.2.crashed || value (oracle g.oracles) () (Model.final k least pair z.1 (read z.2))) true
/-- The game of the bounds reads the log, and a seed that gives no key ends it with no win. -/
def wins : Tables φ κ → ENNReal := winsBy code k least pair A State.judged false
/-- The mean from above, over tables that are drawn whole. -/
def mean (w : Tables φ κ → ENNReal) : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : w ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal
def chance : ℝ := mean (wins code k least pair A)
/-- The chance in the same game if the judge reads the second log. -/
def chanceUnended (void : Bool) : ℝ := mean (winsBy code k least pair A State.unended void)

/-! ## The adversary of the model's game -/
/-- What the front keeps: the description, the party and round of each run, the party of each process, and the signers
under each handle after Commit and after Bind. -/
structure Front (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (description : Option (Description (G φ κ))) (runs : List (Fin ρ.n × ℕ)) (processes : List (Fin ρ.n))
  (drawn bound : ℕ → Dig → Option (SignerSet (G φ κ)))
abbrev Below (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Model.Move ρ (φ.world87 κ)) (Model.Replies (face φ κ))
def move (y : Model.Move ρ (φ.world87 κ)) : Below φ κ y.Reply := call (Sum.inr y)
/-- A request that the code refuses before the model's step uses the state up. -/
def drop (s : Front φ κ) (m step : ℕ) (b : Slice U8) : Below φ κ (Option Bytes × Front φ κ) := (fun _ => (none, s)) <$> move (.drop m step (handle b))
/-- The front passes each call of a hash on. It decodes each message and passes it on as one move at most. -/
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
  | .inr (.offer m), s => (fun e => (e.map B.bytes, s)) <$> move (.request m .offer)
  | .inr (.commit m b), s => ((s.processes[m]?).bind fun i => decode (ReadsCommit (handle b) i (bytes b.val))).elim (drop s m 0 b) fun w =>
      (fun e => (e.map commitBytes, e.elim s fun _ => { s with drawn := update s.drawn m (update (s.drawn m) (handle b) w.2) })) <$>
        move (.request m (.commit (handle b) w.1 w.2))
  | .inr (.bind m b), s => ((s.drawn m (handle b)).bind fun S => (S, ·) <$> decode (ReadsBind (handle b) S (bytes b.val))).elim (drop s m 1 b) fun w =>
      (fun e => (e.map B.bytes, e.elim s fun _ => { s with bound := update s.bound m (update (s.bound m) (handle b) w.1) })) <$>
        move (.request m (.bind (handle b) w.2.cms w.2.total))
  | .inr (.sign m b u c e), s => ((s.bound m (handle b)).bind fun S =>
      (decode (ReadsAsk (handle b) S (bytes b.val))).filter fun a => Approves u c e S a).elim (drop s m 2 b) fun a =>
      (fun y => (y.map answerBytes, s)) <$> move (.request m (a.req (handle b)))
def Front.start : Front φ κ := ⟨none, [], [], fun _ _ => none, fun _ _ => none⟩
def toModel (A : Player φ κ α) : Model.Player (face φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) Front.start

/-- An adversary wins against the code with at most the chance with which it wins the model's game behind the front. If the
judge reads the second log, the model's chance lies between two chances on the code, which differ only in the verdict where
an honest seed gives no key. No claim bounds the chance of such a seed. The front adds no call of a hash and no message. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ k least pair (A : Player φ κ (Model.Output ρ (φ.world87 κ))),
    chance code k least pair A ≤ Model.chance tests (face φ κ) k least pair (toModel A) ∧
    (chanceUnended code k least pair A false ≤ Model.chance tests (face φ κ) k least pair (toModel A) ∧
      Model.chance tests (face φ κ) k least pair (toModel A) ≤ chanceUnended code k least pair A true) ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) N
/-- Each string of bytes that the host or the front decodes has one value at most. -/
def Unique : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (b : Bytes),
  (∀ i n, Set.Subsingleton {y | ReadsReply (φ := φ) (κ := κ) i n b y}) ∧ (∀ p : Description (G φ κ), Set.Subsingleton {y | IsRecord p b y}) ∧
  ∀ hd i (S : SignerSet (G φ κ)), Set.Subsingleton {y | ReadsCommit (φ := φ) (κ := κ) hd i b y} ∧ Set.Subsingleton {y | ReadsBind hd S b y} ∧
    Set.Subsingleton {y | ReadsAsk hd S b y}
/-- A signature that FIPS 204's Verify accepts under the key of a group, within the bounds of the crate mldsa on its loops,
gives a point to the model's judge. -/
def Judged : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) (g : Group (G φ κ)) (ctx msg sig : Bytes), g.A = O.matrix g.rho →
  Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode msg sig ctx = some (some true) →
  ctx.length < 256 ∧ (value (oracle O) () (pointOf hf g.pk (format ctx msg) sig)).isSome
end Rime.Mldsa87.StampedTie
