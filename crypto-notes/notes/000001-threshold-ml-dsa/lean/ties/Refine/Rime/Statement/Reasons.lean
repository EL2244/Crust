import Refine.Rime.Statement.Adaptive
import Rime.Reasons.Statement
import Rime.Reasons.Statement.Formulas
import Rime.Reasons.Statement.AdaptiveClaims
/-! # The games on the code, where a call that refuses says why

These are the games of Statement/Game and Statement/Adaptive, with the same calls, states, logs and wins. Each reply has a
second part, which holds the reason if the code ran and refused. The front takes a reason from the model's game with reasons
(Rime/Reasons/Model), less the names that the code does not give, where it passes a message on, and else from public values, which it decodes as Unique says. So for the
calls of the game, in the suites of World and with no bound sessions, these bounds of Rime.withReasons hold at twice the messages, at a host that shows
the value of Abort: Numbers and NumbersNamedRnd, the static bound at all counts up to 2^256 runs for the party with the fewest runs, and the
adaptive sum over guesses. Limits, beside those of Statement/Bound and Statement/Adaptive:
* All other calls are not in the games. Among them are those that a claim fixes by Stops alone, and the first calls of the
  clear and shaped forms, which repeat Recover's reason on an honest seed. The time to refuse is not shown.
* A host that shows more than Abort, such as the check that failed, has no bound here. NumbersShown, NumbersForRules and
  AnyReason are not carried, and neither are the counted win and the bounds with the identity scheme as code.
* Suite 2 and wanted attempts go to the masked game with reasons. No clause compares heed with the model's own games with
  reasons for them.
* The host runs neither Signer::hedged nor unless_stuck. The refusal of unless_stuck follows from the reply that it holds
  back, which the host of the game shows, and no clause says so.
* The unit ε is kept, but all solvers make under 2^23 (Q_m + 1) more calls of the hashes to compute the reasons (Adds), which
  is 2^87 at Q_m = 2^64, and 2^115 at Q_m = 2^92, where the model counts 2^93 moves. The adaptive side adds a count of this kind twice.
* The limits on quantum solvers in Rime/Reasons/Statement.lean (Solvers) and Rime/Reasons/Statement/Streams.lean hold here: no
  clause joins the second cut that a program with one call a slot needs, and the adaptive rows have no form with one call a slot.
* Same fixes the model's formulas up to the names that the code does not give, so their order is the model's own.
* No claim says that a named party cheated. -/
noncomputable section
namespace Rime.Tie.Told
variable [Form]
open Classical Function MeasureTheory Finset Aeneas Aeneas.Std Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## The reason of a call -/
def fault : Res α → Option Why | .Ok _ => none | .Err e => some (why e)
/-- The reason for which the code refuses a call at the state s. It runs the code that serve runs, on the same values. -/
def reason [rime.Ext] (r : Key) (f : Seed) : Call φ κ → State φ κ → Result (Option Why)
  | .name _, _ | .offer _, _ => .ok none
  | .start i, s => s.description.elim (.ok none) fun p => if i ∈ κ.C then .ok none else do
      let d ← slice (paramsBytes (wire φ κ) p)
      fault <$> keygen.KeyGen.start (arr _ (s.seed i)) d (arr _ r)
  | .deliver m b, s => match s.runs[m]? with | some (_, some a) => fault <$> keygen.KeyGen.reply a b | _ => .ok none
  | .recover i b, s => s.description.elim (.ok none) fun p => if i ∈ κ.C then .ok none else do
      let d ← slice (paramsBytes (wire φ κ) p)
      fault <$> session.Signer.recover (arr _ (s.seed i)) d b
  | .ack i gid, s => if i ∈ κ.C then .ok none else do
      let c ← slice (ascii "ack")
      let m ← slice gid.bytes
      fault <$> describe.identity_sign (arr _ (s.seed i)) c m (arr _ r)
  | .commit m b, s => (s.processes[m]?).elim (.ok none) fun x => ((s.kept m).offered (handle b)).elim (.ok none) fun o =>
      fault <$> session.Signer.commit x.1 o b (arr _ f)
  | .reveal m b u c e, s => (s.processes[m]?).elim (.ok none) fun x => ((s.kept m).committed (handle b)).elim (.ok none) fun w => do
      let y ← session.Signer.read_reveal x.1 w b
      match y with | .Ok q => fault <$> session.Signer.reveal x.1 q (arr _ x.2.2.gid) u c e | .Err a => .ok (why a)
  | .pair m b u c e, s => (s.processes[m]?).elim (.ok none) fun x => ((s.kept m).committed (handle b)).elim (.ok none) fun w => do
      let y ← pair.Signer.read_pair x.1 w b
      match y with
      | .Ok q =>
        if Form.mode = .flags then fault <$> pair.Signer.reveal_and_flag x.1 q.1 (arr _ x.2.2.gid) u c e q.2.deref
        else fault <$> pair.Signer.reveal_and_sign x.1 q.1 (arr _ x.2.2.gid) u c e q.2.deref
      | .Err a => .ok (why a)
  | .sign m b, s => (s.processes[m]?).elim (.ok none) fun x => ((s.kept m).revealed (handle b)).elim (.ok none) fun z =>
      match Form.mode with
      | .plain => fault <$> session.Signer.sign x.1 z.1 b
      | .flags => fault <$> session.Signer.flag x.1 z.1 b
      | .wanted => fault <$> wanted.Signer.sign_wanted x.1 z.1 b
  | .respond m b, s => (s.processes[m]?).elim (.ok none) fun x => ((s.kept m).flagged (handle b)).elim (.ok none) fun z =>
      fault <$> session.Signer.respond_to x.1 z b

/-! ## What the front adds -/
/-- The model names more parties than the code, which gives the reason w, if there is one, in place of a name. -/
def ofModel (w : Option Why) : Reasons.Why → Why
  | .malformed => .malformed | .coordinator => .coordinator | .party j => w.getD (.party j) | .nobody => .nobody | .refused => .refused
  | .keyCheck => .keyCheck
/-- A name stays at reply 2, where it rests on a signed entry. -/
def atReply (k : ℕ) : Option Why := if k = 2 then none else some .nobody
def unname (s : Front φ κ) : Call φ κ → Option Why
  | .deliver m _ => (s.runs[m]?).bind (atReply ·.2) | .pair .. | .sign .. => some .coordinator | _ => some .nobody
/-- The handles under which the model's processes keep an offer, a commitment with its digest, or a revealed state. -/
structure Seen where (offered : ℕ → Dig → Bool) (commits : ℕ → Dig → Option Dig) (revealed : ℕ → Dig → Bool)
def put {β : Type} (f : ℕ → Dig → β) (m : ℕ) (hd : Dig) (x : β) : ℕ → Dig → β := update f m (update (f m) hd x)
/-- The handles after a move with the reply r and the reason w. -/
def Seen.after (t : Seen) : (y : Model.Move ρ (φ.world κ)) → y.Reply → Option Reasons.Why → Seen
  | .request m .offer, r, _ => r.elim t fun hd => { t with offered := put t.offered m hd true }
  | .request m (.commit hd _), r, w => r.elim (if w.isSome then { t with offered := put t.offered m hd false } else t) fun x =>
      { t with offered := put (put t.offered m hd false) m x.2.2 true, commits := put t.commits m hd x.1 }
  | .request m (.reveal hd ..), r, w => if r.isSome then { t with commits := put t.commits m hd none, revealed := put t.revealed m hd true }
      else if w = some .coordinator then { t with commits := put t.commits m hd none } else t
  | .request m (.sign hd _), r, w => if r.isSome ∨ w.isSome then { t with revealed := put t.revealed m hd false } else t
  | _, _, _ => t
/-- Why a Reveal request with the bytes b stops before the model, at a state with the digest cm. -/
def unread (s : Front φ κ) (m : ℕ) (b : Bytes) (cm : Dig) : Why :=
  match (s.processes[m]?).bind fun i => (i, ·) <$> decode (ReadsReveal (φ := φ) (κ := κ) i b) with
  | some (i, .reveal _ _ cms ..) => if cms i = cm then .refused else .coordinator
  | _ => .malformed
/-- The reason for a call that the front answers alone. There is none if the code keeps no state under the handle. -/
def alone (s : Front φ κ) (t : Seen) : Call φ κ → Option Why
  | .recover i b => s.description.bind fun p => if i ∈ κ.C then none else some (if headBytes p <+: bytes b.val then .malformed else .refused)
  | .commit m b => if t.offered m (handle b) ∧ s.dropped m 0 (handle b) = false then
      some (if b.length = 98 + 64 * ρ.t then .refused else .malformed) else none
  | .reveal m b .. => ((t.commits m (handle b)).filter fun _ => !s.dropped m 1 (handle b)).map (unread s m (bytes b.val))
  | .pair m b .. => ((t.commits m (handle b)).filter fun _ => !s.dropped m 1 (handle b)).map fun cm =>
      if ρ.t ≠ 2 ∨ b.length < 48 then .malformed else unread s m ((bytes b.val).take (b.length - 48)) cm
  | .sign m b => if t.revealed m (handle b) ∧ s.dropped m 2 (handle b) = false then some .malformed else none
  | .respond m b => (s.held m (handle b)).bind fun _ => (decode fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want).elim
      (some .malformed) fun want => if 4 < (univ.filter (want ·)).card then some .refused else none
  | _ => none
section
variable {Q : Type} {R : Q → Type} (ask : (x : (face φ κ).O ⊕ Model.Move ρ (φ.world κ)) → Prog Q R (Reasons.Replies (face φ κ) (Option Reasons.Why) x))
/-- It passes a move on by ask, and keeps the handles and the reason of the last move. -/
def listen : (x : (face φ κ).O ⊕ Model.Move ρ (φ.world κ)) → Seen × Option (Option Reasons.Why) →
    Prog Q R (Model.Replies (face φ κ) x × Seen × Option (Option Reasons.Why))
  | .inl o, t => (·, t) <$> ask (.inl o)
  | .inr y, t => (fun r : Reasons.Told _ y => (r.1, t.1.after y r.1 r.2, some r.2)) <$> ask (.inr y)
/-- The front of Statement/Game on one call, with the reason. -/
def heed (vk : Model.Keys ρ (φ.world κ)) (y : Call φ κ) (s : Front φ κ × Seen) : Prog Q R ((Option Bytes × Option Why) × Front φ κ × Seen) :=
  (fun r => ((r.1.1, r.2.2.elim (alone s.1 s.2 y) (·.map (ofModel (unname s.1 y)))), r.1.2, r.2.1)) <$> (Tie.front vk (.inr y) s.1).serve (listen ask) (s.2, none)
end
def start : Front φ κ × Seen := (Front.start, ⟨fun _ _ => false, fun _ _ => none, fun _ _ => false⟩)
/-- The mean from above of a chance on tables that are drawn whole. -/
def mean (wins : Tables φ κ → ENNReal) : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal

/-! ## Static corruption -/
abbrev Replies (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Two (face φ κ).Rep fun _ : Call φ κ => Option Bytes × Option Why
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world κ) → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) α
section
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (do
      let z ← serve (X := code g) g.oracles τ.1 τ.2 y s
      let w ← @reason _ _ _ _ (code g) τ.1 τ.2 y s
      .ok ((z.1, w), z.2))).getD ((none, none), { s with crashed := true })) <$> unif _
def wins (A : Player φ κ (Model.Output ρ (φ.world κ))) (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => z.2.crashed || value (oracle g.oracles) () (Model.final k least weak (z.1, 0) z.2.judged)) true
def chance (A : Player φ κ (Model.Output ρ (φ.world κ))) : ℝ := mean (wins code k least weak A)
end
def front (vk : Model.Keys ρ (φ.world κ)) : (y : (face φ κ).O ⊕ Call φ κ) → Front φ κ × Seen →
    Prog _ (Reasons.Replies (face φ κ) (Option Reasons.Why)) (Replies φ κ y × Front φ κ × Seen)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr y, s => heed call vk y s
def toModel (A : Player φ κ α) : Reasons.Player (face φ κ) (Option Reasons.Why) α := fun vk => Prod.fst <$> (A vk).serve (front vk) start
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world κ)) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Model.Output ρ (φ.world κ))
def Foe.lifted (F : Foe φ κ) : Reasons.QuantumAdversary (face φ κ) (Option Reasons.Why) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) start⟩
/-- An adversary that sees reasons wins against the code with at most its chance in the model's game with reasons, behind the
front (under wanted attempts for the weak win alone). The chances are equal if each seed gives a key. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ k least weak, (Form.mode = .wanted → weak = true) → ∀ A,
    let x := Reasons.forgeChance (wire φ κ) k least weak (toModel A)
    chance code k least weak A ≤ x ∧ ((∀ s, φ.made s) → chance code k least weak A = x)
/-- The host finds an honest party or a state for the call, so code that can refuse runs. -/
def Finds : Call φ κ → State φ κ → Prop
  | .name _, _ | .offer _, _ => False
  | .start i, s | .recover i _, s => s.description.isSome ∧ i ∉ κ.C
  | .ack i _, _ => i ∉ κ.C
  | .deliver m _, s => ∃ i a, s.runs[m]? = some (i, some a)
  | .commit m b, s => (s.processes[m]?).isSome ∧ ((s.kept m).offered (handle b)).isSome
  | .reveal m b .., s | .pair m b .., s => (s.processes[m]?).isSome ∧ ((s.kept m).committed (handle b)).isSome
  | .sign m b, s => (s.processes[m]?).isSome ∧ ((s.kept m).revealed (handle b)).isSome
  | .respond m b, s => (s.processes[m]?).isSome ∧ ((s.kept m).flagged (handle b)).isSome
/-- Where serve returns, reason returns too, and it gives a reason exactly where code ran and gave no reply. -/
def Agrees : Prop := ∀ [rime.Ext] (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) r f y s z, serve O r f y s = .ok z →
  ∃ w, reason r f y s = .ok w ∧ (w.isSome ↔ z.1 = none ∧ Finds y s)
/-- At states that the claims on calls link to the model's, the reason of a refused reply, Recover or Sign is that of
Statement/Blame. No premise asks that all seeds give a key. -/
def Blames : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (O : Oracles φ κ), Computes φ O →
  ∀ p (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p → ∃ R : Links φ κ, Keys O p d R ∧
    (∀ x g a st, R.signer x g a → Signs O R x g a st) ∧ ∀ (s : State φ κ) r f m (b : Slice U8),
    (∀ i sd a a' y, R.run i sd a a' → s.runs[m]? = some (i, some a) → IsReply i a' (bytes b.val) y →
      run O () (Model.round tests p sd i a' y) = none → reason r f (.deliver m b) s = .ok (roundBlame O p i a' y)) ∧
    (∀ i y, s.description = some p → i ∉ κ.C → Lists O p i (s.seed i) → IsRecord p (bytes b.val) y →
      run O () (recover p (s.seed i) i y) = none → reason r f (.recover i b) s = .ok (recoverBlame O p (s.seed i) i y)) ∧
    ∀ x g a st c z y, x ∈ s.processes[m]? → c ∈ (s.kept m).revealed (handle b) → R.signer x.1 g a → R.revealed g a c.1 (handle b) z →
      st.revealed (handle b) = some z → IsSign (handle b) z.2.S (bytes b.val) y → (step O g a () (.sign (handle b) y.1) st).1 = none →
      reason r f (.sign m b) s = .ok (signBlame O g.gid z.2 y.1)
/-- The adversary of Statement/Game, which reads the first part of each reply. -/
def forget (A : Tie.Player φ κ α) : Player φ κ α := fun vk => (A vk).via fun | .inl o => call (Sum.inl o) | .inr y => Prod.fst <$> call (Sum.inr y)
/-- An adversary of Statement/Game, which reads the first part of each reply alone, keeps its chance. -/
def Forgets : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext) k least weak A,
  chance code k least weak (forget A) = forges code k least weak A
/-- The formulas of Rime.Reasons, less these names, are the reasons of Statement/Blame, which the claims on calls fix. -/
def Same : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ),
  (∀ p i a y, ofModel (atReply (roundOf a)) (Reasons.Formulas.round (oracle O) p i a y) = roundBlame O p i a y) ∧
  (∀ p s i r, ofModel (some .nobody) (Reasons.Formulas.recover (oracle O) p s i r) = recoverBlame O p s i r) ∧
  ∀ gid i c sd, ofModel (some .coordinator) (Reasons.Formulas.sign (oracle O) gid i c sd) = signBlame O gid c sd
/-- The front adds no call of a hash, at most doubles the messages, keeps every bound on gains and lifts quantum adversaries
with the same counts. The game answers a call of a hash from one cell of the tables and keeps its state. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α), (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)) ∧ ∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    (∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h) ∧
    ∀ N, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft (fun i => (F.tree i).skel) N → Sends Sum.isLeft (fun i => (F.lifted.tree i).skel) (2 * N)
/-- The two bounds with numbers, where id gives the terms for the identity keys. -/
def Under (code : Tables φ κ → rime.Ext) (U : PieceSet (G φ κ)) (i : Fin ρ.n) (k : Model.Counts) (weak : Bool)
    (A : Player φ κ (Model.Output ρ (φ.world κ))) (ε : ℝ) (id : ∀ h, Inner ρ (Model.counting (φ.world κ) h) → ℝ)
    (id' : Inner ρ (φ.world κ) → ℝ) : Prop :=
  chance code k True weak A ≤ ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world κ) h) weak U i
    (Reasons.innerAt (w := wire φ κ) h (toModel A)) ε (id h (Reasons.innerAt (w := wire φ κ) h (toModel A))) ∧
  chance code k False weak A ≤ partyTerms weak U i (Reasons.direct (w := wire φ κ) (toModel A)) ε (id' (Reasons.direct (w := wire φ κ) (toModel A)))
/-- The bounds with numbers of Rime.Reasons hold for the code, at twice the messages (under wanted attempts for the weak win). -/
def Bounded : Prop := EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH (2 * qM)
    (∀ δ d, GivesUp (φ.world κ) δ → Under code U i k weak A ε (fun h B => identityTerms (W := Model.counting (φ.world κ) h) δ d B ε (2 * qM))
      fun B => identityTerms δ d B ε (2 * qM)) ∧
    Under code U i k weak A ε (fun h => namedRndTerms (W := Model.counting (φ.world κ) h)) namedRndTerms
/-- So do its bounds at all counts up to 2^256 runs, for either notion of forgery of the identity keys: at gains that bound the adversary, at the
gains of qH classical calls, and against quantum adversaries. There the right side stands at the lifted adversary with its
branches of chance 0 cut at the cap on messages, which is the one that Reasons.Solvers lifts. -/
def Exact : Prop := EachGame fun φ _ κ code U i k weak => ∀ m : Reasons.Notion (φ.world κ).identity, m.Ok → ∀ y : Bound.Choice, y.Ok →
  ∀ qM, (∀ A (v : Gains), Sends Sum.isLeft A qM →
    (Rime.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ ∃ qH, v = .counted qH ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) qH) →
    chance code k True weak A ≤ Reasons.onFewest (w := wire φ κ) m U i y weak (toModel A) v (2 * qM)) ∧
  ∀ (F : Foe φ κ) out q d h, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow qM →
    chance code k True weak F.shadow ≤ Reasons.onFewest (w := wire φ κ) m U i y weak
      (Reasons.stopped F.lifted Sum.isLeft out (2 * qM)).shadow (.quantum q d h) (2 * qM)
/-- The calls that the solvers add below the front to compute reasons. -/
def Adds : Prop := ∀ ρ ∈ served, ∀ (W : World ρ.n) qM, Reasons.own W 30 (2 * qM) < 2 ^ 23 * (qM + 1)

/-! ## Adaptive corruption -/
namespace Seizing
open Adaptive (Act party)
abbrev Reply : Act φ κ → Type | .call _ => Option Bytes × Option Why | .corrupt _ => Key × List Bytes
abbrev Replies (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Two (face φ κ).Rep (Reply (φ := φ) (κ := κ))
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world κ) → Prog ((face φ κ).O ⊕ Act φ κ) (Replies φ κ) α
section
variable (code : Tables φ κ → rime.Ext) (c : ℕ) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Act φ κ) → Adaptive.State φ κ → PMF (Replies φ κ y × Adaptive.State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr (.corrupt i), (s, B) => .pure ((s.seed i, B.past i), s, { B with bad := insert i B.bad })
  | .inr (.call y), (s, B) => (fun τ : Key × Seed => (returned (do
      let z ← @Adaptive.serve _ _ _ _ (code g) g.oracles τ.1 τ.2 y (s, B)
      let w ← if ∃ j ∈ party (s.runs.map (·.1)) (s.processes.map (·.2.1)) y, j ∈ B.bad then .ok none else @reason _ _ _ _ (code g) τ.1 τ.2 y s
      .ok ((z.1, w), z.2))).getD ((none, none), { s with crashed := true }, B)) <$> unif _
def wins (A : Player φ κ (Model.Output ρ (φ.world κ))) (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j, vk j = none then .pure false else
    (lawWith (host code g) (A vk) (⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩,
      ⟨∅, fun _ => []⟩)).map fun z =>
        z.2.1.crashed || value (oracle g.oracles) () (Model.Adaptive.final c k least weak z.1 (z.2.1.judged, z.2.2))) true
def chance (A : Player φ κ (Model.Output ρ (φ.world κ))) : ℝ := mean (wins code c k least weak A)
end
abbrev Below (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Prog ((face φ κ).O ⊕ Model.Adaptive.Act ρ (φ.world κ)) (Reasons.Adaptive.Replies (face φ κ))
def act (y : Model.Adaptive.Act ρ (φ.world κ)) : Below φ κ (Reasons.Adaptive.Told y) := call (Sum.inr y)
def raise : (x : (face φ κ).O ⊕ Model.Move ρ (φ.world κ)) → Below φ κ (Reasons.Replies (face φ κ) (Option Reasons.Why) x)
  | .inl o => call (Sum.inl o) | .inr y => act (.move y)
def front (vk : Model.Keys ρ (φ.world κ)) : (y : (face φ κ).O ⊕ Act φ κ) → (Front φ κ × Seen) × Finset (Fin ρ.n) →
    Below φ κ (Replies φ κ y × (Front φ κ × Seen) × Finset (Fin ρ.n))
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr (.corrupt i), (s, D) => (fun z => ((z.1.seed, z.1.coins), s, insert i D)) <$> act (.corrupt i)
  | .inr (.call (.name p)), (s, D) => (fun _ => ((none, none), (if s.1.description = none ∧ Names p ∧ ∀ j ∉ D, vk j = some (p.keys j)
      then { s.1 with description := p } else s.1, s.2), D)) <$> act (.move (.name p))
  | .inr (.call y), (s, D) => if ∃ j ∈ party (s.1.runs.map (·.1)) s.1.processes y, j ∈ D then pure ((none, none), s, D) else
      (fun z => (z.1, z.2, D)) <$> heed raise vk y s
def toModel (A : Player φ κ α) : Reasons.Adaptive.Player (face φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) (start, ∅)
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world κ)) ((face φ κ).O ⊕ Act φ κ) (Replies φ κ) (Model.Output ρ (φ.world κ))
def Foe.lifted (F : Foe φ κ) : Reasons.Adaptive.QuantumAdversary (face φ κ) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) (start, ∅)⟩
def forget (A : Adaptive.Player φ κ α) : Player φ κ α := fun vk => (A vk).via fun
  | .inl o => call (Sum.inl o) | .inr (.call y) => Prod.fst <$> call (Sum.inr (Act.call y)) | .inr (.corrupt i) => call (Sum.inr (Act.corrupt i))
/-- Forgets, Carries and Lifts as above, for this game. -/
def Forgets : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext) c k least weak A,
  chance code c k least weak (forget A) = Adaptive.chance code c k least weak A
def Carries : Prop := Adaptive.EachGame fun φ _ κ code weak => ∀ c k least A,
  let x := Reasons.Adaptive.chance (face φ κ) tests c k least weak (toModel A)
  chance code c k least weak A ≤ x ∧ ((∀ s, φ.made s) → chance code c k least weak A = x)
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α), (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)) ∧ ∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    (∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h) ∧
    ∀ N, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft (fun i => (F.tree i).skel) N → Sends Sum.isLeft (fun i => (F.lifted.tree i).skel) (2 * N)
/-- The adaptive bounds of Rime.Reasons at c = T hold for the code, for either notion of forgery of the identity keys. The
right side reads B, which is the adversary behind the front, or in the quantum case the cut adversary as in Exact. -/
def Bounded : Prop := Adaptive.EachGame fun φ ρ κ code weak => ∀ (m : Reasons.Notion (φ.world κ).identity) (k : Model.Counts) least
  (y : Bound.Choice) (v : Gains) N A B (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.world κ) cs))) (i : Model.Adaptive.Guess ρ → Fin ρ.n),
  m.Ok → y.Ok → k.Under (φ.world κ) → (∀ cs ∈ Model.Adaptive.pairs (φ.world κ) ρ.t least weak, Bound.Fit (U cs) (i cs)) → Sends Sum.isLeft A N →
  (B = toModel A ∧ (Rime.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ ∃ q, v = .counted q ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) q) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ) (out : _), v = .quantum q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h ∧
      B = (Reasons.stopped F.lifted Sum.isLeft out (2 * N)).shadow) →
  let V := Reasons.Adaptive.cutStreams (wire φ κ)
  chance code ρ.t k least weak A ≤ ∑ cs ∈ Model.Adaptive.pairs (φ.world κ) ρ.t least weak,
    V.side m cs (U cs) (i cs) y weak (V.reduce tests cs B) (v.under id (V.own (2 * N))) (2 * N)
end Seizing
/-- All claims of this file. -/
def Claim : Prop := Carries ∧ Agrees ∧ Blames ∧ Forgets ∧ Same ∧ Lifts ∧ Bounded ∧ Exact ∧ Adds ∧ Seizing.Forgets ∧ Seizing.Carries ∧
  Seizing.Lifts ∧ Seizing.Bounded
end Rime.Tie.Told
