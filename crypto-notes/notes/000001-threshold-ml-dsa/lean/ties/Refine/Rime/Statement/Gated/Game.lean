import Refine.Rime.Statement.Game
import Refine.Rime.Statement.Gated.Calls
import Rime.BoundSessions.Model.FlagsGame
/-! # Bound sessions: the forgery game, played with the translated calls

The game of Statement/Game on the tables of this option's model. The host also keeps the handles that each Commit request
listed, since they enter the name of the session. An answer of Commit counts as a win too if the bytes do not
decode, or if their set or list lacks the party or its handle. The reasons of Sign depend on the pair keys here, and no bound
covers a host that shows them. -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime Rime.Encoding
open Common hiding fixed
variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α : Type}

abbrev face := BoundSessions.Model.both (coding φ κ)
abbrev Tables := (z : (face φ κ).Z) → (face φ κ).V z
instance (z : (face φ κ).Z) : MeasurableSpace ((face φ κ).V z) := ⊤
abbrev Replies := Two (face φ κ).Rep fun _ : Call φ κ => Option Bytes
abbrev Player (α : Type) := Model.Keys ρ (φ.world κ) → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) α
/-- The state of the plain game, and the handles that the last Commit under each handle listed. -/
abbrev State := Tie.State φ κ × (ℕ → Dig → Fin ρ.n → Dig)
variable {φ κ}
def Tables.oracles (g : Tables φ κ) : Oracles φ κ :=
  ⟨fun y => Whole.stream (g (.inr (.o y))), fun y => if h : ∃ p, spotBytes p = y then Whole.stream (g (.inl h.choose)) else 0⟩
/-- What the host and the front read from bytes. The parts of a value that its bytes leave free are zero. -/
def ReadsReply (i : Fin ρ.n) (n : ℕ) (b : Bytes) (y : Reply φ κ) : Prop :=
  (Fits i n y ∧ replyBytes i y = b) ∧ ∀ e x, y = .three e x → ∀ j ∉ below (G := G φ κ) i, x j = ((0 : B 1568), [])
def ReadsCommit (i : Fin ρ.n) (hd : Dig) (b : Bytes) (y : Key × SignerSet (G φ κ) × (Fin ρ.n → Dig)) : Prop :=
  b = commitRequest hd y.1 y.2.1 y.2.2 ∧ i ∈ y.2.1.1 ∧ y.2.2 i = hd ∧ ∀ j ∉ y.2.1.1, y.2.2 j = 0
def ReadsSign (i : Fin ρ.n) (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (y : (Fin ρ.n → Seed) × (Fin ρ.n → Key)) : Prop :=
  b = signRequest i hd S y.1 y.2 ∧ (∀ j ∉ S.1, y.1 j = 0) ∧ ∀ j ∉ S.1.erase i, y.2 j = 0
variable (O : Oracles φ κ)
/-- The session that a Reveal request names, under the handles of its Commit. -/
def named (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes) (hds : Fin ρ.n → Dig) :
    Masked.Session ρ (φ.world κ) :=
  let mu := value (Tie.oracle O) () (digest hf g.pk (format ctx msg)); ⟨S, mu, hs O (.session g.gid mu S (cms ·) sum (hds ·)), cms, sum⟩
variable [X : rime.Ext]
/-- One call on the fresh bytes r and f. -/
def serve (r : Key) (f : Seed) : Call φ κ → State φ κ → Result (Option Bytes × State φ κ)
  | .commit m b, (s, l) => do
      let y ← Tie.serve O r f (.commit m b) s
      match y.1, (s.processes[m]?).bind fun x => decode (ReadsCommit (φ := φ) (κ := κ) x.2.1 (handle b) (bytes b.val)) with
      | some out, some w => .ok (out, y.2, update l m (update (l m) (handle b) w.2.2))
      | some _, none => .fail .panic
      | none, _ => .ok (none, y.2, l)
  | .reveal m b u c e, (s, l) => (s.processes[m]?).elim (.ok (none, s, l)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s, l)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← session.Signer.read_reveal x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | .Ok q, some (.reveal _ S cms sum ctx msg) => do
        let y ← session.Signer.reveal x q (arr _ g.gid) u c e
        let z := named O g S cms sum ctx msg (l m (handle b))
        match y with
        | .Ok (next, out) => .ok (bytes out.val, s.note m { k' with revealed := update k.revealed (handle b) (some (next, z)) } g.gid i
            [.bind S z.ssid (format (bytes c.val) (bytes e.val))], l)
        | .Err _ => .ok (none, s.note m k' g.gid i [], l)
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [], l)
  | .pair m b u c e, (s, l) => (s.processes[m]?).elim (.ok (none, s, l)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s, l)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← pair.Signer.read_pair x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 128))) with
      | .Ok (q, other), some (.reveal _ S cms sum ctx msg) => do
        let y ← pairing x q (arr _ g.gid) u c e other.deref
        let z := named O g S cms sum ctx msg (l m (handle b))
        let bound := s.note m { k' with revealed := update k.revealed (handle b) none } g.gid i
          [.bind S z.ssid (format (bytes c.val) (bytes e.val))]
        match y with
        | some (out, next) =>
          let sd := (early i (fixed 48 out.val, fun _ => fixed 80 (out.val.drop 48)) ((bytes b.val).drop (b.length - 128))).1
          .ok (bytes out.val, bound.note m { bound.kept m with flagged := update k.flagged (handle b) next } g.gid i
            [.answer z.ssid (answered O g z sd (bytes (out.val.drop 128)))], l)
        | none => .ok (none, if Approves u c e S ctx msg then bound else s.note m k' g.gid i [], l)
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [], l)
  | .sign m b, (s, l) => (s.processes[m]?).elim (.ok (none, s, l)) fun (x, i, g) =>
      let k := s.kept m; (k.revealed (handle b)).elim (.ok (none, s, l)) fun (z, c) => do
      let k' := { k with revealed := update k.revealed (handle b) none }
      let y ← signing x z b
      match y with
      | some (out, next) =>
        (decode (ReadsSign i (handle b) c.S (bytes b.val))).elim (.fail .panic) fun w =>
          .ok (bytes out.val, s.note m { k' with flagged := update k.flagged (handle b) next } g.gid i
            [.answer c.ssid (answered O g c w.1 (bytes out.val))], l)
      | none => .ok (none, s.note m k' g.gid i [], l)
  | y, (s, l) => (fun z => (z.1, z.2, l)) <$> Tie.serve O r f y s
omit X
def judged (s : Tie.State φ κ) : BoundSessions.Model.State ρ (φ.world κ) :=
  ⟨s.seed, s.vk, s.description, s.runs.map (·.1, none), [], fun _ => .empty, s.log⟩
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s.1 with crashed := true }, s.2)) <$> unif _
variable (A : Player φ κ (Model.Output ρ (φ.world κ) × ℕ))
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) (⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩,
      fun _ _ _ => 0)).map fun z => z.2.1.crashed ||
        value (oracle g.oracles) () (BoundSessions.Model.final k least weak z.1 (judged z.2.1))) true
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least weak A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal
def tallied (A : Player φ κ α) : Player φ κ (α × ℕ) := fun vk => (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0

/-! ## The adversary of the model's game -/
abbrev Below (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Prog ((face φ κ).O ⊕ BoundSessions.Model.Move ρ (φ.world κ)) (BoundSessions.Model.Replies (face φ κ))
def move (y : BoundSessions.Model.Move ρ (φ.world κ)) : Below φ κ y.Reply := call (Sum.inr y)
/-- The front of Statement/Game for this option. Where the model refuses a Reveal on another set and keeps its state, the code
has used the state up, so the front marks it. -/
def front (vk : Model.Keys ρ (φ.world κ)) : (y : (face φ κ).O ⊕ Call φ κ) → Front φ κ → Below φ κ (Replies φ κ y × Front φ κ)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr (.name p), s => (fun _ => (none, if s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
      then { s with description := p } else s)) <$> move (.name p)
  | .inr (.start i), s => (fun e => (e.map messageBytes,
      if s.description.isSome ∧ i ∉ κ.C then { s with runs := s.runs ++ [(i, 1)] } else s)) <$> move (.start i)
  | .inr (.deliver m b), s => (s.runs[m]?).elim (pure (none, s)) fun (i, n) =>
      let y := (decode (ReadsReply i n (bytes b.val))).getD (if n = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => [])
      (fun e => (e.map messageBytes, { s with runs := s.runs.set m (i, n + 1) })) <$> move (.deliver m y)
  | .inr (.recover i b), s => (s.description.bind fun p => decode (IsRecord p (bytes b.val))).elim (pure (none, s)) fun y =>
      (fun e => if e then (some [], { s with processes := s.processes ++ [i] }) else (none, s)) <$> move (.recover i y)
  | .inr (.ack i gid), s => (fun e => (e.map B.bytes, s)) <$> move (.ack i gid)
  | .inr (.pair m b u c e), s =>
      match (s.processes[m]?).bind fun i => (i, ·) <$> decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 128))) with
      | some (i, .reveal hd S cms sum ctx msg) =>
        if Approves u c e S ctx msg ∧ s.dropped m 1 hd = false ∧ ρ.t = 2 ∧ 128 ≤ b.length then
          move (.request m (.reveal hd S cms sum ctx msg)) >>= fun y => y.elim (pure (none, s.mark m 1 hd true)) fun w =>
            let x := early i w ((bytes b.val).drop (b.length - 128))
            (fun y => (y.map fun z => valueBytes i S w ++ shown (fun _ => true) z, y.elim s fun z => s.hold m hd z)) <$>
              move (.request m (.sign hd x.1 x.2))
        else pure (none, s.mark m 1 (handle b) true)
      | _ => pure (none, s.mark m 1 (handle b) true)
  | .inr (.offer m), s => (fun e => (e.map B.bytes, e.elim s (s.mark m 0 · false))) <$> move (.request m .offer)
  | .inr (.commit m b), s =>
      match s.dropped m 0 (handle b), (s.processes[m]?).bind fun i => decode (ReadsCommit (φ := φ) (κ := κ) i (handle b) (bytes b.val)) with
      | false, some w => (fun e => (e.map commitBytes, e.elim s fun x => (s.mark m 0 x.2.2 false).mark m 1 (handle b) false)) <$>
          move (.request m (.commit (handle b) w.1 w.2.1 w.2.2))
      | _, _ => pure (none, s.mark m 0 (handle b) true)
  | .inr (.reveal m b u c e), s =>
      match (s.processes[m]?).bind fun i => (i, ·) <$> decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | some (i, .reveal hd S cms sum ctx msg) =>
        if Approves u c e S ctx msg ∧ s.dropped m 1 hd = false then (fun y => (y.map (valueBytes i S), y.elim (s.mark m 1 hd true) fun _ =>
            { s.mark m 2 hd false with signers := update s.signers m (update (s.signers m) hd S) })) <$>
          move (.request m (.reveal hd S cms sum ctx msg))
        else pure (none, s.mark m 1 (handle b) true)
      | _ => pure (none, s.mark m 1 (handle b) true)
  | .inr (.sign m b), s =>
      match s.dropped m 2 (handle b), (s.processes[m]?).bind fun i => (s.signers m (handle b)).bind fun S =>
        decode (ReadsSign i (handle b) S (bytes b.val)) with
      | false, some w => (fun e => (e.map (shown fun _ => true), e.elim s fun z => s.hold m (handle b) z)) <$>
          move (.request m (.sign (handle b) w.1 w.2))
      | _, _ => pure (none, s.mark m 2 (handle b) true)
  | .inr (.respond m b), s => pure ((s.held m (handle b)).bind fun z =>
      (decode fun want => bytes b.val = (handle b).bytes ++ flagBytes want ∧ (Finset.univ.filter (want ·)).card ≤ 4).map fun want =>
        responsesBytes (cut want z), s.hold m (handle b) none)
def toModel (A : Player φ κ α) : BoundSessions.Model.Player (face φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) Front.start

/-- Carries of Statement/Game, for the model with bound sessions. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ k least weak (A : Player φ κ (Model.Output ρ (φ.world κ))),
    chance code k least weak (fun vk => (·, 0) <$> A vk) ≤ BoundSessions.Model.chance tests (face φ κ) k least weak (toModel A) ∧
    chance code k least weak (tallied A) ≤ BoundSessions.Model.printed tests (face φ κ) k least weak (toModel A) ∧
    ((∀ x, φ.made x) → chance code k least weak (fun vk => (·, 0) <$> A vk) =
      BoundSessions.Model.chance tests (face φ κ) k least weak (toModel A)) ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)
/-- The strings of bytes whose form this game adds have one value at most. Unique of Statement/Game covers the others. -/
def Unique : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (b : Bytes) i,
  (∀ n, Set.Subsingleton {y | ReadsReply (φ := φ) (κ := κ) i n b y}) ∧ (∀ hd, Set.Subsingleton {y | ReadsCommit (φ := φ) (κ := κ) i hd b y}) ∧
  ∀ hd S, Set.Subsingleton {y | ReadsSign (φ := φ) (κ := κ) i hd S b y}
/-- With accept bits first, the front answers a Sign or Respond request that decodes as the model's Flags.relay does, and then
encodes. The order for two signers is no move of that layer, and has no clause here. -/
def Follows : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) vk m (b : Slice U8) (s : Front φ κ),
  let held (s : Front φ κ) : BoundSessions.Model.Flags.Kept ρ := fun x => s.held x.1 x.2
  let asked (y : Call φ κ) : BoundSessions.Model.Flags.Below ρ (φ.world κ) (face φ κ).Rep (Option Bytes × BoundSessions.Model.Flags.Kept ρ) :=
    ((fun r => (r.1, held r.2)) <$> front vk (.inr y) s).via fun x => call (Sum.inl x)
  (∀ i S y, Form.mode = .flags → s.dropped m 2 (handle b) = false → s.processes[m]? = some i → s.signers m (handle b) = some S →
    ReadsSign i (handle b) S (bytes b.val) y → asked (.sign m b) = (fun r => (r.1.map flagBytes, r.2)) <$>
      BoundSessions.Model.Flags.relay (.request m (.sign (handle b) y.1 y.2)) (held s)) ∧
  ∀ want, bytes b.val = (handle b).bytes ++ flagBytes want → asked (.respond m b) =
    (fun r => (r.1.map responsesBytes, r.2)) <$> BoundSessions.Model.Flags.relay (.request m (.answer (handle b) want)) (held s)
end Rime.Tie.Gated
