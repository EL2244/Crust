import Refine.Rime.Statement.Standard
/-! # The bounds on forgery, where an approval names its key

In the game of Statement/Game the host hands each approval to the signer under the name of the signer's own key. Here the
adversary also picks the name: an approval is a name a, a signer set, a context and a message, and it goes to any process of
the party, also to one on another key. The host passes a on as the approval gives it, and files the approval under a. An approval
that a signer refuses is not filed, so it excuses no forgery under any key. Verify of FIPS 204 judges the forgery, as in
Statement/Standard. The game still has one description, under which runs of key generation give any number of group keys. Where the
application takes the name from, approvals under other descriptions, and bound sessions are outside. The other limits are those of Statement/Game and Statement/Bound. -/
noncomputable section
namespace Rime.Tie.Named
variable [Form]
open Classical Function MeasureTheory Finset Aeneas Aeneas.Std Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- Each message comes with a name, which Reveal and the request for two signers read. -/
abbrev Sent (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := (face φ κ).O ⊕ Call φ κ × Dig
abbrev Heard (φ : Fns) {ρ : Row} (κ : Caps ρ.n) : Sent φ κ → Type := Two (face φ κ).Rep fun _ => Option Bytes
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world κ) → Prog (Sent φ κ) (Heard φ κ) α
/-- One call, as in Statement/Game, with the name a in place of the name of the process's key. -/
def serve (O : Oracles φ κ) [X : rime.Ext] (r : Key) (f : Seed) : Call φ κ × Dig → State φ κ → Result (Option Bytes × State φ κ)
  | (.reveal m b u c e, a), s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← session.Signer.read_reveal x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | .Ok q, some (.reveal _ S cms sum ctx msg) => do
        let y ← session.Signer.reveal x q (arr _ a) u c e
        let z := named O g S cms sum ctx msg
        match y with
        | .Ok (next, out) => .ok (bytes out.val, s.note m { k' with revealed := update k.revealed (handle b) (some (next, z)) } a i
            [.bind S z.ssid (format (bytes c.val) (bytes e.val))])
        | .Err _ => .ok (none, s.note m k' g.gid i [])
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | (.pair m b u c e, a), s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← pair.Signer.read_pair x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 48))) with
      | .Ok (q, other), some (.reveal _ S cms sum ctx msg) => do
        let y ← pairing x q (arr _ a) u c e other.deref
        let z := named O g S cms sum ctx msg
        let bound := s.note m { k' with revealed := update k.revealed (handle b) none } a i
          [.bind S z.ssid (format (bytes c.val) (bytes e.val))]
        match y with
        | some (out, next) =>
          let sd : Fin ρ.n → Seed := fun j => if j = i then fixed 48 out.val else fixed 48 other.val
          .ok (bytes out.val, bound.note m { bound.kept m with flagged := update k.flagged (handle b) next } g.gid i
            [.answer z.ssid (answered O g z sd (bytes (out.val.drop 48)))])
        | none => .ok (none, if a = g.gid ∧ Approves u c e S ctx msg then bound else s.note m k' g.gid i [])
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | (y, _), s => Tie.serve O r f y s
section
variable (b : Fips204.Bound) (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : Sent φ κ) → State φ κ → PMF (Heard φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Player φ κ (Model.Output ρ (φ.world κ)))
/-- The chance of a win on the tables g, and its mean from above. -/
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => z.2.crashed || decide (Standard.Forged b g.oracles k least weak z.1 z.2.judged)) true
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins b code k least weak A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal
end

/-! ## The adversary of the game with no names -/
/-- What it notes: the description, and the name of the key of each process. -/
structure Noted (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where (description : Option (Description (G φ κ))) (names : List Dig)
abbrev Bare (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ)
def send (y : Call φ κ) : Bare φ κ (Option Bytes) := call (R := Replies φ κ) (.inr y)
/-- One call of SHAKE256, of which it reads 64 bytes. -/
def hashed (y : Bytes) : Bare φ κ Dig := (fun o => (Whole.stream o).cut 0 64) <$> call (R := Replies φ κ) (.inl (.inr y))
/-- The name of the key on the description p and the recovery data y. -/
def keyName (p : Description (G φ κ)) (y : RecoveryData (G φ κ)) : Bare φ κ Dig :=
  hashed (input (wire φ κ) (.description p)) >>= fun pid => hashed (input (wire φ κ) (.publicValues y.publicValues)) >>= fun pub =>
    hashed (input (wire φ κ) (.group pid y.view pub))
/-- An approval under another name becomes an approval of the empty set of signers. -/
def unnamed (l : List Dig) : Call φ κ × Dig → Call φ κ
  | (.reveal m b u c e, a) => .reveal m b (if l[m]? = some a then u else 0#u16) c e
  | (.pair m b u c e, a) => .pair m b (if l[m]? = some a then u else 0#u16) c e
  | (y, _) => y
/-- It passes each call of a hash on, and each message as one message. After a Recover that passes it computes the name of the key. -/
def unname (vk : Model.Keys ρ (φ.world κ)) : (y : Sent φ κ) → Noted φ κ → Bare φ κ (Heard φ κ y × Noted φ κ)
  | .inl o, t => (·, t) <$> call (R := Replies φ κ) (.inl o)
  | .inr (.name p, _), t => (·, if t.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
      then { t with description := p } else t) <$> send (.name p)
  | .inr (.recover i b, _), t => send (.recover i b) >>= fun out =>
      match out, t.description.bind fun p => (p, ·) <$> decode (IsRecord p (bytes b.val)) with
      | some v, some (p, y) => (fun gid => (some v, { t with names := t.names ++ [gid] })) <$> keyName p y
      | _, _ => pure (none, t)
  | .inr y, t => (·, t) <$> send (unnamed t.names y)
def Player.bare (A : Player φ κ α) : Tie.Player φ κ α := fun vk => Prod.fst <$> (A vk).serve (unname vk) ⟨none, []⟩

/-- Names add no term: the chance is that of the adversary with no names, which sends no more messages and makes at most three
more calls of a hash for each message. -/
def Same : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) →
  ∀ A : Player φ κ (Model.Output ρ (φ.world κ)), (∀ b k least weak, chance b code k least weak A = Standard.chance b code k least weak A.bare) ∧
    ∀ qM, Sends Sum.isLeft A qM → Sends Sum.isLeft A.bare qM ∧
      ∀ qH, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → ∀ vk, Law.Calls Sum.isLeft (A.bare vk) (qH + 3 * qM)
/-- The hedged bounds with numbers, for an adversary with qH calls of the hashes and qM messages. -/
def Bounded : Prop := ∀ b : Fips204.Bound, b.ball ≤ 256 → b.ntt ≤ 448 → EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) →
  ∀ (A : Player φ κ _) qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ (qH + 3 * qM) (2 * qM)
    ∀ δ d, GivesUp (φ.world κ) δ →
      chance b code k True weak A ≤ ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world κ) h) weak U i
        (inner (w := wire φ κ) h (toModel A.bare)) ε
        (identityTerms (W := Model.counting (φ.world κ) h) δ d (inner (w := wire φ κ) h (toModel A.bare)) ε (2 * qM)) ∧
      chance b code k False weak A ≤ partyTerms weak U i (direct (w := wire φ κ) (toModel A.bare)) ε
        (identityTerms δ d (direct (w := wire φ κ) (toModel A.bare)) ε (2 * qM))
omit [Form] in
def Claim : Prop := ∀ [Form], Form.bound = false → Same ∧ Bounded
end Rime.Tie.Named
