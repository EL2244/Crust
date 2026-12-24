import Refine.Rime.Statement.Coordinator
import Rime.BoundSessions.Model.Game
/-! # Bound sessions: the model at fixed functions, its messages as bytes, and reasons

The model of this option (Rime/BoundSessions/Model) is a copy of Rime's model with locks in round 4 of key generation and
with tags and gates in sessions. This file evaluates it as Statement/World does, and adds what differs in
Statement/Bytes, Blame and Coordinator. -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
open Classical Common Rime.Encoding
variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α δ : Type}

abbrev T := BoundSessions.Model.signer ρ (φ.world κ)
abbrev coding : BoundSessions.Whole.Coding (T φ κ) := BoundSessions.Whole.codeMasked (wire φ κ)
abbrev Run := BoundSessions.Run (G φ κ)
abbrev Reply := BoundSessions.Reply (G φ κ)
abbrev Req := BoundSessions.Masked.Req ρ (φ.world κ)
abbrev Session := BoundSessions.Masked.Session ρ (φ.world κ)
abbrev Store := BoundSessions.Model.Store ρ (φ.world κ)
/-- What Commit keeps: its values, the signer set and the handles of the members. -/
abbrev Stamped := Masked.Values ρ × SignerSet (G φ κ) × (Fin ρ.n → Dig)
variable {φ κ} (O : Oracles φ κ)
def oracle : (z : BoundSessions.Ora (T φ κ)) → z.Ans
  | .a rho => O.matrix rho
  | z => (coding φ κ).reading (O.shake256 ((coding φ κ).code z)) z
abbrev hk (x : BoundSessions.Point (G φ κ)) : x.Ans := oracle O (.h x)
abbrev hs (x : BoundSessions.Masked.Point ρ (φ.world κ)) : x.Ans := oracle O (.s x)
def run (v : δ) (y : BoundSessions.Y (T φ κ) α) : Option α := value (oracle O) v y.run
def holding (a : Held (G φ κ)) : BoundSessions.Held (G φ κ) := ⟨a.toShare, a.rootKey, a.pairKeys⟩
/-- The model's step on a request, with what the process keeps under its handles. -/
def step (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (y : Req φ κ) (st : Store φ κ) :=
  value (oracle O) v ((BoundSessions.Model.session g a.toShare y st).via ((holding a).answer (T := T φ κ)))
/-- Check, Recover and the signatures of identity keys are those of the plain model. -/
def Same : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) p s i r c m rnd,
  run O () (BoundSessions.check p r) = Tie.run O () (check p r) ∧
  run O () (BoundSessions.recover p s i r) = (Tie.run O () (recover p s i r)).map (fun z => (z.1, holding z.2)) ∧
  run O () (BoundSessions.Model.identitySign s c m rnd) = Tie.run O () (Model.identitySign s c m rnd)
/-- So is FIPS 204's hash, which the judge of a forgery reads. -/
def Hashes : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) y, oracle O (.f y) = Tie.oracle O (.f y)

/-! ## Key generation -/
def strings (l : List Seed) : Bytes := l.flatMap B.bytes
def messageBytes : _root_.Rime.BoundSessions.Model.Message ρ (φ.world κ) → Bytes
  | .one e => Tie.messageBytes (φ := φ) (κ := κ) (.one e)
  | .two e => Tie.messageBytes (φ := φ) (κ := κ) (.two e)
  | .three e l => Tie.messageBytes (φ := φ) (κ := κ) (.three e l)
  | .four l => strings l
  | .certification _ _ s => certBytes s
/-- The reply with the openings of round 4 read through the listed locks. -/
def plain : Reply φ κ → Rime.Reply (G φ κ)
  | .one e => .one e | .two e => .two e | .three e x => .three e x | .four e => .four (BoundSessions.openingOf e)
def replyBytes (i : Party (G φ κ)) : Reply φ κ → Bytes
  | .four e => (parties _).flatMap fun j => strings (e j)
  | y => Tie.replyBytes i (plain y)
def Fits (i : Party (G φ κ)) (k : ℕ) : Reply φ κ → Prop
  | .four e => k = 4 ∧ ∀ j, (e j).length = BoundSessions.fourLength j
  | y => Tie.Fits i k (plain y)
def roundOf : Run φ κ → ℕ | .one .. => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4
def IsReply (i : Party (G φ κ)) (a : Run φ κ) (b : Bytes) (y : Reply φ κ) : Prop := Fits i (roundOf a) y ∧ replyBytes i y = b
/-- The reasons are those of the plain rounds. In round 4 a false lock leaves its dealer's opening closed, and names nobody. -/
def roundBlame (p : Description (G φ κ)) (i : Party (G φ κ)) : Run φ κ → Reply φ κ → Why
  | .one r rs mine, y => Tie.roundBlame O p i (.one r rs mine) (plain y)
  | .two r rs vw₁ e₁ mine, y => Tie.roundBlame O p i (.two r rs vw₁ e₁ mine) (plain y)
  | .three r rs vw₁ vw₂ e₁ rho sid up mine, y => Tie.roundBlame O p i (.three r rs vw₁ vw₂ e₁ rho sid (fun j => (up j).1) mine) (plain y)
  | .four r rs vw₂ vw₃ rho sid e₃ ps got mine, .four e => if e i ≠ mine then .coordinator else
    Tie.roundBlame O p i (.four r rs vw₂ vw₃ rho sid e₃ ps got (BoundSessions.openingOf e i)) (plain (.four e))
  | .four .., _ => .coordinator
/-- The coordinator's checks on the entries of round 4, and its next board. A false lock names nobody here too. -/
def closeFour (vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) (e : Party (G φ κ) → List Seed) :
    Except Why (Board φ κ) :=
  (fourthBlame O vw₂ e₃ (BoundSessions.openingOf e)).elim
    (.ok (.five (hk O (.view vw₃ 4 ((parties _).map fun j => hk O (.entry (.ofFour (e j)))) []))
      (published O vw₂ e₃ (BoundSessions.openingOf e) rho sid))) .error

/-! ## Sessions -/
/-- The co-signers of party i. -/
def beside (i : Fin ρ.n) (S : SignerSet (G φ κ)) : List (Fin ρ.n) := listOf (S.1.erase i)
def commitRequest (hd : Dig) (salt : Key) (S : SignerSet (G φ κ)) (hds : Fin ρ.n → Dig) : Bytes :=
  hd.bytes ++ salt.bytes ++ le16 (setNo S.1) ++ members S.1 (hds ·)
/-- The Reveal value of party i: the gated seed, then a tag and a gate for each co-signer. -/
def valueBytes (i : Fin ρ.n) (S : SignerSet (G φ κ)) (w : Seed × (Fin ρ.n → B 80)) : Bytes :=
  w.1.bytes ++ (beside i S).flatMap fun j => (w.2 j).bytes
def signRequest (i : Fin ρ.n) (hd : Dig) (S : SignerSet (G φ κ)) (sd : Fin ρ.n → Seed) (tags : Fin ρ.n → Key) : Bytes :=
  signBytes hd S sd ++ (beside i S).flatMap fun j => (tags j).bytes
/-- The seed of member j from the Reveal values w of all members, and the tags that they give to j. -/
def cleared (S : SignerSet (G φ κ)) (w : Fin ρ.n → Seed × (Fin ρ.n → B 80)) (j : Fin ρ.n) : Seed :=
  BoundSessions.Masked.gated (w j).1 fun l => if l ∈ S.1.erase j then (w l).2 j else 0
def tagsFor (w : Fin ρ.n → Seed × (Fin ρ.n → B 80)) (j l : Fin ρ.n) : Key := ((w l).2 j).take 32
def bare (c : Session φ κ) : Masked.Session ρ (φ.world κ) := ⟨c.S, c.mu, c.ssid, c.commits, c.sum⟩
/-- Why Sign refuses: a seed that does not open or a false tag, which name nobody, then the lack of a pick. -/
def signBlame (gid : Dig) (a : Held (G φ κ)) (c : Session φ κ) (sd : Fin ρ.n → Seed) (tags : Fin ρ.n → Key) : Why :=
  if ∃ j ∈ c.S.1, (hs O (.commit gid j (sd j))).1 ≠ c.commits j then .nobody else
    (unnamed (φ := φ) (κ := κ) (beside a.i c.S) fun j =>
      tags j ≠ (φ.F (a.pairKeys j) 4 (number (G := G φ κ) j) c.ssid).cut 0 32).getD .refused
end Rime.Tie.Gated
