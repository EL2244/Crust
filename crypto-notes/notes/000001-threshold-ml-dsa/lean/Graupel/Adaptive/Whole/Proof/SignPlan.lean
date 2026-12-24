import Graupel.Adaptive.Whole.Statement.Rows
import Graupel.Proof.Release.Plan
import Graupel.Proof.Top.KeyEnd
/-! # Graupel under adaptive corruption: the games with one ideal signer, and their hops -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Lock Graupel.Adaptive Graupel.Proof
open Common (Game Gains Sends)
open Graupel.Proof.Sign (Mode Smooth Premises eSmooth eApart eCell eTau eName gap)
variable (C : Caps) (E : Engine) (rel : Bool)

/-- The game with one ideal signer. -/
def sign : Game (Public E) (Reply C E) Output :=
  .on (Sign.Top.dist E) ((fun r => (r.1, r.2, (.start, ()), .start)) <$> Two.Sign.start E)
    (hosting C (Sign.signing C E) (fun k => real C E (fun z => call (Sum.inl (Sum.inl z))) k.1.D) (·.1.pk))
    fun o s => forges (Sign.signing C E s.1) s.1.1.pk rel o s.2
/-- The game with no table. -/
def core : Game Given (MidReply C) Output := .on Sign.Mid.dist
  (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), (.start, ()), .start))
  (hosting C (Sign.coring C E) (fun k => real C E (fun z => call (Sum.inl z)) k.1.D) (·.1.pk))
  fun o s => forges (Sign.coring C E s.1) s.1.1.pk rel o s.2
/-- The last round with no lock secret: real errors if the lock opens, and uniform centres otherwise. -/
def bare : Last C Sign.Inner.Ans where
  hide τ j sd := call (Sum.inl (Sign.Base.hide τ j sd))
  centres _ h l' := sample (if Opens h l' then Centre.masked (Sign.setup C E) (whole l') 0 else unif _)
/-- The last round with the lock secrets of the holder, or with none. -/
def closer : Bool → Holder → Last C Sign.Inner.Ans | true, _ => bare C E | false, k => real C E call k.D
/-- The games on fresh blocks. The mode m (real or set) chooses the static code, ideal removes the lock secrets, and a
game is lost unless A meets ok. -/
def tried (m : Mode) (ideal : Bool) (ok : Mat → Prop := fun _ => True) : Game Given (InReply C) Output := .on Sign.Inner.dist
  ((fun k => (k.given, k, (.start, fun _ => none), .start)) <$> sample (holders E))
  (hosting C (Sign.code C E m) (closer C E ideal) (·.pk))
  fun o s => (· && decide (ok s.1.pk.A)) <$> forges (Sign.code C E m s.1) s.1.pk rel o s.2
/-- The static game in which a shut lock shows nothing, for the count that rel chooses. -/
def hidden : Game Given Sign.InReply Output := if rel then Release.tried C E .hidden else Two.Sign.tried C E .hidden

/-! ## The hops, for classical callers with n oracle calls -/
/-- The table becomes uniform at the price of the two plain problems. -/
def Rows : Prop := ∀ rel (L : Sign.Constants) (B : Caller), Premises caps engine L →
  (sign caps engine rel).chance B ≤ splitFactor * ((core caps engine rel).chance (tableless B) +
    (advOpening rel B + advCircular rel B + L.eK))
/-- Blocks become fresh. -/
def Hop12 : Prop := ∀ C (E : Engine) rel B (n : ℕ), (∀ i, Law.Calls Call.isOra (B i) n) →
  (core C E rel).chance B ≤ (tried C E rel .real false).chance ((toInner C).run B) +
    ((n + Sign.own C) * C.blocks * (2 * eTau + eName) + gap (Sign.blocks E) ((toBlocks C E rel).run B ()))
/-- The matrix A is good, and the 16 ranked points get new values. -/
def Hop8 : Prop := ∀ C (E : Engine) rel B (n : ℕ), (∀ i, Law.Calls Call.isOra (B i) n) →
  (tried C E rel .real false).chance B ≤ (tried C E rel .set false).chance B + (eSmooth + eApart + (n + Sign.own C) * C.tries * eCell)
/-- The lock hides its centre, for a caller with n calls of any kind. -/
def Hop9 : Prop := ∀ C (E : Engine) rel B (n : ℕ), 11 ≤ C.bits → (∀ i, Law.Calls (fun _ => true) (B i) n) →
  (tried C E rel .set false).chance B ≤ (tried C E rel .set true).chance B +
    (2 * ((128 * n + 6 + C.tries) * C.tries * Lock.mass) + Centre.advantages (Sign.setup C E) ((toLock C E rel).run B))
/-- The symbols of an open lock decode to the string, and those of a shut lock decode to nothing, but for a small chance. -/
def Decodes : Prop := (∀ C τ l' sd, mean (Sign.placed C ((asking τ l').ask sd) 0) (fun y => ind (decoded y ≠ some sd)) ≤ (2 ^ 960)⁻¹) ∧
  mean (unif (Fin 1280 → Symbol)) (fun y => ind (decoded y ≠ none)) ≤ (2 ^ 960)⁻¹
/-- Strings are drawn when they are shown, and a lock that opens is decoded, for a caller with n calls of any kind. -/
def Hop10 : Prop := ∀ C (E : Engine) rel B (n : ℕ), (∀ i, Law.Calls (fun _ => true) (B i) n) →
  (tried C E rel .set true).chance B ≤ (hidden C E rel).chance ((late C E).run B) + (n / 2 ^ 256 + n / 2 ^ 960)
/-- The whole chain, for a caller that makes at most n calls of any kind. The factor on key-only forgery is that of the
static claims: 1 at the opening and 2^1.21 at a release. -/
def Chain : Prop := ∀ rel (B : Caller) (n : ℕ), (∀ i, Law.Calls (fun _ => true) (B i) n) →
  (∀ i, Leaves Key.Hinted (B i)) → n ≤ 2 ^ 256 →
  (sign caps engine rel).chance B ≤ splitFactor * (machinery rel B + 1.25 * (n + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 +
    rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel B))
end Graupel.Falls.Signer
