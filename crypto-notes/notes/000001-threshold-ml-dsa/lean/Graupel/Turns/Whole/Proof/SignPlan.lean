import Graupel.Proof.LastMessage.SignPlan
import Graupel.Turns.Whole.Proof.HideCount
import Graupel.Turns.Whole.Statement.Solvers
/-! # Graupel with tokens: the games below the signer with tokens, and their hops -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Two.Sign (holders Blind.tried Blind.plain)
variable (C : Caps) (E : Two.Sign.Engine)

/-- The game with no table. -/
def core : Game Given MidReply Output := .on Mid.dist
  (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Tries.start, ()))
  (hosting C (coring C E) (·.1.pk)) fun o s => wins (coring C E s.1) s.1.1.pk o s.2
/-- The games on fresh blocks. A game is lost unless A meets ok. -/
def tried (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Given InReply Output := .on Inner.dist
  ((fun k => (k.given, k, Tries.start, fun _ => none)) <$> sample (holders E)) (hosting C (code C E m) (·.pk))
  fun o s => (· && decide (ok s.1.pk.A)) <$> wins (code C E m s.1) s.1.pk o s.2
def hard (B : Given → Prog (Sign.Call Mid Batch) MidReply Output) : ℝ :=
  Lock.advantages (setup C E) ((toLock C E).run (toInner.run B)) + gap (blocks E) ((toBlocks C E).run B ())
/-- A guess at a token, and a wrong reading of the string on an attempt that passed. -/
def eToken : ℝ := 1 / 2 ^ 192 + 1 / 2 ^ 250
/-- Two strings whose masks agree modulo 2 ^ 8. -/
def eMask : ℝ := 1 / 2 ^ 9000
abbrev Caller := Public E → Prog Call (Call.Reply E) Output
/-- The caller on fresh blocks, which returns r if the flag is up. -/
def fresh (r : Output) (B : Caller E) := toInner.run ((toCore E).run ((toTokens E r).run B))

def Carried : Prop := ∀ C (E : Two.Sign.Engine) B,
  (tokens C E LastMessage.valid).chance B ≤ (sign C E).chance ((toTokens E flag).run B) + eMask
def Raised : Prop := ∀ C (E : Two.Sign.Engine) B, 11 ≤ C.bits →
  (tried C E .ideal).chance (fresh E flag B) ≤ (Blind.tried C E .ideal).chance (fresh E none B) + C.tries * eToken
def Through : Prop := ∀ (E : Two.Sign.Engine) r (B : Caller E) (v : Gains) M, v.Bounds Call.isOra B → Sends Call.isOra B M →
  (v.under id (M + 2)).Bounds Sign.Call.isOra ((toTokens E r).run B)
def Hop12 : Prop := ∀ C (E : Two.Sign.Engine) B v, Positive v → v.Bounds Sign.Call.isOra B →
  Near ((core C E).chance B) ((tried C E .real).chance (toInner.run B))
    (2 * v.freshX 1 (own C) C.blocks eTau + v.freshX 1 (own C) C.blocks eName)
    (2 * v.freshE 1 (own C) C.blocks eTau + v.freshE 1 (own C) C.blocks eName + gap (blocks E) ((toBlocks C E).run B ()))
def Hop7 : Prop := ∀ C (E : Two.Sign.Engine) B,
  (tried C E .real).chance B ≤ (tried C E .real fun A => Smooth A ∧ Apart A).chance B + (eSmooth + eApart)
def Hop8 : Prop := ∀ C (E : Two.Sign.Engine) B (v : Gains), v.Bounds Sign.Call.isOra B →
  Near ((tried C E .real fun A => Smooth A ∧ Apart A).chance B) ((tried C E .set).chance B)
    (v.freshX 1 (own C) C.tries eCell) (v.freshE 1 (own C) C.tries eCell)
def Hop9 : Prop := ∀ C (E : Two.Sign.Engine) B v, 11 ≤ C.bits → Positive v → v.Bounds Sign.Call.isOra B →
  Near ((tried C E .set).chance B) ((tried C E .ideal).chance B) (2 * v.freshX 1 (own C) C.tries Lock.mass)
    (2 * v.freshE 1 (own C) C.tries Lock.mass + Lock.advantages (setup C E) ((toLock C E).run B))
variable (L : Constants) (v : Gains)
/-- The terms on oracles, where the caller on fresh blocks asks for one mask at most for each attempt. -/
def xb : ℝ := v.freshX 1 (own C) C.tries eCell + 2 * v.freshX 1 (own C) C.tries Lock.mass +
  (2 * v.freshX 1 (own C) C.blocks eTau + v.freshX 1 (own C) C.blocks eName)
def eb : ℝ := v.freshE 1 (own C) C.tries eCell + 2 * v.freshE 1 (own C) C.tries Lock.mass + (C.tries + C.tries) * eSeed +
  (2 * v.freshE 1 (own C) C.blocks eTau + v.freshE 1 (own C) C.blocks eName) + (2 * eSmooth + eApart)
/-- The bounds on the game with no table and on the game with tokens, where y bounds the simulated game. -/
def inner (B : Caller E) (y : ℝ) : ℝ :=
  eb C v + hard C E ((toCore E).run ((toTokens E flag).run B)) + C.tries * eToken +
    phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)
def ended (c rows : ℝ) (B : Caller E) (y : ℝ) : ℝ := c * (rows + (√(inner C E L v B y) + xb C v) ^ 2) + eMask
/-- The whole chain below the signer with tokens. v bounds the gains of both callers of Graupel's signer. -/
def Lower : Prop := Carried → Raised → ∀ C (E : Two.Sign.Engine) L v (B : Caller E) f rows y, Premises C E L → Positive v →
  (∀ r, v.Bounds Sign.Call.isOra ((toTokens E r).run B)) → Paid (fresh E none B) → 0 ≤ f →
  (sign C E).chance ((toTokens E flag).run B) ≤ f * ((core C E).chance ((toCore E).run ((toTokens E flag).run B)) + rows) →
  (Blind.plain C E fun A => Stock.key.map (Common.image A)).chance (fresh E none B) ≤ y →
  (tokens C E LastMessage.valid).chance B ≤ ended C E L v f rows B y
end Graupel.Proof.Sign.Tokens
