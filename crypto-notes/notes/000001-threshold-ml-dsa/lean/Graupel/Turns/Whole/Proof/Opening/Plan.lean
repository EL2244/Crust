import Graupel.Turns.Whole.Proof.TopPlan
import Graupel.Turns.Whole.Statement.Opening.Claim
/-! # Graupel with tokens, the count at the opening: the games and the hops -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens.Listed
open Classical Finset Function Common
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Two.Sign (holders)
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

def Carried : Prop := ∀ C (E : Two.Sign.Engine) B,
  (tokens C E Up.Held.forging).chance B ≤ (sign C E).chance ((toTokens E flag).run B) + eMask
def Raised : Prop := ∀ C (E : Two.Sign.Engine) B, 11 ≤ C.bits →
  (tried C E .ideal).chance (fresh E flag B) ≤ (Two.Sign.tried C E .ideal).chance (fresh E none B) + C.tries * eToken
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
/-- The bounds on the game with no table and on the game with tokens, where y bounds the simulated game. -/
def inner (B : Caller E) (y : ℝ) : ℝ :=
  eb C v + hard C E ((toCore E).run ((toTokens E flag).run B)) + C.tries * eToken +
    phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)
def ended (c rows : ℝ) (B : Caller E) (y : ℝ) : ℝ := c * (rows + (√(inner C E L v B y) + xb C v) ^ 2) + eMask
/-- The whole chain below the signer with tokens. v bounds the gains of both callers of Graupel's signer. -/
def Lower : Prop := Carried → Raised → ∀ C (E : Two.Sign.Engine) L v (B : Caller E) f rows y, Premises C E L → Positive v →
  (∀ r, v.Bounds Sign.Call.isOra ((toTokens E r).run B)) → Paid (fresh E none B) → 0 ≤ f →
  (sign C E).chance ((toTokens E flag).run B) ≤ f * ((core C E).chance ((toCore E).run ((toTokens E flag).run B)) + rows) →
  (plain C E fun A => Stock.key.map (Common.image A)).chance (fresh E none B) ≤ y →
  (tokens C E Up.Held.forging).chance B ≤ ended C E L v f rows B y
end Graupel.Proof.Sign.Tokens.Listed

namespace Graupel.Turns.Whole.Opening
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two.Whole.Wide
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- The game with fresh coins, lost at a collision of the hash. If strict holds, it is also lost if the forged message
has the μ of another message that a command named. -/
def ideal (strict : Bool) : Game (Given E) (Moves F Z) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> opening F Z C fun z => ora (.inl z))
    (hosting F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
      (step Z s r x).serve (listing F C ora freshly s.secrets) u)
    fun f g => do
      let b ← (fun b => decide b) <$> (goal F Z f g.1).via ora
      let μ (m : Bytes) := digest (fun x => ora (.inl (.H x))) g.1.log.pub.pk m
      let own ← μ f.msg
      let others ← ((named F Z g.1.log).filter (· ≠ f.msg)).mapM μ
      pure (b && decide (Apart F g.2 ∧ (strict → own ∉ others)))
/-- The game on single attempts, won by a valid signature on a message whose μ is not listed. -/
abbrev wideGame := Tokens.game (rosters E Z C) (links F Z C) caps 0 (fun a _ _ => a) Up.Held.forging

/-- The PRF, collisions of the hash, and repeated strings. -/
def Outer : Prop := Always fun _ F Z C A =>
  chance F Z (goal F Z) C A ≤ outer F Z C A + 1 / 2 ^ 257 + (ideal F Z C false).chance A
/-- Two messages with one μ. -/
def Mus : Prop := Always fun _ F Z C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F Z C false).chance A ≤ (ideal F Z C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- The simulation, if no approver is allowed. The game below is lost if the dealer's zero rows or lock rows have long
errors. -/
def Mirrors : Prop := Always fun _ F Z C A => Z.approvers = false →
  (ideal F Z C true).chance A ≤ (wideGame F Z C).chance ((toWide F Z C).run A) + 2 ^ (-1248 : ℝ)
/-- The adversary's limits pass through toWide. -/
def Through : Prop := Always fun _ F Z C A => ∀ (v : Gains) x e (M : ℕ), v.Bounds Move.isOracle A →
  Commit.Parts Move.isOracle A x e → Sends Move.isOracle A M → Sign.Positive v → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  Tokens.Limits caps ((toWide F Z C).run A) (v.under (max · 1) (2 ^ 15 * (M + 2)))
    (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (113 * (M + 2))
end Graupel.Turns.Whole.Opening
