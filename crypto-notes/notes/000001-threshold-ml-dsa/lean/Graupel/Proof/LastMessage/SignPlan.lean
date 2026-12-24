import Graupel.Proof.TwoSignPlan
import Graupel.Statement.LastMessage.SignBox
open Common Graupel.Lock Graupel.Proof.Sign
/-! # Graupel: the games of the chain with a last step that reads no list, and its hops -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind
open Classical Finset Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Gains)
variable (C : Caps) (E : Engine)
/-- The game with no table: A is given and K is uniform. -/
def core : Game Given MidReply Output := .on Mid.dist
  (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Sign.Tries.start, ()))
  (hosting C (coring C E) (·.1.pk)) fun o s => (coring C E s.1).forges s.1.1.pk o (blank s.2)
def hard (B : Given → Prog (Call Mid Batch) MidReply Output) : ℝ :=
  advantages (setup C E) ((toLock C E).run (toInner.run B)) + gap (blocks E) ((toBlocks C E).run B ())
/-- The games on fresh blocks. A game is lost unless A meets ok. -/
def tried (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Given InReply Output := .on Inner.dist
  ((fun k => (k.given, k, Sign.Tries.start, fun _ => none)) <$> sample (holders E)) (hosting C (code C E m) (·.pk))
  fun o s => (· && decide (ok s.1.pk.A)) <$> (code C E m s.1).forges s.1.pk o (blank s.2)
def Hop12 : Prop := ∀ C (E : Sign.Engine) B v, Positive v → v.Bounds Sign.Call.isOra B →
  Near ((core C E).chance B) ((tried C E .real).chance (toInner.run B))
    (2 * v.freshX 1 (own C) C.blocks eTau + v.freshX 1 (own C) C.blocks eName)
    (2 * v.freshE 1 (own C) C.blocks eTau + v.freshE 1 (own C) C.blocks eName + gap (blocks E) ((toBlocks C E).run B ()))
def Hop7 : Prop := ∀ C (E : Sign.Engine) B,
  (tried C E .real).chance B ≤ (tried C E .real fun A => Smooth A ∧ Apart A).chance B + (eSmooth + eApart)
def Hop8 : Prop := ∀ C (E : Sign.Engine) B (v : Gains), v.Bounds Sign.Call.isOra B →
  Near ((tried C E .real fun A => Smooth A ∧ Apart A).chance B) ((tried C E .set).chance B)
    (v.freshX 1 (own C) C.tries eCell) (v.freshE 1 (own C) C.tries eCell)
def Hop9 : Prop := ∀ C (E : Sign.Engine) B v, 11 ≤ C.bits → Positive v → v.Bounds Sign.Call.isOra B →
  Near ((tried C E .set).chance B) ((tried C E .ideal).chance B) (2 * v.freshX 1 (own C) C.tries Lock.mass)
    (2 * v.freshE 1 (own C) C.tries Lock.mass + advantages (setup C E) ((toLock C E).run B))
def Hop10 : Prop := ∀ C (E : Sign.Engine) B v, Positive v → v.Bounds Sign.Call.isOra B →
  Near ((tried C E .ideal).chance B) ((tried C E .hidden).chance B) (v.hideX 1 (own C) eSeed) (v.hideE 1 (own C) eSeed)
def Hop13 : Prop := ∀ C (E : Sign.Engine) B, (tried C E .hidden).chance B ≤ phi ^ C.tries * (tried C E .early).chance B + eSmooth
def Hop14 : Prop := ∀ C (E : Sign.Engine) L, Premises C E L → ∀ B,
  (tried C E .early).chance B ≤ L.CG * (tried C E .sim).chance B ^ (1 - 1 / 450 : ℝ) + L.est
def Hop15 : Prop := ∀ C (E : Sign.Engine) L, Premises C E L → ∀ B,
  (tried C E .sim).chance B ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * (plain C E fun A => Stock.key.map (Common.image A)).chance B
end Graupel.Proof.Two.Sign.Blind
