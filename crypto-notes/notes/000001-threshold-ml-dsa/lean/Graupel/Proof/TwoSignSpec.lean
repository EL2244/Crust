import Graupel.Proof.SignSpec
import Graupel.Statement.Reductions.SignLock
open Graupel.Lock Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Batch Call Caller Caps Constants Few Given Mid MidReply Output Positive Premises Public Reply Shaped Small Top blocks coring eb gap hosting phi setup toKey toSis xb)
export Graupel (GeneratorSeed)
export Graupel.Reductions (toCore toInner)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Game Layer Gains Nothing Closed Sends odds onBelow)
open Graupel (RealPair chance)
variable {Q S : Type} (C : Caps) (E : Engine)

def core : Game Given MidReply Output := .on Sign.Mid.dist
  (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Sign.Tries.start, ()))
  (hosting C (coring C E) (·.1.pk)) fun o s => (coring C E s.1).forges s.1.1.pk o s.2
section
variable (B : Given → Prog (Call Mid Batch) MidReply Output)
def hard : ℝ := advantages (setup C E) ((toLock C E).run (toInner.run B)) + gap (blocks E) ((toBlocks C E).run B ())
end

def Profiles : Prop := ∀ C (E : Sign.Engine), let o {Z β : Type} := @Sign.Call.isOra Z β; let no {Q : Type} (_ : Q) := false
  (Shaped (toCore E) o o id (max · 1) (fun _ => True) 0 ∧ (toCore E).Steps o (onBelow (!o ·)) (fun _ => True) 1) ∧
  (Shaped toInner o o id (max · 1) (fun _ => True) 0 ∧ toInner.Steps o (onBelow (!o ·)) (fun _ => True) 1) ∧
  (Shaped (toSub C E) o no (·.1.1) (fun _ => 1) (fun _ => True) 35 ∧ ∀ B, Sends no ((toSub C E).run B) 1) ∧
  (Shaped (toCirc C E) o no (·.1.1) (fun _ => 1) (fun _ => True) 35 ∧ ∀ B, Sends no ((toCirc C E).run B) 1) ∧
  (Shaped (toBlocks C E) o no (·.2.2) (fun _ => 1) (Few C) 35 ∧ ∀ B, Sends no ((toBlocks C E).run B) C.blocks) ∧
  (Shaped (toLock C E) o Call.isOracle (·.2.2) id (Small C) 6 ∧
    (toLock C E).Steps o (onBelow (!Call.isOracle ·)) (fun _ => True) 1 ∧
    ∀ x y, Law.Calls (fun _ => true) ((setup C E).select x y) 16) ∧
  Shaped (toKey C E) o no (·.2.2) (fun _ => 1) (Small C) 18 ∧
  Shaped (toSis C E) o (fun _ => true) (·.2.2) (max · 1) (Small C) 18
end Graupel.Proof.Two.Sign
