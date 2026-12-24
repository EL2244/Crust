import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Task
open Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (eMatrix Good)

abbrev Late := Pair × Omega × Moulin.Proof.Quotient
def lateLaw : PMF Late := do pure (← keyLaw, ← unif Omega, ← unif Moulin.Proof.Quotient)
def pkWith (A : Mat) (v : Late) : PK := ⟨rhoOf v.2.1, A, high (reduced (opened A v.1 v.2.2))⟩
def pairTest (same : Bool) (x y : Late) : X Bool := do
  let A ← call (Ora.a (rhoOf x.2.1)); let A' ← call (Ora.a (rhoOf y.2.1)); let o ← call (Ora.h (pkWith A' y).encode)
  pure (decide ((same = false ∧ rhoOf x.2.1 = rhoOf y.2.1) ∨ List.take 64 (pkWith A x).encode = take 64 o))
def pairDraw (same : Bool) : X Bool := .draw lateLaw fun x => .draw lateLaw fun y => pairTest same x (if same then x else y)
def guardTest (ω : Omega) : X Bool := (fun A => decide (∃ cls, ¬ Good cls A)) <$> call (Ora.a (rhoOf ω))
def guardDraw : X Bool := .draw (unif Omega) guardTest

def PairRare : Prop := ∀ same, lazy Ora.law (pairDraw same) (fun _ => none) true ≤ .ofReal (1 / 2 ^ 250)
def GuardRare : Prop := lazy Ora.law guardDraw (fun _ => none) true ≤ .ofReal eMatrix
end MoulinMajority.AllKeys
