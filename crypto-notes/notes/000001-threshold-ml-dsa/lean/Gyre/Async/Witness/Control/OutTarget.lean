import Gyre.Async.Witness.Control.BaseOut
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

open Gyre.Async.ControlBase

def committeeFour : Committee ℕ := ⟨[0, 1, 2, 4], 1, 3⟩

def blankThree (σ : St) : Out ℕ Z := (madeOut σ g3).getD ⟨g3, ⟨committee1, none, [], []⟩⟩

def toFour (σ : St) : Sd := ⟨⟨0, .reshare, committeeFour, 6, 1, lives⟩, (blankThree σ).chain⟩

def keygenThree : List (St → List Ac) :=
  [fun _ => starts [0, 1, 2] ++ joins g3 [0, 1, 2]] ++ toFix g3 [0, 1, 2] [1, 2, 3] ++ opens g3 .coms [0, 1, 2] ++
  showing (fun _ => g3) committee1

def ackedFour : List (St → List Ac) := [fun σ => joins (toFour σ) [0, 1, 2]] ++ dealing toFour ++ giving toFour 3

def acksFour (σ : St) : Acks Z := acksOf σ (toFour σ) ++ [(4, 0, [(0, 0)])]

def fixedFour : List (St → List Ac) :=
  deciding toFour .fix (fun σ => .fix (toFour σ) (acksFour σ)) ++
  opening toFour .coms ++ opening toFour .rho ++ opening toFour .pub ++ showing toFour committee1

def reshareFour : List (St → List Ac) := ackedFour ++ fixedFour

theorem outputsTrue_needs_targetKey : one3.Fails (Faults.only .fixSessionKeys) (one3.OutputsTrue Faults.none) :=
  fails (ps := keygenThree ++ reshareFour) (t := fun σ => badReadB one3 σ 4) (by decide +kernel)
    fun _ h => not_outputsTrue (par_bitsOk _) h

end Wit

end Gyre.Async
