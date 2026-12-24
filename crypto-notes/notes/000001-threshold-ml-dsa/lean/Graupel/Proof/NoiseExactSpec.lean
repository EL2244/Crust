import Graupel.Statement.Circuit.Program
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Mldsa.LawG.VG Common
open Graupel.Proof.Two.Actual (engine setup Host KeptAll)
open Graupel.Proof.Two.Up.Held (Rosters)

def Computed : Prop := ∀ C : Short, C.Fits → ∀ K (Z : Rejection.Band K) dS, Computes Z dS (program C) outputs

def Chosen : Prop := ∃ C : Short, C.Fits

end Graupel.Proof.Noise.Slots
