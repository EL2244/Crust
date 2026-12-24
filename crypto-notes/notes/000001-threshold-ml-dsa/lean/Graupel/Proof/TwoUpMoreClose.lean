import Graupel.Proof.TwoUpSumLaw
namespace Graupel.Proof.Two.Up
export Graupel (Party)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign (Top Fine raised)
open Graupel.Proof.Two.Sign (Engine)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {P : Finset Party}

section
variable {sh sh' : Party → S.Share} {j : Party} (h : sh j = sh' j)
include h
theorem phase_congr (ct) : S.phaseShare P sh ct j = S.phaseShare P sh' ct j := by simp only [Setup.phaseShare, h]
theorem ofX_congr (b k) : S.ofX P sh b k j = S.ofX P sh' b k j := by simp only [Setup.ofX, phase_congr h]
theorem ofL_congr (ct) : S.ofL P sh ct j = S.ofL P sh' ct j := funext fun _ => by simp only [Setup.ofL, phase_congr h]
theorem ofZ_congr (ct) : S.ofZ P sh ct j = S.ofZ P sh' ct j := funext fun _ => by simp only [Setup.ofZ, phase_congr h]
theorem ofLock_congr (a c) : S.ofLock P sh a c j = S.ofLock P sh' a c j :=
  funext fun _ => by simp only [Setup.ofLock, phase_congr h]
end
end Graupel.Proof.Two.Up.Sums
