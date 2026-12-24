import Graupel.Proof.GPlanSpec
import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
noncomputable section
namespace Graupel.Proof.Actual
open Classical Finset Function Common Mldsa.LawG.VG
open Common (Gains Sends)
open Graupel (chance)
open Graupel.Proof.Sign (Engine Caps Constants Premises Positive Output Top printed)
open Graupel.Proof.Plan (Cert)
open Graupel.Proof.Up (Setup Keys)
open Graupel (Within)

def proved : Constants := ⟨2 ^ (0.115 : ℝ), 2 ^ (-136.7 : ℝ), 0, 2 ^ (0.0001 : ℝ), 2 ^ (-1480 : ℝ)⟩
structure Ready (C : Caps) {K : ℕ} (Z : Rejection.Band K) (dS : Fin K → ℂ) (L : Constants) : Prop where
  (tries : C.tries ≤ 2 ^ 60) (grid : 11 ≤ C.bits) (cert : ∃ c, Cert Z dS c) (constants : L = proved ∨ L = printed)

end Graupel.Proof.Actual
