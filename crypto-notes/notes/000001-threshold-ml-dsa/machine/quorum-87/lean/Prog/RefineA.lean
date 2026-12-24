import Prog.Proof.Rep
import Prog.Math.Pack
import Oracle.LandDef
import Oracle.PointA
import Calls.Range
import Oracle.GenBase
import Oracle.Octets
import Prog.Code.Parts
import Prog.Code.Tests
import Calls.Solvers
import Oracle.Under
/-! ExpandA, the matrix A and the challenge: each FIPS routine gives its value under an oracle function. -/
namespace Threshold.Prog
open Threshold.Lang Threshold.Pf Threshold.Spec Skel
open E2E (Y bytesOf tab rhoBytes)

attribute [local irreducible] Threshold.hash stream in
theorem gives_rej (O : Oracle) (x : Bytes) : Gives O (Fips.rejNTTPoly x) ((Fips.coeffs (stream O .shake128 x 1008)).take 256) :=
  Gives.bind (hash_gives O .shake128 x 1008) rfl
set_option maxRecDepth 8000 in
theorem gives_expandA (O : Oracle) (ρ : Bytes) : Gives O (Fips.expandA ρ)
    (tab 56 fun n => (Fips.coeffs (stream O .shake128 (ρ ++ [n % 7, n / 7]) 1008)).take 256) := by
  rw [Fips.expandA_eq]; unfold tab
  generalize List.range 56 = l
  exact Orc.gives_mapM l fun n _ => gives_rej O _
attribute [local irreducible] Fips.expandA tab Fips.matrix in
theorem gives_matA (O : Oracle) (ρ : Bytes) : Gives O (Fips.matA ρ) (matA O ρ) := Gives.map (gives_expandA O ρ) Fips.matrix
attribute [local irreducible] Threshold.hash stream in
theorem gives_challenge (O : Oracle) (x : Bytes) : Gives O (Fips.challenge x) (sib O x) :=
  Gives.bind (Gives.bind (hash_gives O .shake256 x 384) rfl) rfl
end Threshold.Prog
