import Sylvanite.Spec.Math.Protocol.ConcreteSmall
import References.Lwe
/-! The Module-LWE term of the claims, with CBD(2) secret and error, is the advantage for one VCVio problem. -/
open OracleComp Sylvanite Matrix Sylvanite.Privacy Sylvanite.Sample
namespace References.Lwe
open Oracle

def cbd (b : Fin 4 → Bool) : ℤ := ((b 0).toNat : ℤ) + (b 1).toNat - (b 2).toNat - (b 3).toNat

/-- A vector of ring elements whose coefficients are CBD(2) of uniform bits. -/
noncomputable def shortVec (P : Params) (κ : Type) [Fintype κ] [DecidableEq κ] : ProbComp (κ → P.Rz) :=
  (fun (w : κ → Fin P.N → Fin 4 → Bool) i => Neg.ofCoeff fun j => cbd (w i j)) <$> anyOf _

theorem law_small (P : Params) (κ : Type) [Fintype κ] [DecidableEq κ] : lawOf (shortVec P κ) = piPMF fun _ => Consts.cbdElt P := by
  have e : Consts.cbdElt P = (PMF.uniformOfFintype (Fin P.N → Fin 4 → Bool)).map fun w => Neg.ofCoeff fun j => cbd (w j) := by
    rw [Consts.cbdElt, show cbd2Law = (PMF.uniformOfFintype _).map cbd from rfl, ← piPMF_map, piPMF_uniform, PMF.map_comp]; rfl
  rw [e, ← piPMF_map, piPMF_uniform, shortVec, law_map, law_uniform]

/-- Uniform matrix, short secret and error, uniform reference. -/
noncomputable def problem (P : Params) (ι : Type) [Fintype ι] [DecidableEq ι] :
    NoisyLearning.Problem (Matrix ι (Fin P.n) P.Rq) (Fin P.n → P.Rz) (ι → P.Rq) :=
  ⟨anyOf _, shortVec P _, (P.red ∘ ·) <$> shortVec P _, fun s A => A *ᵥ (P.red ∘ s), anyOf _⟩

/-- For every adversary of VCVio. -/
theorem mlwe_cbd (P : Params) (ι : Type) [Fintype ι] [DecidableEq ι] (B : NoisyLearning.Adversary (problem P ι)) :
    NoisyLearning.advantage (problem P ι) B = (mlweAdv P (Consts.cbdElt P) ι fun A b => lawOf (B (A, b))).toReal :=
  mlwe_eq P _ ι _ _ _ _ (law_uniform _) (law_small P _) (law_small P _) (law_uniform _) B

end References.Lwe
