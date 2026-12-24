import Sylvanite.Spec.Games
import References.Oracle
import VCVio.CryptoFoundations.HardnessAssumptions.NoisyLearning
/-! `mlweAdv` is VCVio's advantage for noisy learning with a short secret. -/
open OracleComp Sylvanite Matrix Sylvanite.Privacy
namespace References.Lwe
open Oracle

/-- For samplers with the laws that `mlweAdv` uses (matrix and reference uniform, secret and error of law `η`), VCVio's advantage of
every adversary equals `mlweAdv`. The ring and its reduction are those of this project on both sides. -/
theorem mlwe_eq (P : Params) (η : PMF P.Rz) (ι : Type) [Fintype ι] [DecidableEq ι]
    (sA : ProbComp (Matrix ι (Fin P.n) P.Rq)) (sS : ProbComp (Fin P.n → P.Rz)) (sE : ProbComp (ι → P.Rz)) (sU : ProbComp (ι → P.Rq))
    (hA : lawOf sA = PMF.uniformOfFintype _) (hS : lawOf sS = piPMF fun _ => η) (hE : lawOf sE = piPMF fun _ => η)
    (hU : lawOf sU = PMF.uniformOfFintype _) (B : Matrix ι (Fin P.n) P.Rq × (ι → P.Rq) → ProbComp Bool) :
    NoisyLearning.advantage ⟨sA, sS, (P.red ∘ ·) <$> sE, fun s A => A *ᵥ (P.red ∘ s), sU⟩ B =
      (mlweAdv P η ι fun A b => lawOf (B (A, b))).toReal := by
  let pr : NoisyLearning.Problem _ _ _ := ⟨sA, sS, (P.red ∘ ·) <$> sE, fun s A => A *ᵥ (P.red ∘ s), sU⟩
  have e : NoisyLearning.advantage pr B = (NoisyLearning.game0 pr B).boolDistAdvantage (NoisyLearning.game1 pr B) := by
    rw [← ProbComp.boolBiasAdvantage_eq_boolDistAdvantage_uniformBool_branch, NoisyLearning.advantage]
    congr 1
    simp only [NoisyLearning.experiment, NoisyLearning.game0, NoisyLearning.game1]
    congr 1; funext b; cases b <;> simp
  refine e.trans ((adv_eq _ _ _ _ (pr_law _ _) (pr_law _ _)).symm.trans ?_)
  rw [mlweAdv, ← hA, ← hS, ← hE, ← hU]
  congr 2 <;> simp [NoisyLearning.game0, NoisyLearning.game1, NoisyLearning.distr, NoisyLearning.uniformDistr, pr, lawOf]

end References.Lwe
