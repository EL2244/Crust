import Moulin.Proof.Renyi.AdStepGen
import Moulin.Proof.Renyi.HClose2Chk

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

lemma stepB_H : H2.StepB StepP.cH :=
  ⟨by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.bq], by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.gamq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.om1q], by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.psi1q],
    by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.mu1q], by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.m1cq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.m2cq], by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.m1rq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.m2rq], by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.m1tq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, H2.Cl.m2tq]⟩

end Moulin.Proof.Renyi.Ad
