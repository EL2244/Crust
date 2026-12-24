import Flurry.Proof.Base.BaseOra
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Tools.Mean

/-! # A uniform vector may be moved -/

noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal

namespace Turn
variable {α β : Type}

theorem unif_add (a : Vec 6 Fq) (g : Vec 6 Fq → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun u => g (a + u)) = mean (unif (Vec 6 Fq)) g := mean_unif_equiv (Equiv.addLeft a) g

theorem unif_sub (a : Vec 6 Fq) (g : Vec 6 Fq → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun u => g (u - a)) = mean (unif (Vec 6 Fq)) g := mean_unif_equiv (Equiv.subRight a) g

end Turn

end Flurry
