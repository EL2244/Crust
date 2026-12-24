import Target.Terms
import Target.Still
import Target.Deg
import Quant.Count.Laws
/-! The value of a solver: it lies in [0,1] for a weight in [0,1], adds over weights, and is monotone in the weight. -/
namespace MlDsa.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open Problems (Y Env Mat Sb Sol unifT matLaw flatT)
open FinSum (univ card)
open Modular (Fq)
variable {w : Sol → Y → Sb → Rat}

attribute [local irreducible] FinSum.FinT.elems lazy
theorem pay_test (T : Prog Bytes Y Sol) {w : Sol → Y → Rat} (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) : 0 ≤ pay T w ∧ pay T w ≤ 1 :=
  have t : Test fun r : Sol × Table Bytes Y => (lazy (univ Y) r.2 (input r.1)).E fun s => w r.1 s.1 := fun _ =>
    ⟨Dist.E_test_nonneg _ fun _ => hw .., Dist.E_test_le_one _ fun _ => hw ..⟩
  ⟨Dist.E_test_nonneg _ t, Dist.E_test_le_one _ t⟩
theorem pay_add (T : Prog Bytes Y Sol) (w w' : Sol → Y → Rat) : pay T (fun x y => w x y + w' x y) = pay T w + pay T w' :=
  (Dist.E_congr _ fun _ => Dist.E_add ..).trans (Dist.E_add ..)
theorem pay_mono (T : Prog Bytes Y Sol) {w w' : Sol → Y → Rat} (h : ∀ x y, w x y ≤ w' x y) : pay T w ≤ pay T w' :=
  Dist.E_mono _ fun _ => Dist.E_mono _ fun _ => h ..
end MlDsa.Target
