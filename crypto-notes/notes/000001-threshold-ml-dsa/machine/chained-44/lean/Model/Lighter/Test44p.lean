import Model.Lighter.TeFin
import Model.Lighter.TeTailK
import Model.Lighter.TeTE
import Model.Lighter.TeMgfN
import Model.Lighter.Ok44p
import Model.Lighter.TeHK44p
import Model.Lighter.TeC44p
import Model.Lighter.PoM44pa
import Model.Lighter.PoM44pb
/-! The side of the test for the row 44p. -/
set_option maxRecDepth 100000
namespace Lighter
theorem tail44p : row44p.Tail Ku44p Kl44p := TeT.tail_of ok44p (by decide +kernel) TeT.chk44p
theorem theta44p : row44p.Theta (thOf th44p) 294 ∧ row44p.Theta0 (thOf tz44p) 178 :=
  ⟨TeH.theta_of ok44p TeH.a44p (by decide), TeH.theta0_of ok44p TeH.z44p (by decide)⟩
theorem Te.mc44p_1 : Te.mgfL row44p.p1 row44p.L gam44p Po.m44pa := by decide +kernel
theorem Te.mc44p_2 : Te.mgfL row44p.p2 row44p.L gam44p Po.m44pb := by decide +kernel
theorem mgf44p : row44p.p1.Mgf row44p.L gam44p ∧ row44p.p2.Mgf row44p.L gam44p :=
  ⟨Te.mgf_chk ok44p.p1 Po.pk44pa (by decide +kernel) Te.mc44p_1, Te.mgf_chk ok44p.p2 Po.pk44pb (by decide +kernel) Te.mc44p_2⟩
theorem test44p : row44p.Tested num44p p44p :=
  Te.tested_of (T := Te.c44p) ok44p tail44p theta44p.1 theta44p.2 mgf44p.1 mgf44p.2 Te.fit44p Te.v1_44p Te.v2_44p Te.v3_44p
end Lighter
