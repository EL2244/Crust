import Model.Lighter.TeFin
import Model.Lighter.TeTail
import Model.Lighter.TeMgfN
import Model.Lighter.Ok87p
import Model.Lighter.TeHK87p
import Model.Lighter.TeC87p
import Model.Lighter.PoM87pa
import Model.Lighter.PoM87pb
/-! The side of the test for the row 87p. -/
set_option maxRecDepth 100000
namespace Lighter
theorem tail87p : row87p.Tail Ku87p Kl87p := TeT.tail_of ok87p (by decide +kernel) TeT.chk87p
theorem theta87p : row87p.Theta (thOf th87p) 285 ∧ row87p.Theta0 (thOf tz87p) 160 :=
  ⟨TeH.theta_of ok87p TeH.a87p (by decide), TeH.theta0_of ok87p TeH.z87p (by decide)⟩
theorem Te.mc87p_1 : Te.mgfL row87p.p1 row87p.L gam87p Po.m87pa := by decide +kernel
theorem Te.mc87p_2 : Te.mgfL row87p.p2 row87p.L gam87p Po.m87pb := by decide +kernel
theorem mgf87p : row87p.p1.Mgf row87p.L gam87p ∧ row87p.p2.Mgf row87p.L gam87p :=
  ⟨Te.mgf_chk ok87p.p1 Po.pk87pa (by decide +kernel) Te.mc87p_1, Te.mgf_chk ok87p.p2 Po.pk87pb (by decide +kernel) Te.mc87p_2⟩
theorem test87p : row87p.Tested num87p p87p :=
  Te.tested_of (T := Te.c87p) ok87p tail87p theta87p.1 theta87p.2 mgf87p.1 mgf87p.2 Te.fit87p Te.v1_87p Te.v2_87p Te.v3_87p
end Lighter
