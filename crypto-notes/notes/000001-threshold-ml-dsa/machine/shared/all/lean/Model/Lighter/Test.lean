import Model.Lighter.TeFin
import Model.Lighter.TeTail
import Model.Lighter.TeMgfN
import Model.Lighter.TeC44
import Model.Lighter.TeC65
import Model.Lighter.TeC87
import Model.Lighter.TeC65p
/-! The side of the test for the four rows. -/
namespace Lighter
theorem test44 : row44.Tested num44 p44 :=
  Te.tested_of (T := Te.c44) ok44 tail44 theta44.1 theta44.2 mgf44.1 mgf44.2 Te.fit44 Te.v1_44 Te.v2_44 Te.v3_44
theorem test65 : row65.Tested num65 p65 :=
  Te.tested_of (T := Te.c65) ok65 tail65 theta65.1 theta65.2 mgf65.1 mgf65.2 Te.fit65 Te.v1_65 Te.v2_65 Te.v3_65
theorem test87 : row87.Tested num87 p87 :=
  Te.tested_of (T := Te.c87) ok87 tail87 theta87.1 theta87.2 mgf87.1 mgf87.2 Te.fit87 Te.v1_87 Te.v2_87 Te.v3_87
theorem test65p : row65p.Tested num65p p65p :=
  Te.tested_of (T := Te.c65p) ok65p tail65p theta65p.1 theta65p.2 mgf65p.1 mgf65p.2 Te.fit65p Te.v1_65p Te.v2_65p Te.v3_65p
end Lighter
