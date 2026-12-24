import Model.Lighter.BrWide
/-! The rounding noise of the four rows. -/
namespace Lighter
theorem wide65 : row65.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk65
theorem wide65p : row65p.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk65p
theorem wide87 : row87.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk87
theorem wide44 : row44.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk44
end Lighter
