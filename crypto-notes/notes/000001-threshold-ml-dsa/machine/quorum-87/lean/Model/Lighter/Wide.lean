import Model.Lighter.BrWide
/-! The rounding noise of the row for ML-DSA-87. -/
namespace Lighter
theorem wide87 : row87.Wide (1 + 3 / 2 ^ 83) := Br.wide_of Br.chk87
end Lighter
