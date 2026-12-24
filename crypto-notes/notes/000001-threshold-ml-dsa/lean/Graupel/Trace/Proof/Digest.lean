import Graupel.Trace.Proof.Sums
import Graupel.Trace.Statement.List.Program
/-! # The digests of the list -/
namespace Graupel.Trace.Copy
set_option maxRecDepth 100000
theorem front_sums : Sums (front ++ [wiresOf results]) 96183136174083447029494327881182347193 := sums (by decide +kernel)
theorem lines_sums : Sums (lines.map Line.code) 110975007313494324639488218276853265939 := sums (by decide +kernel)
end Graupel.Trace.Copy
