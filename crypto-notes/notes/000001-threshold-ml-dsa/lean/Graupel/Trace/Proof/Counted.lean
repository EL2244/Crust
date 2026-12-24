import Graupel.Trace.Statement.List.Program
/-! # The length of the list, its counts of special primes and its levels -/
namespace Graupel.Trace.Copy
set_option maxRecDepth 100000
theorem lines_counts : lines.length = 1619 ∧ lines.all (fun c => c.special.beq c.due && c.call.drop.blt c.level) ∧
    lines.any fun c => Nat.blt 0 c.due := by decide +kernel
end Graupel.Trace.Copy
