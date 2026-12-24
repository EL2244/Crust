import NistP.Small.Served.Fields
import NistP.Kernel.All
import NistP.Small.Dump.Data
namespace NistP.Small
variable [Routines]
set_option maxRecDepth 100000
open Dumps

/-- STATUS: the wanted groups lie among the results, as Serves.family asks. -/
theorem wanted_inside : [ifma384, ifma521, ifma128384, ifma128521, mulx384, mulx521, avx2384, avx2521, Dumps.neon384, Dumps.neon521, Dumps.sve384, Dumps.sve521, Dumps.words384].all (fun D => D.numbers.all fun i =>
    (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)) = true := by kernel_decide

end NistP.Small
