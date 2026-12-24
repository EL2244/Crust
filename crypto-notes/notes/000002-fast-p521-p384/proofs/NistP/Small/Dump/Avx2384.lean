import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem avx2384_ok [Routines] : avx2384.Ok P384 (2 ^ 384) := .plain (by kernel_decide)

end NistP.Small.Dumps
