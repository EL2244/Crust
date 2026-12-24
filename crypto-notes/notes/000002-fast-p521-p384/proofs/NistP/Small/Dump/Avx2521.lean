import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem avx2521_ok [Routines] : avx2521.Ok P521 (2 ^ 576) := .plain (by kernel_decide)

end NistP.Small.Dumps
