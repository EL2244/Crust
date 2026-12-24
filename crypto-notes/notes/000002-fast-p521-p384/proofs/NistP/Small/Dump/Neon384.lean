import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem neon384_ok [Routines] : neon384.Ok P384 (2 ^ 384) := .plain (by kernel_decide)

end NistP.Small.Dumps
