import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem ifma384_ok [Routines] : ifma384.Ok P384 (2 ^ 384) := .plain (by kernel_decide)

end NistP.Small.Dumps
