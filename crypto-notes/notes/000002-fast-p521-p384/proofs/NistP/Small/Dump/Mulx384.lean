import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem mulx384_ok [Routines] : mulx384.Ok P384 (2 ^ 384) := .plain (by kernel_decide)

end NistP.Small.Dumps
