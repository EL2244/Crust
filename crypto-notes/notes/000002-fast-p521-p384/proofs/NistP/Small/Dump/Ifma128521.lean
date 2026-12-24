import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem ifma128521_ok [Routines] : ifma128521.Ok P521 (2 ^ 576) := .plain (by kernel_decide)

end NistP.Small.Dumps
