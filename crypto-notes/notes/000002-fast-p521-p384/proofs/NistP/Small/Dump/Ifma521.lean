import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem ifma521_ok [Routines] : ifma521.Ok P521 (2 ^ 576) := .plain (by kernel_decide)

end NistP.Small.Dumps
