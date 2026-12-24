import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem neon521_ok [Routines] : neon521.Ok P521 (2 ^ 576) := .plain (by kernel_decide)

end NistP.Small.Dumps
