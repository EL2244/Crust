import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem sve384_ok [Routines] : sve384.Ok P384 (2 ^ 384) := .plain (by kernel_decide)

end NistP.Small.Dumps
