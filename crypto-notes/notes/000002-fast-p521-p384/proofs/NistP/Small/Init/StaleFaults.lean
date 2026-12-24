import NistP.Small.Init.Stale
import NistP.Kernel.Written
namespace NistP.Small.Init
open NistP.Small.Text
set_option maxRecDepth 100000

/-- not so with the stamp of the curve. -/
#control with_stamp : [4, 5].any (fun a => (stales a "1").any fun x => (x.1.funcs.lookup (Text.entry x.2 a 32).name).isNone || failsOk x.1 (Text.entry x.2 a 32) []) = false

end NistP.Small.Init
