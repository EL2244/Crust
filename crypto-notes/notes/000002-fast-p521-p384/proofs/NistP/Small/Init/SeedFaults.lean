import NistP.Small.Init.NoSeed
import NistP.Kernel.Written
namespace NistP.Small.Init
open Isa NistP.Small.Text
set_option maxRecDepth 20000

/-- not so with a seed. -/
#control with_seed : ((ecdhs "seed").any (fun x => (x.1.funcs.lookup (Text.entry x.2 1 0).name).isNone || failsOk x.1 (Text.entry x.2 1 0) []) || (peers "seed").any fun x => (x.1.funcs.lookup (Prep.entry x.2 3).name).isNone || failsOk x.1 (Prep.entry x.2 3) []) = false

end NistP.Small.Init
