import NistP.Small.Init.NoPeerMulx384
import NistP.Small.Init.NoPeerNeon521
import NistP.Kernel.Written
namespace NistP.Small.Init
open Isa NistP.Small.Text
set_option maxRecDepth 20000

/-- not so with a seed. -/
#control tuned_with_seed : (peers_mulx384 "seed" ++ peers_neon521 "seed").any (fun x => (x.1.funcs.lookup (Prep.entry x.2 3).name).isNone || failsOk x.1 (Prep.entry x.2 3) []) = false

end NistP.Small.Init
