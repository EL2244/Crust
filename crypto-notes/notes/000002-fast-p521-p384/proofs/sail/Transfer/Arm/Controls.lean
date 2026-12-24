import Transfer.Arm.ImageSmall
import Transfer.Arm.TestSmall
/-! # Controls: the test of the words refuses a shorter list of features and another plan -/
namespace SailArm.Code.Small
open Isa Isa.Core Isa.Link Compose Compose.Arm NistP.Small.A64
set_option maxRecDepth 1000000

def without (f : Need) : Test := planned plan fun x => (allowed x).filter (· != f)
example : [without .dit, without .sb, planned { plan with enter := plan.enter + 1 } allowed, planned { plan with entries := plan.enter :: plan.entries } allowed].all (!wants machine object · 512 linked 0) = true := by decide +kernel
example : plan.sites.all (fun z => !wants machine object (planned { plan with sites := plan.sites.filter (·.pac != z.pac) } allowed) 512 linked (z.pac / 512)) = true := by decide +kernel
example : plan.sites.any (fun z => !wants machine object (without .sve2) 512 linked (z.back / 512)) = true := by decide +kernel

end SailArm.Code.Small
