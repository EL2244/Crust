import Glaze.Game.Quantum.At228.Quantum.Statement.Summed
import Glaze.Game.Quantum.Proof.Joined.Summed
/-! # The sum with the heavy draws inside, at 228 bits -/
namespace Glaze.Game.At228.Quantum.Summing
open Glaze.Game.Quantum.Summing (summed_of)

theorem secure_of (main : SecureInFigures) : SecureSummed := fun Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m g sub c b hk meets z sp hq =>
  summed_of (zero_le_one.trans z.specified.1.caps.counts.2.2.2.2.2) z.specified.2.1 z.specified.1.caps.counts.1 sp (by positivity) (by norm_num)
    ((main Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m g sub c b hk meets z).2.2.1 hq)
theorem net_of (main : NetInFigures) : NetSummed := fun Γ P oneKey k C R n Qr r U j Z V _ ν 𝒜 q d h l sub c hk meets z sp hq =>
  summed_of (zero_le_one.trans z.specified.1.caps.counts.2.2.2.2.2) z.specified.2.1 z.specified.1.caps.counts.1 sp (by positivity) (by norm_num)
    ((main Γ P oneKey k C R n Qr r U j Z V ν 𝒜 q d h l sub c hk meets z).2.2.1 hq)
end Glaze.Game.At228.Quantum.Summing
