import SeedEngine.Setup.Proof.Calls
import SeedEngine.Setup.Statement.Engine
/-! Two short claims on counts. -/
namespace SeedEngine.Setup.Proof

theorem unhedgedCalls : UnhedgedCalls := fun _ _ _ _ _ _ h => calls_aside h

theorem setCipher (calls : Keyed.LongCalls) (mode : Keyed.InCounterMode) : SetCipher :=
  fun E _ _ _ π Y₀ _ _ gen long Blk κ _ _ _ _ enc Ct b hb hg D m =>
    have c := calls _ _ _ _ Y₀ gen long (D.via π.asking) m 0
    (mode _ _ Blk κ _ _ E.oracle enc long Ct Y₀ gen b hb hg _ c.2.1 c.2.2.1).1

end SeedEngine.Setup.Proof
