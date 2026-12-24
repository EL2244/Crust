import Seed.Proof.LazyEpochRealOpen
import Seed.Proof.LazyEpochRealEuf
import Seed.Proof.LazyEpochRealSim
/-! # The reductions of the epoch over the real layers are local -/
namespace Seed.Lz.ER
theorem real (w : EpochReal.World) : w.RealLazy := fun _ h1 hN =>
  ⟨euf_local h1 hN, open_local h1 hN, rest_local, fun c =>
    ⟨session_local c h1 hN, key_local c h1 hN, fun _ _ => ⟨sessionDraw_same, keyDraw_same⟩⟩⟩
end Seed.Lz.ER
