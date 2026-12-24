import Potluck.Threshold.Assemble
import Potluck.Threshold.Key
import Potluck.Threshold.Seed
import Potluck.Threshold.Mask
import Potluck.Threshold.Core
import Potluck.Threshold.SingleUse
import Faest.Proof.CSConv
import Faest.Proof.GFIrred
import Faest.Proof.TreeAnc
/-! The theorems of `Spec/ThresholdStatement.lean`. -/
namespace Faest
namespace Thr

theorem allHops (G : Group) (hF : GF.IsField G.C.P.lam) (hP : Ctx.ParamsOK G.C.P) (hf : G.f < G.t)
    (hn : G.n < 2 ^ G.C.P.lam) : Asm.Hops G :=
  ⟨keyHop G hf hn, seedHop G hf, maskHop G hf,
    coreHop G hf hn fun ch3 h => ((Ctx.admissible_iff hP ch3).1 h).2⟩

theorem faestHops (s : ParamSet) (T skWithX records) {n t f} (hf : f < t) (hn : n < 2 ^ s.params.lam) :
    Asm.Hops ⟨faest s T skWithX, n, t, f, records⟩ :=
  have hF : ∀ s : ParamSet, GF.IsField s.params.lam := fun s => by
    cases s <;> first | exact isField128 | exact isField192 | exact isField256
  allHops _ (hF s) s.paramsOK hf hn

end Thr

theorem thresholdToPre : ThresholdToPre := fun s T b _ _ _ r hf hn _ _ hA H strong =>
  Thr.Asm.game_le H (Thr.faestHops s T b r hf hn) hA strong

theorem thresholdResources : ThresholdResources := fun _ _ _ _ _ _ _ _ _ _ _ hA =>
  ⟨Thr.Count.reduction_bounded hA, Thr.Count.finder_bounded hA⟩

end Faest
