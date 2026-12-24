import Advice.Common
/-! Advice for the verifier of a batch: its body, decompiled from the block proof's program. -/
namespace Advice.Batch
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum SlotProgramsModel

def advice (I : Im) (_dir : System.FilePath) : IO BatchAd := do
  let k : ReferenceVerifier.Vk := { I.v with f := TL.nF { fmtK (sec I.m 3) with ns := I.nb } }
  let (views, μ) := Views.ofProgram I.R.P.view
  let depth := fun l => TL.dpO k.f (l - 1)
  let d := decompile I.R (μ.getD · 0) I.nb depth (if I.ns < I.nf then k.ref else [])
  pure ⟨(d.ro.getD · []), fun l => .inl (depth l - 1), views.VT, d.body.toList, views.find, fun _ => d.V, μ, d.tape, d.stop⟩
end Advice.Batch
