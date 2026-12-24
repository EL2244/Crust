import Aggregate.Kernel.Proof.Literals
import Aggregate.Trees.Statement.CoreRecorder
import Aggregate.Trees.Statement.Gadgets
/-! # Values written out, for the circuits of the tree -/
open Aggregate.Tree

namespace Aggregate.Iop.Fidelity.Kernel

noncomputable section

instance : Eqb (Core.Layer Q) where
  test a l := both (Eqb.test a.claim l.claim) (both (Eqb.test a.ep l.ep) (both (Eqb.test a.ey l.ey) (Eqb.test a.r l.r)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Core.Layer.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Core.Layer Q) := ⟨fun g a => ⟨Shf.sh g a.claim, Shf.sh g a.ep, Shf.sh g a.ey, Shf.sh g a.r⟩⟩

instance : Eqb (Core.Bottom Q) where
  test a l := both (Eqb.test a.last l.last) (both (Eqb.test a.gam l.gam) (both (Eqb.test a.cc l.cc) (both (Eqb.test a.ands l.ands) (both (Eqb.test a.own l.own) (Eqb.test a.scale l.scale)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Core.Bottom.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)

instance : Shf (Core.Bottom Q) := ⟨fun g a => ⟨Shf.sh g a.last, Shf.sh g a.gam, Shf.sh g a.cc, Shf.sh g a.ands, Shf.sh g a.own, Shf.sh g a.scale⟩⟩

instance : Eqb (Core.Front Q) where
  test a l := both (Eqb.test a.claim l.claim) (both (Eqb.test a.rho l.rho) (both (Eqb.test a.ch l.ch) (both (Eqb.test a.rx l.rx) (both (Eqb.test a.rs l.rs) (both (Eqb.test a.tau l.tau) (Eqb.test a.m l.m))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact congr (congr (congr (congr (congr (congr (congrArg Core.Front.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)

instance : Shf (Core.Front Q) := ⟨fun g a => ⟨Shf.sh g a.claim, Shf.sh g a.rho, Shf.sh g a.ch, Shf.sh g a.rx, Shf.sh g a.rs, Shf.sh g a.tau, Shf.sh g a.m⟩⟩

instance : Eqb (Core.Tape Q) where
  test a l := both (Eqb.test a.ms l.ms) (both (Eqb.test a.cap l.cap) (both (Eqb.test a.z l.z) (both (Eqb.test a.v l.v) (both (Eqb.test a.d0 l.d0) (both (Eqb.test a.fin l.fin) (both (Eqb.test a.d1 l.d1) (Eqb.test a.value l.value)))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congrArg Core.Tape.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)) (Eqb.sound _ _ h7)

instance : Shf (Core.Tape Q) := ⟨fun g a => ⟨Shf.sh g a.ms, Shf.sh g a.cap, Shf.sh g a.z, Shf.sh g a.v, Shf.sh g a.d0, Shf.sh g a.fin, Shf.sh g a.d1, Shf.sh g a.value⟩⟩

instance : Lit (Core.Out Q) where
  put a l := ⟨Lit.put a.stmt l.stmt, Lit.put a.fresh l.fresh, a.code, a.extra, a.cap, a.cap', a.opened, a.last⟩
  test a l := both (Lit.test a.stmt l.stmt) (Lit.test a.fresh l.fresh)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congrArg Core.Out.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) rfl) rfl) rfl) rfl) rfl) rfl

instance {β : Type} : Lit (Rec.Child Q β) where
  put a l := ⟨Lit.put a.stmt l.stmt, Lit.put a.fresh l.fresh, a.rest⟩
  test a l := both (Lit.test a.stmt l.stmt) (Lit.test a.fresh l.fresh)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congrArg Rec.Child.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) rfl

end

end Aggregate.Iop.Fidelity.Kernel
