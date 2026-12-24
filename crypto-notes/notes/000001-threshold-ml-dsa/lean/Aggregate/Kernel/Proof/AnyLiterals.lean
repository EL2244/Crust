import Aggregate.Kernel.Proof.Literals
import Aggregate.Unregistered.Statement.Fidelity.AllDefs
/-! # Values written out, for unregistered keys -/
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Paths

namespace Aggregate.Iop.Fidelity.Kernel

noncomputable section

@[reducible] def spAny : Lit (Top.Any.Leaves Q (Out Q)) where
  put a l := ⟨a.sig, a.block, a.wires, a.pub, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, (spOpns).put a.opened l.opened, (spOut).put a.rest l.rest⟩
  test a l := both ((spOpns).test a.opened l.opened) ((spOut).test a.rest l.rest)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Top.Any.Leaves.mk rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) ((spOpns).sound _ _ h0)) ((spOut).sound _ _ h1)

instance : Spn (Top.Any.Leaves Q (Out Q) × LL × Transcript.Tr Q) :=
  ⟨@litProd _ _ spAny (@litProd _ _ (ghost LL) spTr)⟩

instance : Eqb (BoolHalf.Any.Blocks Q) where
  test a l := both (Eqb.test a.pi l.pi) (both (Eqb.test a.eh l.eh) (both (Eqb.test a.sigma l.sigma) (Eqb.test a.f l.f)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg BoolHalf.Any.Blocks.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (BoolHalf.Any.Blocks Q) := ⟨fun g a => ⟨Shf.sh g a.pi, Shf.sh g a.eh, Shf.sh g a.sigma, Shf.sh g a.f⟩⟩

instance : Eqb (BoolHalf.Any.Start Q) where
  test a l := both (Eqb.test a.tk l.tk) (both (Eqb.test a.b l.b) (both (Eqb.test a.se l.se) (Eqb.test a.claim l.claim)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg BoolHalf.Any.Start.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (BoolHalf.Any.Start Q) := ⟨fun g a => ⟨Shf.sh g a.tk, Shf.sh g a.b, Shf.sh g a.se, Shf.sh g a.claim⟩⟩

instance : Eqb (BoolHalf.Any.Closed Q) where
  test a l := both (Eqb.test a.zo l.zo) (both (Eqb.test a.pt l.pt) (both (Eqb.test a.zc l.zc) (both (Eqb.test a.v l.v) (both (Eqb.test a.lam l.lam) (both (Eqb.test a.sig l.sig) (Eqb.test a.block l.block))))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact congr (congr (congr (congr (congr (congr (congrArg BoolHalf.Any.Closed.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)) (Eqb.sound _ _ h4)) (Eqb.sound _ _ h5)) (Eqb.sound _ _ h6)

instance : Shf (BoolHalf.Any.Closed Q) := ⟨fun g a => ⟨Shf.sh g a.zo, Shf.sh g a.pt, Shf.sh g a.zc, Shf.sh g a.v, Shf.sh g a.lam, Shf.sh g a.sig, Shf.sh g a.block⟩⟩

instance : Eqb (Top.Any.GClaims Q) where
  test a l := both (Eqb.test a.toGClaims l.toGClaims) (Eqb.test a.ga l.ga)
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1⟩ := h
    exact congr (congrArg Top.Any.GClaims.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)

instance : Shf (Top.Any.GClaims Q) := ⟨fun g a => ⟨Shf.sh g a.toGClaims, Shf.sh g a.ga⟩⟩

instance : Eqb (Top.Any.LinkOut Q) where
  test a l := both (Eqb.test a.toLinkOut l.toLinkOut) (both (Eqb.test a.a l.a) (both (Eqb.test a.gaPt l.gaPt) (Eqb.test a.gaValue l.gaValue)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Top.Any.LinkOut.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Top.Any.LinkOut Q) := ⟨fun g a => ⟨Shf.sh g a.toLinkOut, Shf.sh g a.a, Shf.sh g a.gaPt, Shf.sh g a.gaValue⟩⟩

instance : Eqb (Top.Any.Closed Q) where
  test a l := both (Eqb.test a.main l.main) (both (Eqb.test a.sig l.sig) (Eqb.test a.block l.block))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Top.Any.Closed.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)

instance : Shf (Top.Any.Closed Q) := ⟨fun g a => ⟨Shf.sh g a.main, Shf.sh g a.sig, Shf.sh g a.block⟩⟩

instance : Eqb (Link.Any.Links Q) where
  test a l := both (Eqb.test a.blockL l.blockL) (both (Eqb.test a.clear l.clear) (both (Eqb.test a.planes l.planes) (Eqb.test a.cw l.cw)))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact congr (congr (congr (congrArg Link.Any.Links.mk (Eqb.sound _ _ h0)) (Eqb.sound _ _ h1)) (Eqb.sound _ _ h2)) (Eqb.sound _ _ h3)

instance : Shf (Link.Any.Links Q) := ⟨fun g a => ⟨Shf.sh g a.blockL, Shf.sh g a.clear, Shf.sh g a.planes, Shf.sh g a.cw⟩⟩

instance : Lit (Link.Any.Tail Q) where
  put a l := ⟨Lit.put a.toTail l.toTail, Lit.put a.vA l.vA, Lit.put a.gaVal l.gaVal⟩
  test a l := both (Lit.test a.toTail l.toTail) (both (Lit.test a.vA l.vA) (Lit.test a.gaVal l.gaVal))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact congr (congr (congrArg Link.Any.Tail.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)

instance : Shf (Link.Any.Tail Q) := ⟨fun g a => ⟨Shf.sh g a.toTail, Shf.sh g a.vA, Shf.sh g a.gaVal⟩⟩

instance {β : Type} [Spn β] : Lit (Top.Any.Leaves Q β) where
  put a l := ⟨Lit.put a.sig l.sig, Lit.put a.block l.block, Lit.put a.wires l.wires, Lit.put a.pub l.pub, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, (spOpns).put a.opened l.opened, (Spn.lit).put a.rest l.rest⟩
  test a l := both (Lit.test a.sig l.sig) (both (Lit.test a.block l.block) (both (Lit.test a.wires l.wires) (both (Lit.test a.pub l.pub) (both ((spOpns).test a.opened l.opened) ((Spn.lit).test a.rest l.rest)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Top.Any.Leaves.mk (Lit.sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) rfl) rfl) rfl) rfl) rfl) rfl) ((spOpns).sound _ _ h4)) ((Spn.lit).sound _ _ h5)

instance {β : Type} : Shf (Top.Any.Leaves Q β) := ⟨fun g a => ⟨Shf.sh g a.sig, Shf.sh g a.block, Shf.sh g a.wires, Shf.sh g a.pub, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, a.opened, a.rest⟩⟩

instance {β : Type} [Spn β] : Lit (Any.InnerRows Q β) where
  put a l := ⟨(sp1).put a.hashed l.hashed, Lit.put a.count l.count, Lit.put a.digest l.digest, Lit.put a.own l.own, Lit.put a.root l.root, Lit.put a.left l.left⟩
  test a l := both ((sp1).test a.hashed l.hashed) (both (Lit.test a.count l.count) (both (Lit.test a.digest l.digest) (both (Lit.test a.own l.own) (both (Lit.test a.root l.root) (Lit.test a.left l.left)))))
  sound a l h := by
    simp only [both_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact congr (congr (congr (congr (congr (congrArg Any.InnerRows.mk ((sp1).sound _ _ h0)) (Lit.sound _ _ h1)) (Lit.sound _ _ h2)) (Lit.sound _ _ h3)) (Lit.sound _ _ h4)) (Lit.sound _ _ h5)

instance {β : Type} : Shf (Any.InnerRows Q β) := ⟨fun g a => ⟨a.hashed, Shf.sh g a.count, Shf.sh g a.digest, Shf.sh g a.own, Shf.sh g a.root, Shf.sh g a.left⟩⟩

end

end Aggregate.Iop.Fidelity.Kernel
