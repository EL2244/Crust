import Aggregate.Kernel.Proof.AnyLiterals
import Cut
open Lean Meta Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Paths

/-! Printers of the values that the circuit for unregistered keys adds, for Cut.lean. They are no part of the proof. -/
namespace Cut

instance : ShC (BoolHalf.Any.Blocks Q) := ⟨fun g a => ⟨ShC.sh g a.pi, ShC.sh g a.eh, ShC.sh g a.sigma, ShC.sh g a.f⟩⟩
instance : ShC (BoolHalf.Any.Start Q) := ⟨fun g a => ⟨ShC.sh g a.tk, ShC.sh g a.b, ShC.sh g a.se, ShC.sh g a.claim⟩⟩
instance : ShC (BoolHalf.Any.Closed Q) := ⟨fun g a => ⟨ShC.sh g a.zo, ShC.sh g a.pt, ShC.sh g a.zc, ShC.sh g a.v, ShC.sh g a.lam, ShC.sh g a.sig, ShC.sh g a.block⟩⟩
instance : ShC (Top.Any.GClaims Q) := ⟨fun g a => ⟨ShC.sh g a.toGClaims, ShC.sh g a.ga⟩⟩
instance : ShC (Top.Any.LinkOut Q) := ⟨fun g a => ⟨ShC.sh g a.toLinkOut, ShC.sh g a.a, ShC.sh g a.gaPt, ShC.sh g a.gaValue⟩⟩
instance : ShC (Top.Any.Closed Q) := ⟨fun g a => ⟨ShC.sh g a.main, ShC.sh g a.sig, ShC.sh g a.block⟩⟩
instance : ShC (Link.Any.Links Q) := ⟨fun g a => ⟨ShC.sh g a.blockL, ShC.sh g a.clear, ShC.sh g a.planes, ShC.sh g a.cw⟩⟩
instance : ShC (Link.Any.Tail Q) := ⟨fun g a => ⟨ShC.sh g a.toTail, ShC.sh g a.vA, ShC.sh g a.gaVal⟩⟩
instance {β : Type} : ShC (Top.Any.Leaves Q β) := ⟨fun g a => ⟨ShC.sh g a.sig, ShC.sh g a.block, ShC.sh g a.wires, ShC.sh g a.pub, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, a.opened, a.rest⟩⟩
instance {β : Type} : ShC (Any.InnerRows Q β) := ⟨fun g a => ⟨a.hashed, ShC.sh g a.count, ShC.sh g a.digest, ShC.sh g a.own, ShC.sh g a.root, ShC.sh g a.left⟩⟩

instance : Zs (Top.Any.Leaves Q (Opening.Out Q) × List (List (Nat × Q)) × Transcript.Tr Q) :=
  ⟨fun a => ({ a.1 with sig := ⟨[], [], [], []⟩, block := ⟨[], [], [], []⟩, wires := [], pub := ⟨[], [], []⟩ }, [],
    { cap := [], msg := [], icap := [], drawn := a.2.2.drawn, log := a.2.2.log })⟩

instance : Pr (BoolHalf.Any.Blocks Q) where
  ty := mkAppN (mkConst ``BoolHalf.Any.Blocks) #[tQ]
  dflt := mkAppN (mkConst ``BoolHalf.Any.Blocks.mk) (#[tQ] ++ #[Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (Lc Q)])
  toE a := return mkAppN (mkConst ``BoolHalf.Any.Blocks.mk) (#[tQ] ++ #[← Pr.toE a.pi, ← Pr.toE a.eh, ← Pr.toE a.sigma, ← Pr.toE a.f])
  enc a k := Pr.enc a.f (Pr.enc a.sigma (Pr.enc a.eh (Pr.enc a.pi (k))))

instance : Pr (BoolHalf.Any.Start Q) where
  ty := mkAppN (mkConst ``BoolHalf.Any.Start) #[tQ]
  dflt := mkAppN (mkConst ``BoolHalf.Any.Start.mk) (#[tQ] ++ #[Pr.dflt (List (Lc Q) × List (Lc Q)), Pr.dflt (BoolHalf.Any.Blocks Q), Pr.dflt (Lc Q), Pr.dflt (Lc Q)])
  toE a := return mkAppN (mkConst ``BoolHalf.Any.Start.mk) (#[tQ] ++ #[← Pr.toE a.tk, ← Pr.toE a.b, ← Pr.toE a.se, ← Pr.toE a.claim])
  enc a k := Pr.enc a.claim (Pr.enc a.se (Pr.enc a.b (Pr.enc a.tk (k))))

instance : Pr (BoolHalf.Any.Closed Q) where
  ty := mkAppN (mkConst ``BoolHalf.Any.Closed) #[tQ]
  dflt := mkAppN (mkConst ``BoolHalf.Any.Closed.mk) (#[tQ] ++ #[Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (Lc Q), Pr.dflt (Lc Q), Pr.dflt (Lc Q), Pr.dflt (Lc Q)])
  toE a := return mkAppN (mkConst ``BoolHalf.Any.Closed.mk) (#[tQ] ++ #[← Pr.toE a.zo, ← Pr.toE a.pt, ← Pr.toE a.zc, ← Pr.toE a.v, ← Pr.toE a.lam, ← Pr.toE a.sig, ← Pr.toE a.block])
  enc a k := Pr.enc a.block (Pr.enc a.sig (Pr.enc a.lam (Pr.enc a.v (Pr.enc a.zc (Pr.enc a.pt (Pr.enc a.zo (k)))))))

instance : Pr (Top.Any.GClaims Q) where
  ty := mkAppN (mkConst ``Top.Any.GClaims) #[tQ]
  dflt := mkAppN (mkConst ``Top.Any.GClaims.mk) (#[tQ] ++ #[Pr.dflt (Top.GClaims Q), Pr.dflt (List (Lc Q) × Lc Q)])
  toE a := return mkAppN (mkConst ``Top.Any.GClaims.mk) (#[tQ] ++ #[← Pr.toE a.toGClaims, ← Pr.toE a.ga])
  enc a k := Pr.enc a.ga (Pr.enc a.toGClaims (k))

instance : Pr (Top.Any.LinkOut Q) where
  ty := mkAppN (mkConst ``Top.Any.LinkOut) #[tQ]
  dflt := mkAppN (mkConst ``Top.Any.LinkOut.mk) (#[tQ] ++ #[Pr.dflt (Top.LinkOut Q), Pr.dflt (Top.BitClaim Q), Pr.dflt (List (Lc Q)), Pr.dflt (Lc Q)])
  toE a := return mkAppN (mkConst ``Top.Any.LinkOut.mk) (#[tQ] ++ #[← Pr.toE a.toLinkOut, ← Pr.toE a.a, ← Pr.toE a.gaPt, ← Pr.toE a.gaValue])
  enc a k := Pr.enc a.gaValue (Pr.enc a.gaPt (Pr.enc a.a (Pr.enc a.toLinkOut (k))))

instance : Pr (Top.Any.Closed Q) where
  ty := mkAppN (mkConst ``Top.Any.Closed) #[tQ]
  dflt := mkAppN (mkConst ``Top.Any.Closed.mk) (#[tQ] ++ #[Pr.dflt (Top.PcsClaim Q), Pr.dflt (Top.TableClaim Q), Pr.dflt (Top.TableClaim Q)])
  toE a := return mkAppN (mkConst ``Top.Any.Closed.mk) (#[tQ] ++ #[← Pr.toE a.main, ← Pr.toE a.sig, ← Pr.toE a.block])
  enc a k := Pr.enc a.block (Pr.enc a.sig (Pr.enc a.main (k)))

instance : Pr (Link.Any.Links Q) where
  ty := mkAppN (mkConst ``Link.Any.Links) #[tQ]
  dflt := mkAppN (mkConst ``Link.Any.Links.mk) (#[tQ] ++ #[Pr.dflt (List (Lc Q)), Pr.dflt (Link.Point Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q))])
  toE a := return mkAppN (mkConst ``Link.Any.Links.mk) (#[tQ] ++ #[← Pr.toE a.blockL, ← Pr.toE a.clear, ← Pr.toE a.planes, ← Pr.toE a.cw])
  enc a k := Pr.enc a.cw (Pr.enc a.planes (Pr.enc a.clear (Pr.enc a.blockL (k))))

instance : Pr (Link.Any.Tail Q) where
  ty := mkAppN (mkConst ``Link.Any.Tail) #[tQ]
  dflt := mkAppN (mkConst ``Link.Any.Tail.mk) (#[tQ] ++ #[Pr.dflt (Link.Tail Q), Pr.dflt (Lc Q), Pr.dflt (Lc Q)])
  toE a := return mkAppN (mkConst ``Link.Any.Tail.mk) (#[tQ] ++ #[← Pr.toE a.toTail, ← Pr.toE a.vA, ← Pr.toE a.gaVal])
  enc a k := Pr.enc a.gaVal (Pr.enc a.vA (Pr.enc a.toTail (k)))

instance {β : Type} [Pr β] [Zs β] : Pr (Top.Any.Leaves Q β) where
  ty := mkAppN (mkConst ``Top.Any.Leaves) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``Top.Any.Leaves.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt (Top.TableClaim Q), Pr.dflt (Top.TableClaim Q), Pr.dflt (List (Top.Wire Q)), Pr.dflt (Top.MessageClaim Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Opn Q)), Pr.dflt (β)])
  toE a := return mkAppN (mkConst ``Top.Any.Leaves.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE a.sig, ← Pr.toE a.block, ← Pr.toE a.wires, ← Pr.toE a.pub, Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), ← Pr.toE (a.opened.map zOpn), ← Pr.toE (Zs.zs a.rest)])
  enc a k := Pr.enc (Zs.zs a.rest) (Pr.enc (a.opened.map zOpn) (Pr.enc a.pub (Pr.enc a.wires (Pr.enc a.block (Pr.enc a.sig (k))))))

instance {β : Type} [Pr β] [Zs β] : Pr (Any.InnerRows Q β) where
  ty := mkAppN (mkConst ``Any.InnerRows) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``Any.InnerRows.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt (List (Lc Q)), Pr.dflt (Lc Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (Nat → List (Nat × Q)), Pr.dflt (Left Q β)])
  toE a := return mkAppN (mkConst ``Any.InnerRows.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE (z1 a.hashed), ← Pr.toE a.count, ← Pr.toE a.digest, ← Pr.toE a.own, ← Pr.toE a.root, ← Pr.toE a.left])
  enc a k := Pr.enc a.left (Pr.enc a.root (Pr.enc a.own (Pr.enc a.digest (Pr.enc a.count (Pr.enc (z1 a.hashed) (k))))))

end Cut
