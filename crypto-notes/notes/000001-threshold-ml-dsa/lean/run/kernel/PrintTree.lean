import Aggregate.Kernel.Proof.TreeLiterals
import Cut
open Lean Meta Aggregate.Tree Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Paths

/-! Printers of the values that the circuits of the tree add, for Cut.lean. They are no part of the proof. -/
namespace Cut

instance : ShC (Core.Layer Q) := ⟨fun g a => ⟨ShC.sh g a.claim, ShC.sh g a.ep, ShC.sh g a.ey, ShC.sh g a.r⟩⟩
instance : ShC (Core.Bottom Q) := ⟨fun g a => ⟨ShC.sh g a.last, ShC.sh g a.gam, ShC.sh g a.cc, ShC.sh g a.ands, ShC.sh g a.own, ShC.sh g a.scale⟩⟩
instance : ShC (Core.Front Q) := ⟨fun g a => ⟨ShC.sh g a.claim, ShC.sh g a.rho, ShC.sh g a.ch, ShC.sh g a.rx, ShC.sh g a.rs, ShC.sh g a.tau, ShC.sh g a.m⟩⟩
instance : ShC (Core.Tape Q) := ⟨fun g a => ⟨ShC.sh g a.ms, ShC.sh g a.cap, ShC.sh g a.z, ShC.sh g a.v, ShC.sh g a.d0, ShC.sh g a.fin, ShC.sh g a.d1, ShC.sh g a.value⟩⟩

instance : Pr (Core.Layer Q) where
  ty := mkAppN (mkConst ``Core.Layer) #[tQ]
  dflt := mkAppN (mkConst ``Core.Layer.mk) (#[tQ] ++ #[Pr.dflt (Lc Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q))])
  toE a := return mkAppN (mkConst ``Core.Layer.mk) (#[tQ] ++ #[← Pr.toE a.claim, ← Pr.toE a.ep, ← Pr.toE a.ey, ← Pr.toE a.r])
  enc a k := Pr.enc a.r (Pr.enc a.ey (Pr.enc a.ep (Pr.enc a.claim (k))))

instance : Pr (Core.Bottom Q) where
  ty := mkAppN (mkConst ``Core.Bottom) #[tQ]
  dflt := mkAppN (mkConst ``Core.Bottom.mk) (#[tQ] ++ #[Pr.dflt (Core.Layer Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q))])
  toE a := return mkAppN (mkConst ``Core.Bottom.mk) (#[tQ] ++ #[← Pr.toE a.last, ← Pr.toE a.gam, ← Pr.toE a.cc, ← Pr.toE a.ands, ← Pr.toE a.own, ← Pr.toE a.scale])
  enc a k := Pr.enc a.scale (Pr.enc a.own (Pr.enc a.ands (Pr.enc a.cc (Pr.enc a.gam (Pr.enc a.last (k))))))

instance : Pr (Core.Front Q) where
  ty := mkAppN (mkConst ``Core.Front) #[tQ]
  dflt := mkAppN (mkConst ``Core.Front.mk) (#[tQ] ++ #[Pr.dflt (Lc Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q))])
  toE a := return mkAppN (mkConst ``Core.Front.mk) (#[tQ] ++ #[← Pr.toE a.claim, ← Pr.toE a.rho, ← Pr.toE a.ch, ← Pr.toE a.rx, ← Pr.toE a.rs, ← Pr.toE a.tau, ← Pr.toE a.m])
  enc a k := Pr.enc a.m (Pr.enc a.tau (Pr.enc a.rs (Pr.enc a.rx (Pr.enc a.ch (Pr.enc a.rho (Pr.enc a.claim (k)))))))

instance : Pr (Core.Tape Q) where
  ty := mkAppN (mkConst ``Core.Tape) #[tQ]
  dflt := mkAppN (mkConst ``Core.Tape.mk) (#[tQ] ++ #[Pr.dflt (List (Lc Q × Lc Q × Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (Lc Q), Pr.dflt (Lc Q), Pr.dflt (Opening.Drawn Q), Pr.dflt (List (Lc Q)), Pr.dflt (Opening.Drawn Q), Pr.dflt (Lc Q)])
  toE a := return mkAppN (mkConst ``Core.Tape.mk) (#[tQ] ++ #[← Pr.toE a.ms, ← Pr.toE a.cap, ← Pr.toE a.z, ← Pr.toE a.v, ← Pr.toE a.d0, ← Pr.toE a.fin, ← Pr.toE a.d1, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.d1 (Pr.enc a.fin (Pr.enc a.d0 (Pr.enc a.v (Pr.enc a.z (Pr.enc a.cap (Pr.enc a.ms (k))))))))

instance : Pr (Core.Out Q) where
  ty := mkAppN (mkConst ``Core.Out) #[tQ]
  dflt := mkAppN (mkConst ``Core.Out.mk) (#[tQ] ++ #[Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q) × Lc Q), Pr.dflt (Lc Q), Pr.dflt (Lc Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Opn Q)), Pr.dflt (Transcript.Tr Q)])
  toE a := return mkAppN (mkConst ``Core.Out.mk) (#[tQ] ++ #[← Pr.toE a.stmt, ← Pr.toE a.fresh, Pr.dflt (Lc Q), Pr.dflt (Lc Q), Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q)), Pr.dflt (List (Opn Q)), Pr.dflt (Transcript.Tr Q)])
  enc a k := Pr.enc a.fresh (Pr.enc a.stmt k)

instance {β : Type} [Pr β] : Pr (Rec.Child Q β) where
  ty := mkAppN (mkConst ``Rec.Child) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``Rec.Child.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt (List (Lc Q)), Pr.dflt (List (Lc Q) × Lc Q), Pr.dflt β])
  toE a := return mkAppN (mkConst ``Rec.Child.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE a.stmt, ← Pr.toE a.fresh, ← Pr.toE a.rest])
  enc a k := Pr.enc a.fresh (Pr.enc a.stmt k)

/-- The wrap reads the count of signers after the inner verifier, so its run keeps it. -/
instance : Zs (Top.Leaves Q (Opening.Out Q) × List (Nat × Q) × List (List (Nat × Q)) × Transcript.Tr Q) :=
  ⟨fun a => ({ a.1 with table := ⟨[], [], [], []⟩, wires := [], message := none }, a.2.1, [],
    { cap := [], msg := [], icap := [], drawn := a.2.2.2.drawn, log := a.2.2.2.log })⟩

end Cut
