import Refine.GyreHelpedBatch.Statement.Engine
import Refine.GyreHelpedBatch.Statement.Check
import Refine.GyreHelpedBatch.Statement.Pack
import Refine.GyreHelpedBatch.Proof.Coin
import Refine.GyreHelpedBatch.Proof.Stream
import Refine.GyreHelpedBatch.Proof.Shows
import Refine.GyreHelped.Proof.Links
/-! # What a helper keeps through a batch -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles) {g : Geometry} {α P : Type} (w : Part g α) (y : Helper g)
/-- The fields that no step of a running batch changes. -/
structure Core (x : engine.Helper P) : Prop where
  valid : Valid g
  id : x.id.val = w.me
  m : x.m.val = g.M
  shape : nats x.shape.val = [g.M, g.h, g.κ]
  keys : Strings x.keys.val (ofFn w.key)
  kid : bytes x.kid.val = w.kid
  task : bytes x.task.val = w.task
  nonce : bytes x.nonce.val = w.nonce O
  view : IsView g.κ x.view (helperPt w.me)
/-- The name of the batch and the digest. -/
structure Named (x : engine.Helper P) : Prop where
  rid : bytes x.rid.val = y.rid
  dg : bytes x.dg.val = y.dg
/-- The crate's log against the model's: the same pairs, and the same gap between result and low part. -/
def Logged {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) (l : List (Show Fq × Fq)) (log : List (Show Fq × (Fin κ → Fq))) : Prop :=
  List.Forall₂ (fun a b => a.1.pairs = b.1.pairs ∧ a.2 - a.1.lin = pub b.2 - b.1.lin) l log

theorem wipe32 (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v =
    ok (alloc.vec.Vec.new U32) := wipe_list (d := 0#u32) (fun _ => rfl) v
theorem wipeCoins (v : alloc.vec.Vec (extension.Ext 16#usize)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) v = ok (alloc.vec.Vec.new _) :=
  wipe_list (d := Array.repeat 16#usize 0#u32) (fun _ => rfl) v
theorem Valid.bounds (h : Valid g) : 1 ≤ g.κ ∧ g.κ ≤ 128 ∧ 2 ≤ g.M ∧ g.M ≤ 128 ∧ g.h < g.M := by
  obtain ⟨⟨a, b, c, d⟩, e, f⟩ := h
  unfold Geometry.D₀ at c
  omega
theorem IsGeometry.sizes {x : pack.Geometry} (h : IsGeometry x g) : x.m.val = g.M ∧ x.h.val = g.h ∧ x.k.val = g.κ ∧ x.d.val = g.D₀ := by
  simpa [nats] using h.shape
end Refine.GyreHelpedBatch
