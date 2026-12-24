import Refine.GlazeSamples.Statement.Shape
/-! # The program of a set-up on the engine (section 5 of specs/glaze-lasting-samples.md)

The program and its plan are those of the lasting key, on the shape of this crate. -/
noncomputable section
namespace Refine.GlazeSamples.Plan
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open GlazeLasting (Alike)
open GlazeLasting.Setup (Ask Kept Weighs)
open MoulinUnaided (Stores)
open MoulinUnaided.Wire (Began Begins Box Engine Holding Holds Seat Wide)
variable [Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L : moulin_mpc.layout.Layout}

def KeptIs (a : Ask) (least : Bool) (k : setup.program.Kept) (x : Kept) : Prop := Holding k.v.val x.v ∧ x.v.length = 143360 ∧ Stores k.row least x.row ∧
  List.Forall₂ (Holding ·.val ·) k.handed.val x.handed ∧ x.handed.map List.length = (List.range a.N).map a.handed
/-- The program p awaits the sums of round 4, and m then keeps what next says. -/
def Awaited (B : Box I L En σ) (s : setup.shape.Shape) (a : Ask) (least : Bool) (p : moulin_mpc.program.Program) (m : setup.program.Made)
    (next : List Glaze.F → Kept × ω) : Prop := ∀ (y : Slice U64) v, Holding y.val v → v.length = 143360 + 3 * 8203 →
  p.receive y ⦃ p' => B.Weighed p' (next v).2 ∧ m.keep s p' ⦃ k => KeptIs a least k (next v).1 ⦄ ⦄
/-- open and keep follow the plan, on the layout of the box. -/
def Stages (B : Box I L En σ) (s : setup.shape.Shape) (a : Ask) (plan : GlazeLasting.Setup.Plan ω) : Prop := Begins L B.nf ∧ L.tosses.val = 3 ∧
  ∀ p fresh products least y z o, Began L p (some (fresh, least)) → Holds B.nf B.np En.shown.length (some (fresh, products, least)) y z o →
    p.take_products y z ⦃ p => setup.program.«open» s p ⦃ r => Alike (fun m x => x.1.length = 143360 + 3 * 8203 ∧
      r.2.pending ⦃ v => Holding v.val x.1 ⦄ ∧ Awaited B s a least r.2 m x.2) r.1 (plan fresh products least o) ⦄ ⦄

/-- **The calls of setup/program.rs follow the plan of the lasting key**, for any engine that meets Box and reads the final check's combination from what
Weighs gives. -/
def Claim : Prop := ∀ [Ext], Wide → ∀ s a L, ShapeIs s a → s.layout = ok L →
  ∀ (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) σ read (B : Box I L En σ),
    (∀ p seen, Weighs a p seen → B.Weighed p (read seen)) → Stages B s a (a.plan read)
end Refine.GlazeSamples.Plan
