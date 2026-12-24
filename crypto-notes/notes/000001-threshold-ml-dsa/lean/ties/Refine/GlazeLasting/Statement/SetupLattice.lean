import Refine.GlazeLasting.Statement.SetupProgram
/-! # Party and coordinator of a set-up on the lattice engine -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (Runs Words64 text)
open Refine.MoulinUnaided.Wire (Seat Stocks calls)
open _root_.Moulin.Engine (Scene)

abbrev lattice [Ext] := moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lastingSetupAllowed
/-- **On the lattice engine**, with the plan and the trees of the text, each place has a scene and readings Is and At under which party and coordinator
start and take all bytes as the text does. The reference string of a round is an expanded one. -/
def OnLattice : Prop := ∀ [Ext], Words64 → ∀ q a, RequestIs q a → ∀ place < a.N, ∃ L, q.shape.layout = .ok L ∧
  ∃ (G : Moulin.Engine.Setup) (D : Scene G) (j : Moulin.Engine.Party G), a.Sits D j ⟨a.indices, place, some a.seed⟩ ∧
  let En := MoulinUnaided.Engine.lattice calls j D Ask.opened a.held; let ready c := Stocks c L (some a.seed) a.indices
  (∃ Is : setup.Run _ → Run' _ _ → Prop,
    (∀ c m μ (task : Slice U8) count fresh, IsMember m μ → μ.party = place → setup.Party.start lattice c m q task count fresh ⦃ r =>
      Alike (fun x y => text x.2 = y.1 ∧ ∃ s ∈ x.1.run, Is s y.2) r (Run'.start calls En (ready c) μ a (bytes task.val) count.val (bytes fresh.val)) ⦄) ∧
    (∀ c y, setup.Party.round lattice ⟨none⟩ c y = .ok (.Err (.Engine .OutOfTurn), ⟨none⟩)) ∧
    ∀ c s r (y : Slice U8), MoulinUnaided.Engine.Expanded calls c → Is s r → Runs (setup.Party.round lattice ⟨some s⟩ c y)
      (r.take calls En (a.plan MoulinUnaided.Met.read) Trees.grown Trees.text (ready c) (bytes y.val)).run fun x z => match z with
      | .ok z => (∃ step, x.1 = .Ok step ∧ StepIs step z.1) ∧ Option.Rel Is x.2.run z.2
      | .error e => x.1 = .Err e ∧ x.2.run = none) ∧
  ∃ At : setup.coordinator.Coordinator _ → Desk → Prop, let I := lattice.moulin_mpcengineEngineInst
    setup.coordinator.Coordinator.new I q ⦃ r => At r.1 (Desk.start En a).1 ∧ text r.2 = (Desk.start En a).2 ⦄ ∧ ∀ c d, At c d →
    (∀ i (y : Slice U8), c.take I i y ⦃ r => match d.take i.val (bytes y.val) with
      | .ok d' => r.1 = .Ok () ∧ At r.2 d' | .error e => r.1 = .Err e ∧ r.2 = c ⦄) ∧
    c.close I ⦃ r => match d.close calls En with
      | .ok (x, d') => (∃ y, r.1 = .Ok y ∧ owned y.1.val = x.1 ∧ y.2.map (bytes ·.val) = x.2) ∧ At r.2 d'
      | .error e => r.1 = .Err e ∧ r.2 = c ⦄
/-- It follows from the claims on any engine. -/
def OnLattice.Claim : Prop := (∀ [Ext], Words64 → Parties Trees.grown Trees.text) → (∀ [Ext], Desks) → OnLattice

end Refine.GlazeLasting.Setup
