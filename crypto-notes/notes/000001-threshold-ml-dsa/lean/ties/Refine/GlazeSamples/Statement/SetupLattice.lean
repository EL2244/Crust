import Refine.GlazeSamples.Statement.SetupParty
import Refine.GlazeLasting.Statement.SetupProgram
import Refine.GlazeLasting.Statement.SetupStart
/-! # Party and coordinator of a set-up on the lattice engine -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Glaze (Runs Words64 text)
open GlazeLasting (Alike IsMember)
open GlazeLasting.Setup (Ask Desk)
open GlazeLasting.Trees (grown)
open MoulinUnaided.Wire (Box Engine Seat Stocks calls encode)
open _root_.Moulin.Engine (Scene)

abbrev lattice [Ext] := moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lasting_samplesSetupAllowed
/-- **expand** keeps a reference string expanded with all that it held, and makes it pass the test of the set-up. -/
def Expands [Ext] : Prop := Words64 → ∀ q a L c, RequestIs q a → q.shape.layout = .ok L → MoulinUnaided.Engine.Expanded calls c → c.keys.val.length < 2 ^ 63 →
  q.expand c ⦃ d => MoulinUnaided.Engine.Expanded calls d ∧ Stocks d L (some a.seed) a.indices ∧ (∀ L s S, Stocks c L s S → Stocks d L s S) ∧
    d.keys.val.length ≤ c.keys.val.length + 128 ⦄
/-- **On the lattice engine**, with the plan, the trees and step 6 of the text, each place has a scene and readings Is and At under which party and
coordinator start and take all bytes as the text does. The reference string of a round is an expanded one. -/
def OnLattice : Prop := ∀ [Ext], Words64 → ∀ q a, RequestIs q a → ∀ place < a.N, ∃ L, q.shape.layout = .ok L ∧
  ∃ (G : Moulin.Engine.Setup) (D : Scene G) (j : Moulin.Engine.Party G), a.Sits D j ⟨a.indices, place, some a.seed⟩ ∧
  let En := MoulinUnaided.Engine.lattice calls j D Ask.opened a.held; let ready c := Stocks c L (some a.seed) a.indices
  (∃ Is : setup.Run _ → Run _ _ → Prop,
    (∀ c m μ (task : Slice U8) count fresh, IsMember m μ → μ.party = place → setup.Party.start lattice c m q task count fresh ⦃ r =>
      Alike (fun x y => text x.2 = y.1 ∧ ∃ s ∈ x.1.run, Is s y.2) r (Run.start calls En (ready c) μ a (bytes task.val) count.val (bytes fresh.val)) ⦄) ∧
    (∀ c y, setup.Party.round lattice ⟨none⟩ c y = .ok (.Err (.Engine .OutOfTurn), ⟨none⟩)) ∧
    ∀ c s r (y : Slice U8), MoulinUnaided.Engine.Expanded calls c → Is s r → Runs (setup.Party.round lattice ⟨some s⟩ c y)
      (r.take calls En (a.plan MoulinUnaided.Met.read) grown (Keys.spelled grown) (ready c) (bytes y.val)).run fun x z => match z with
      | .ok z => (∃ step, x.1 = .Ok step ∧ StepIs step z.1) ∧ Option.Rel Is x.2.run z.2
      | .error e => x.1 = .Err e ∧ x.2.run = none) ∧
  ∃ At : setup.coordinator.Coordinator _ → Desk → Prop, let I := lattice.moulin_mpcengineEngineInst
    setup.coordinator.Coordinator.new I q ⦃ r => At r.1 (start En a).1 ∧ text r.2 = (start En a).2 ⦄ ∧ ∀ c d, At c d →
    (∀ i (y : Slice U8), c.take I i y ⦃ r => match take d i.val (bytes y.val) with
      | .ok d' => r.1 = .Ok () ∧ At r.2 d' | .error e => r.1 = .Err e ∧ r.2 = c ⦄) ∧
    c.close I ⦃ r => match close calls En d with
      | .ok (x, d') => (∃ y, r.1 = .Ok y ∧ owned y.1.val = x.1 ∧ y.2.map (bytes ·.val) = x.2) ∧ At r.2 d'
      | .error e => r.1 = .Err e ∧ r.2 = c ⦄
/-- It follows from the claims on any engine. -/
def OnLattice.Claim : Prop := (∀ [Ext], Words64 → Parties grown (Keys.spelled grown)) → (∀ [Ext], Desks) → OnLattice
/-- **A start passes.** Some member fits some request. For each such pair, each count below 1,024 and fresh bytes that are not all zero, the text starts on the
task and on a reference string that expand gives, and the text's coordinator takes the first message. Where Parties holds, the code on the lattice engine
sends that message and holds a run that reads as the text's. -/
def Starts : Prop := ∀ [Ext], Words64 → (∃ q a m μ, RequestIs q a ∧ IsMember m μ ∧ a.Has μ) ∧
  ∀ q a m μ (count : U64) (fresh : Std.Array U8 64#usize), RequestIs q a → IsMember m μ → a.Has μ → count.val < 1024 → (∃ y ∈ bytes fresh.val, y ≠ 0) →
  let σ : Seat := ⟨a.indices, μ.party, some a.seed⟩
  ∃ (ε ω : Type) (En : Engine ε ω) (L : _) (B : Box lattice.moulin_mpcengineEngineInst L En σ) (c₀ c : _) (y₀ : Slice U8) (y : _),
    q.shape.layout = .ok L ∧ MoulinUnaided.Engine.Expanded calls c₀ ∧ q.expand c₀ = .ok c ∧ B.Ready c ∧ bytes y₀.val = encode (task a) ∧
    Run.start calls En (Stocks c L σ.crs σ.signers) μ a (bytes y₀.val) count.val (bytes fresh.val) = .ok y ∧ y.2.round = 0 ∧
    (∃ d, take (start En a).1 μ.party y.1 = .ok d) ∧
    ∀ G K, Parties G K → ∃ x s, setup.Party.start lattice c m q y₀ count fresh = .ok (.Ok x) ∧ text x.2 = y.1 ∧ x.1.run = some s ∧ RunIs B s y.2

end Refine.GlazeSamples.Setup
