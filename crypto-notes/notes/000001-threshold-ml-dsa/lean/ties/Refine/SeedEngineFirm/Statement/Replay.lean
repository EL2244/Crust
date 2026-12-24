import Refine.SeedEngineFirm.Statement.Slots
import Refine.SeedEngineFirm.Statement.Trace
import Rust.SeedEngineDispute.Funs
/-! # The check and the link of a dead batch once more -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last)
namespace Slots
variable {R T : Type} [CommRing R] (C : Field R T) (P : Plan)

def IsReplay (r : check.trace.Replay) (y : Replay R) : Prop := C.Holds r.first y.first ∧ C.Holds r.x y.x ∧ C.Holds r.y y.y ∧
  List.Forall₂ C.Holds r.levels.val y.levels ∧ C.Holds r.rows y.rows ∧ C.Holds r.terms y.terms
/-- The calls of check/trace.rs in one ring, on a batch that has passed all levels. -/
def ReplaysOn (B : check.Big T) : Prop := ∀ t, TestOk C P t → ∀ (views : Slice (Array U8 64#usize)) without,
  t.weighed.val + t.levels.val.length < views.val.length →
  (∀ step : Usize, step.val ≤ t.levels.val.length → check.trace.stream t step views without ⦃ st => Gives st (coins t views 0 step.val) 0 ⦄) ∧
  (∀ w j, weights C P t (coins t views 0 0) 0 = some (w, j) → check.trace.public B P t views without ⦃ a b =>
    C.Are a.val w ∧ nats b.val = (List.range (order t).length).map (before C P t) ⦄) ∧
  ∀ s x (σ : ℕ → Claims R) (me : Usize) gap y, Stands P s x → RowsThere P t x → (∀ l < t.levels.val.length, KeptThere P t x l) →
    BlindsThere P t x → Passed C t views 0 → (∀ l ≤ t.levels.val.length, after C P t x views 0 false l = some (σ l)) →
    me.val < P.terms.n.val → C.Holds gap y ∨ gap = .None ∧ y = [] →
    check.trace.replay P t (s, gap) views (me, without) ⦃ r => IsReplay C r (replay C P t x σ me.val y) ⦄

end Slots

/-- **The calls of check/trace.rs.** -/
def Replays : Prop := Words64 → ∀ P, Slots.ReplaysOn fieldK P k.K.Insts.Seed_engineCheckBig ∧
  Slots.ReplaysOn fieldF P fq.F.Insts.Seed_engineCheckBig ∧ Slots.ReplaysOn fieldP P fp.P.Insts.Seed_engineCheckBig ∧
  ∀ n, 1 ≤ n → n ≤ 32 → Slots.ReplaysOn (fieldL (deg P) n) P lam.Lam.Insts.Seed_engineCheckBig

namespace Trace
variable (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo)
/-- The code holds the weights y and the powers of the second coin. -/
def IsTrace (c : link.trace.Trace) : Prop :=
  IsLinked P c.state y ∧ y.coin = none ∧ y.weights.length = P.ties.val.length ∧ Expanded P y g χ c.powers
def IsSpread (r : alloc.vec.Vec (Wire × alloc.vec.Vec k.K) × k.K) (z : Spread) : Prop :=
  r.1.val.map (fun a => (a.1.val, elsK a.2.val)) = z.1 ∧ elK r.2 = z.2
end Trace

/-- **The calls of link/trace.rs.** -/
def Traces : Prop := ∀ (X : Ext) aes, Aes X aes → Words64 → ∀ P (s : store.Store) x, Trace.Reads P x → Shows P s.publics.val x.publics →
  (∀ (rid g : Array U8 64#usize) without y χ, Trace.drawn P x (bytes rid.val) = some (y, χ) →
    link.trace.Trace.new P rid g s without ⦃ c => Trace.IsTrace P y (bytes g.val) χ c ⦄) ∧
  ∀ c y g χ, Trace.IsTrace P y g χ c →
    (∀ i : Usize, i.val < P.ties.val.length → link.trace.Trace.weights c i ⦃ r => r.val.map (nats ·.val) = y.weights[i.val]! ⦄) ∧
    ∀ (w : Wire) (i : Usize), i.val < (node P w.val).count.val → link.trace.Trace.lane c P s w i ⦃ r =>
      Option.Rel (Trace.IsSpread · ·) r (Trace.lane P y g χ x w.val i.val) ⦄

end Refine.SeedEngineFirm
