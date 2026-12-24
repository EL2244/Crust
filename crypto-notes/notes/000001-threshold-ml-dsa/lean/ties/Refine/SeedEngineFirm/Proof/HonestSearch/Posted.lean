import Refine.SeedEngineFirm.Proof.HonestSearch.Frozen
import Refine.SeedEngineFirm.Proof.HonestSearch.Base
import Refine.SeedEngineFirm.Proof.Honest.Pair.Message
/-! # The state that sends a message -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}

/-- y is the prepared state that sends message done + 1 of the log, on the keys of o, and b holds its memory at the end. -/
structure Posted (b : Seen) (o : Own R) (log : ℕ → ℕ → Bytes) (y : Member) : Prop where
  same : y.plan = b.P ∧ y.me = o.me ∧ y.setup = o.setup ∧ y.g = b.views y.done ∧ y.done < rounds b.P
  crew : ∃ c ∈ y.crew, c.preparers.val = preparers b.P ∧ (∀ l, (keyList c.pairs)[l]! = o.pairs l) ∧
    o.covers = (nats c.sets.val).zip (keyList c.covers) ∧ c.covers.val.length = c.sets.val.length
  cut : ∃ w, let all := loads b.P (y.done + 1); ∀ i < all.length, all[i]!.senders.testBit o.me →
    ((log (y.done + 1) (rank b.P o.me)).drop (loadAt all i o.me)).take all[i]!.bytes = y.vector w all i
  told : ∀ p ∈ y.parted, (∀ j, (step b.P p).kind ≠ .Note j) →
    Batch.Proof.Wide.Told (deg b.P) (step b.P p).ring (step b.P p).count.val (y.part p)
  store : ∃ s, Stands b.P s y.mem
  there : ∀ p ∈ places b.P (y.done + 1), let s := step b.P p; Sends s o.me →
    (∀ f ∈ s.form, ∀ a ∈ Batch.reads f ++ dotWires s ++ nats s.parts.val, (y.mem.points a).There) ∧ ∀ a ∈ s.mask, (y.mem.points a.val).There
  frozen : ∃ d, y.done < d ∧ SeedEngineFirm.Proof.Bridge.Frozen b.P (y.done + 1) d y.mem b.x

end Refine.SeedEngineFirm.Dispute
