import Refine.SeedEngine.Proof.Run.Base
/-! # A run: the parts of a round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof

/-- m holds the parts v of the places l, their other senders, and a bound on the bytes of pads. -/
structure Gathered (x : Party) (l : List ℕ) (v : List Vec) (m : run.Mine) : Prop where
  places : nats m.places.val = l
  parts : m.parts.val.length = l.length ∧ v.length = l.length ∧ ∀ i (h : i < m.parts.val.length),
    IsPart (step x.plan l[i]!).ring (step x.plan l[i]!).count.val m.parts.val[i] v[i]!
  others : ∀ j, m.others.val.testBit j ↔ j ≠ x.me ∧ ∃ p ∈ l, Sends (step x.plan p) j
  room : m.room.val ≤ 1312 * (l.map fun p => (step x.plan p).count.val).sum
/-- x with more stars. -/
def more (x : Party) (l : List ((ℕ × ℕ) × Vec)) : Party := { x with mem.stars := x.mem.stars ++ l }

end Refine.SeedEngine.Batch.Proof
