import Refine.SeedEngine.Statement.Program
import Refine.SeedEngine.Statement.Runs
/-! # The plan of a batch with the calls of section 10 keeps the rules of a batch -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit

/-- No row, place or number escapes the check: each line lies in a ring that is checked, each place with a form has its row, each vector
of numbers has one dealer, its owner, and no line reads a last mask. -/
structure Binds (P : Plan) : Prop where
  rings : ∀ L ∈ P.lines.val, ∃ f ∈ P.folds.val,
    f.ring = if L.ring = .Bit ∨ L.ring = .K then .K else if ShortRing L.ring then .P26 else .F
  rows : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, ∃ L ∈ P.lines.val, L.form = f ∧ L.dot = s.dot ∧ L.parts = s.parts ∧ Build.Rowed s L
  dealers : ((dealers P).map (·.owner)).Nodup ∧ (∀ x ∈ P.numbers.val, ∃ d ∈ dealers P, d.owner = x.owner) ∧
    ∀ d ∈ dealers P, ∀ l, l ∈ nats d.numbers.val ↔ l < P.numbers.val.length ∧ (numbersAt P l).owner = d.owner
  last : ∀ f ∈ P.folds.val, ∀ a ∈ f.last, ∀ L ∈ P.lines.val, a.1.val ∉ lineWires L

/-- **finish** gives a plan with the rules of a batch (RunOk and FlowOk), and this plan keeps of the program what Build.Keeps lists. Not claimed for this plan: that no block
serves two wires, that masks take all sets (Apart), the rules Placed and Dealing, and the slots in Panels. Seats gives the number of
senders of a place, and Guarding.Ruled the rule on guards. -/
def Closes : Prop := ∀ c n, Built c n → ∀ P ∈ finish c, RunOk P ∧ FlowOk P ∧ Binds P ∧ Build.Keeps c P

end Refine.SeedEngine.Batch.Full
