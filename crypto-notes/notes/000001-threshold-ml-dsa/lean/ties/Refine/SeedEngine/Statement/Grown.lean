import Refine.SeedEngine.Statement.Runs
import Refine.SeedEngine.Statement.SafeRun
/-! # The plans that grow gives -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The programs that calls build after grow has given the plan P, where no call marks a wire of P as an output or names guards. -/
inductive Since (P : Plan) : Program → ℕ → Prop
  | start {c n} : Built c n → n + 1 < 2 ^ 31 → (grow c).1 = some P → Since P (grow c).2 (n + 1)
  | call {c n m} (x : Call) : Since P c n → x.Ok c → (∀ w, x = .first (.output w) → P.nodes.val.length ≤ w.val) →
      (∀ U lean, x ≠ .first (.guard U lean)) → n + x.cost c ≤ m →
      m < 2 ^ 31 → Since P (x.next c) m
  | within {c n m} (x : Call) : Since P c n → x.Ok c → (∀ w, x = .first (.output w) → P.nodes.val.length ≤ w.val) →
      (∀ U lean, x ≠ .first (.guard U lean)) → n + x.cost c < 2 ^ 31 →
      x.cost c ≤ m → n + x.adds c ≤ m → m < 2 ^ 31 → Since P (x.next c) m

/-- **Each plan of a run keeps the rules that a party needs, and later plans leave it unchanged.** This is Extends before round 1, where
no call marks an old wire as an output. That new places lie after the rounds that are past, that no new given wire, public vector or weight stands before the
last reply, and that each place has its line under a check before a step relies on it,
are duties of the caller. Not claimed: that no block serves two wires and that masks take all sets (Apart), and that each place has its
row and each row a check (Binds). Also not claimed: the rule on senders (Admitted), 3f + 1 members where checks do not fold, that a
check starts after the last Verdict (a duty of the caller, which the builder does not test), the slots in Panels,
and that a sealed place stays sealed. Seats gives the number of senders of a place, and Guarding.Ruled the rule on guards. -/
def Grown : Prop := (∀ c, May c .grow → ∀ P ∈ (grow c).1, Running P ∧ FlowRun P) ∧
  ∀ P c n, Since P c n → n + 1 < 2 ^ 31 → ∀ P' ∈ (grow c).1, Extends P' P 0

/-- **Each region of a run lies in its range,** from block 2^32 (4π + k) up to the next range. So regions of two classes or two positions
share no block, in one plan or in the plans of two programs. The bound on the size keeps a range under 2^32 blocks. The spare bytes for
refused strings are not counted. -/
def Ranged : Prop := Words64 → ∀ c, May c .grow → ∀ P ∈ (grow c).1, ∀ G ∈ P.regions.val, G.«name».2.val < 2 ^ 16 ∧
  2 ^ 32 * rangeOf G ≤ G.start.val ∧ G.start.val + blocksOf G.unit G.len.val ≤ 2 ^ 32 * (rangeOf G + 1)

end Refine.SeedEngine.Batch.Full
