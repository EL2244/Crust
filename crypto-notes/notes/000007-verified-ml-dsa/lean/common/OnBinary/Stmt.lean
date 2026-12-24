import Processor.Time
import Processor.Clean
import Lang.StepsErased
/-! A bound on the work of a call. -/
namespace MlDsa.Processor
open Lang

/-- For every oracle and any four byte strings of at most 2^32 bytes, a call of p does at most n units of work, and so does its
erased run, as long as the words that it takes from outside fit the widths of their places. -/
def Quick (n : Nat) (p : Proc) : Prop :=
  ∀ O (ins : List Bytes), ins.length = 4 → (∀ b ∈ ins, b.length ≤ 2 ^ 32 ∧ ∀ x ∈ b, x < 256) →
    p.work O ins ≤ n ∧ ∀ words, p.erasedWork O ins words ≤ n
end MlDsa.Processor
