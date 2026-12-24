import PooledBatch.Statement.Lines
/-! # The prime of the pooled pick -/
namespace MirroredPick

/-- `P = 524,243 · 2^53 + 1`, the number of the batch proof, which `PooledBatch.TheField` says is prime. In this folder the name
hides `Common.P`. -/
abbrev P : ℕ := PooledBatch.P

instance : NeZero P := ⟨Nat.succ_ne_zero _⟩

end MirroredPick
