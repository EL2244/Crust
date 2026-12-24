import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Proof.Std
open aggregate_verify.table
namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify

theorem sort_keys_val {N : Usize} (v : alloc.vec.Vec (Array U64 N)) :
    terms.sort_keys v ⦃ r => r.val = v.val.mergeSort terms.keyLe ⦄ := by
  simp [terms.sort_keys]

@[step] theorem sort_keys_spec {N : Usize} (v : alloc.vec.Vec (Array U64 N)) :
    terms.sort_keys v ⦃ r => r.val.Perm v.val ⦄ := by
  simpa [terms.sort_keys] using List.mergeSort_perm _ _

end Refine.Aggregate.Load
