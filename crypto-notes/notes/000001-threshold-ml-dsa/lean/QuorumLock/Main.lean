import QuorumLock.Statement.Span
import QuorumLock.Statement.Hiding
import QuorumLock.Statement.Dealt
import QuorumLock.Statement.Opening
import QuorumLock.Proof.Span.Relation
import QuorumLock.Proof.Span.Slot
import QuorumLock.Proof.Hiding.Guarded
import QuorumLock.Proof.Hiding.Columns
import QuorumLock.Proof.Opening.Exists
import QuorumLock.Proof.Opening.Keys
import QuorumLock.Proof.Opening.Programs
/-! # The top theorems on the quorum lock -/
namespace QuorumLock

theorem relation_unlikely : RelationBound := relation_bound
theorem rows_do_not_add_up : SlotBound := span_slot
theorem sum_at_field : SumBound := span_sum
theorem lock_hides : Hiding := hiding_core
theorem lock_hides_one_count : HidingOneCount := hiding_one_count_core
theorem lock_hides_dealt : HidingDealt := hiding_dealt_core
theorem loss_at_field : LossAtField := loss_at_field_core
theorem payloads_hidden : PayloadsHidden := payloads_guarded_core
theorem payloads_hidden_by_count : PayloadsHiddenByCount := payloads_hidden_core
theorem columns_open : ColumnsOpen := columns_open_core

namespace Opening
theorem quorum_opens : QuorumOpens := fun _ _ _ _ _ hT J x c hJ hx => interp_true hT J hJ x hx c
theorem finds_keys : FindsKeys := finds_keys_local
theorem run_exists : RunExists := fun _ _ rej _ T r0 => exists_run rej T r0
theorem honest_rows_stand : HonestRowsStand := fun _ _ _ _ _ _ => honest_rejected
theorem checks_bind : ChecksBind := checks_bind_core
end Opening

end QuorumLock
