import Refine.MoulinUnaided.Statement.Met
/-! # The calls that prepare a reference string -/
namespace Refine.MoulinUnaided.Wire
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc
open moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare
variable [X : Ext]
/-- From an expanded string c with at most 2^32 keys, each call gives an expanded string that passes the test of the sessions
of its kind. It refuses a key of another committee, indices that are no quorum of the committee, and a count of attempts other than
4, 8, …, 32. Key generation is for the sets 0, 5 and 6. The claim does not count the keys after a call, and says nothing of the string after a refusal. -/
def Lends : Prop := Wide → ∀ c, Engine.Expanded calls c → c.keys.val.length ≤ 2 ^ 32 →
  let After (k seed S) (c : crs.Crs) := Engine.Expanded calls c ∧ ∃ pl, Met.Placed pl k ∧ Stocks c pl.layout seed S
  (∀ d C, ComIs d C → C.set ∈ [0, 5, 6] → prepare_keygen c d ⦃ r => r.1 = .Ok () ∧ After .keygen none C.indices r.2 ⦄) ∧
  ∀ d C g G (v : Slice U8), ComIs d C → GroupIs g G → let S := nats v.val; let own := C.Quorum S ∧ G.committee = C.hash calls
    prepare_reshare c d g v ⦃ r => Ends (fun _ _ => After .reshare G.seed S r.2) r.1 (check .Task own) ⦄ ∧
    ∀ a : U8, prepare_batch c d g v a ⦃ r => Ends (fun _ _ => After (.batch (a.val / 4)) G.seed S r.2) r.1
      (check .Task (own ∧ 0 < a.val ∧ a.val ≤ 32 ∧ a.val % 4 = 0)) ⦄
end Refine.MoulinUnaided.Wire
