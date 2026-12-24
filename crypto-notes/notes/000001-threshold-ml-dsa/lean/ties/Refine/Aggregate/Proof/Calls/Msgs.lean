import Digest.Ring
import Refine.Aggregate.Proof.Messages.PairList
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Statement.Calls
open Refine.Aggregate.Messages

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop.Entries aggregate_verify

theorem exactly_of {M : Bytes} {r} (h : Messages.Made M r) : Exactly r (M.length ≤ 207) fun m => MessageOk m ∧ msgOf m = M := by
  cases r with
  | Ok m => exact h
  | Err _ => exact Nat.not_le.2 h

theorem made : Made
  | .pure ctx msg => WP.spec_mono (formed_new_spec ctx msg) fun _ h => exactly_of h
  | .hashed ctx f d => WP.spec_mono (prehashed_spec ctx f d) fun _ h => by
    have e : (Said.hashed ctx f d).text =
        1 :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ (oid f ++ bytes d.val)) := by
      cases f <;> simp [Said.text, oid]
    rw [e]
    exact exactly_of h

theorem filled : Filled := by
  intro T I ref inst it l hl hm
  have e : IndicesOk (l.map (·.1.val)) ↔ (l.map fun x => (x.1.val, msgOf x.2)) ≠ [] ∧
      ((l.map fun x => (x.1.val, msgOf x.2)).map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ l.map fun x => (x.1.val, msgOf x.2), p.1 < 16320 := by
    simp only [IndicesOk, List.map_map, Function.comp_def, List.forall_mem_map, ne_eq, List.map_eq_nil_iff]
  unfold pair_list.PairList.new
  refine WP.spec_mono (filled_spec ref inst it _ l hl hm (by simp [pair_list.ROOM])) fun r h => ?_
  cases r with
  | Ok s => exact ⟨e.1 h.1, h.2⟩
  | Err _ => exact fun x => h (e.2 x)

end Refine.Aggregate
