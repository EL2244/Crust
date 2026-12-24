import Refine.Freshet.Witness.Honest.Packs
import Refine.Freshet.Witness.Honest.Locks
import Refine.Freshet.Witness.View.Votes
/-! # The parts of a holding in an honest run -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical View
open Refine.RangeKeys (range_map_get)
open Refine.RangeKeys.Spec (Vals cut)
variable {R : Run}

theorem nonce_eq (h : R.Fair) (L : R.Lays) {v : ℕ} (hv : v < R.supply) (l : ℕ) :
    (R.planEchoed l).nonce R.O R.g v = .ofFn (R.nonceShare v l) := by
  rw [PlanEchoed.nonce, Run.nonceShare, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine congrArg List.ofFn (Finset.sum_congr rfl fun j hj => ?_)
  have e : (R.planEchoed l).earlier.earlier.held.high[(R.spot v j).1 - 1]! = R.high (R.spot v j).1 l :=
    on_mem h.rising _ _ (L.spot v hv j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).1
  rw [← e]; rfl
variable [Lock]
def Run.parts (R : Run) (l : ℕ) : Parts R.table.s where
  seed := R.own l
  key κ := R.keyShare κ l
  nonce p := if p < R.supply then R.nonceShare p l else 0
  row p k := (R.trueRows l).map (ofVals · (36 * p + 9 * k))
  column p k := R.base.map fun b => ofVals (cut (R.low b l) (R.sh.locksAt R.g) (36 * R.sh.views)) (36 * p + 9 * k)
theorem parts_fit (h : R.Fair) (L : R.Lays) (l : ℕ) : Parts.Fit (T := R.table) (R.parts l) :=
  ⟨h.ok, List.length_ofFn, List.length_ofFn, fun _ _ => (List.length_map _).trans ((List.length_map _).trans List.length_range),
    fun _ _ => (List.length_map _).trans L.base.2.1⟩
theorem holding_eq (h : R.Fair) (L : R.Lays) (T : R.Tables) (l : ℕ) :
    (R.done l).holding = Parts.bytes (T := R.table) (R.parts l) l := by
  rw [Parts.bytes, Parts.keys, T.table.2.2.2]
  refine congrArg (holdingHead l R.table.tab (R.own l) (R.keyShares l) ++ ·) (List.flatMap_congr (l := List.range R.sh.views) fun p hp => ?_)
  have hp : p < R.sh.views := List.mem_range.1 hp
  have four {α : Type} (f : ℕ → List α) : (List.range 4).flatMap f = (List.finRange 4).flatMap fun k : Fin 4 => f k.val := rfl
  have cols : rowsAt (R.final l).columns (R.final l).base = R.base.map fun b => cut (R.low b l) (R.sh.locksAt R.g) (36 * R.sh.views) :=
    List.map_congr_left fun b hb => on_mem L.base.1 _ _ hb
  rw [Opened.record, Parts.record, cols, four, four]
  simp only [List.map_map]
  refine congrArg (_ ++ Refine.RangeKeys.Spec.pack ·) ?_
  have r := T.reads p hp
  by_cases c : p < R.supply
  · rw [if_pos c] at r
    rw [r.1, r.2.1, if_neg r.2.2]
    exact ((range_map_get _ c).trans (nonce_eq h L c l)).trans (congrArg List.ofFn (if_pos c).symm)
  · rw [if_neg c] at r
    rw [if_pos r, show (R.parts l).nonce p = 0 from if_neg c, Setting.width, Nat.mul_comm]
    exact (List.ofFn_const ..).symm

end Refine.Freshet.Prepare.Honest
