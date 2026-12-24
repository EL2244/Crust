import Refine.Aggregate.Proof.Rounds.Base
import Refine.Aggregate.Proof.Std
import Rust.Std.SpecIter
namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak ControlFlow Rust

def wordOfLane (x : Lane) : U64 := ⟨x⟩
@[simp] theorem wordOfLane_bv (x : Lane) : U64.bv (wordOfLane x) = x := rfl
theorem eq_ok {α : Type} {m : Result α} {x : α} (h : m ⦃ y => y = x ⦄) : m = ok x := by
  obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists h
  exact e
theorem bind_eq {α β : Type} {m : Result α} {x : α} {k : α → Result β} {P : β → Prop} (h : m = ok x) (hk : WP.spec (k x) P) :
    WP.spec (m >>= k) P := by rw [h, bind_tc_ok]; exact hk
theorem index_eq (a : Array U64 25#usize) (i : Usize) (h : i.val < 25) :
    Array.index_usize a i = ok (wordOfLane (lane (st a) i.val)) := by
  have hi : i.val < a.val.length := by simpa using h
  rw [← lane_stOf _ _ _ hi]
  exact eq_ok (Array.index_usize_spec a i hi)
end Refine.Aggregate.Rounds
