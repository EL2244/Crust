import Refine.SeedEngine.Proof.Check.BatchBase
/-! # A line of small values -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}

/-- The weighted rows of a small line, with or without their products. -/
def rowSum (C : Checks R) (x : Mem) (products : Bool) (l : Line × List R) : R := ∑ i ∈ range l.1.count.val,
  rowWeight C l i * (plain C x l.1 i + if products then productsAt C x.points l.1 i else 0)
/-- The slot of a line. -/
def slotOf (L : Line) : ℕ := L.slot.elim 0 (·.val)
/-- The cell that it adds to. -/
def cellOf (alone : Bool) (L : Line) : ℕ := if alone then 0 else slotOf L

/-- An entry as numbers. -/
def view (e : check.Entry) : ℕ × ℕ × ℕ × ℕ := (e.left.val, e.right.val, e.group.val, e.weight.val)
/-- The entries of a line with n groups, whose first weight has the number a. -/
def entriesOf (L : Line) (n a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  L.form.products.val.flatMap fun p => (List.range n).map fun g => (p.1.val, p.2.val, g, a + g)
theorem entriesOf_length (L : Line) (n a : ℕ) : (entriesOf L n a).length = n * L.form.products.val.length := by
  simp [entriesOf, List.length_flatMap, Nat.mul_comm]

theorem add_groups_spec (n a : Usize) (v : alloc.vec.Vec check.Entry) (l r : Wire) (ha : a.val + n.val ≤ Usize.max)
    (hv : v.val.length + n.val ≤ Usize.max) : check.add_entries_loop0_loop0 ⟨0#usize, n⟩ a v l r ⦃ y =>
      y.val.map view = v.val.map view ++ (List.range n.val).map fun g => (l.val, r.val, g, a.val + g) ⦄ := by
  unfold check.add_entries_loop0_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec check.Entry) =>
    y.val.map view = v.val.map view ++ (List.range k).map fun g => (l.val, r.val, g, a.val + g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi ek hy
    have := congrArg List.length hy
    simp only [List.length_map, List.length_append, List.length_range] at this
    simp only [check.add_entries_loop0_loop0.body, ek, bind_tc_ok]
    step as ⟨c, ec⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [ez, List.map_append, hy, List.range_succ, List.map_append, List.append_assoc]
    simp [view, ec]
  · intro it it' y ek hy
    simp only [check.add_entries_loop0_loop0.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem add_entries_spec (L : Line) (n a : Usize) (v : alloc.vec.Vec check.Entry) (ha : a.val + n.val ≤ Usize.max)
    (hv : v.val.length + n.val * L.form.products.val.length ≤ Usize.max) :
    check.add_entries L n a v ⦃ y => y.val.map view = v.val.map view ++ entriesOf L n.val a.val ⦄ := by
  unfold check.add_entries check.add_entries_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec check.Entry) => y.val.map view = v.val.map view ++
    (L.form.products.val.take k).flatMap fun p => (List.range n.val).map fun g => (p.1.val, p.2.val, g, a.val + g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi ek hy
    have hi : i.val < L.form.products.val.length := by simpa using hi
    have := congrArg List.length hy
    simp only [List.length_map, List.length_append, List.length_range, List.length_flatMap, List.map_const', List.sum_replicate,
      List.length_take, smul_eq_mul, min_eq_left hi.le] at this
    have m : (i.val + 1) * n.val ≤ n.val * L.form.products.val.length := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi
    rw [Nat.succ_mul] at m
    simp only [check.add_entries_loop0.body, ek, bind_tc_ok]
    step as ⟨l, r, ep⟩
    step with add_groups_spec n a y l r ha (by omega) as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [ez, hy, List.take_succ_eq_append_getElem hi, List.flatMap_append, List.append_assoc, ← ep]
    simp
  · intro it it' y ek hy
    simp only [check.add_entries_loop0.body, ek, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [entriesOf] using hy

end Refine.SeedEngine.Batch.Check.Proof
