import Refine.LargeEngine.Proof.Supply.Gather
import Refine.LargeEngine.Proof.Layout
import Refine.LargeEngine.Proof.Program.Mass
import Refine.LargeEngine.Proof.Ordered.Runs
/-! Steps on numbers and vectors, and sums under the mass of a plan. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply

section
variable [Fact Words64] (a b : Usize)
theorem mul_ok (h : a.val * b.val < 2 ^ 63) : (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ⦄ :=
  spec_mono (Usize.mul_spec (x := a) (y := b) (by rw [Calls.wide]; omega)) fun _ p => p
theorem add_ok (h : a.val + b.val < 2 ^ 63) : (a + b : Result Usize) ⦃ r => r.val = a.val + b.val ⦄ :=
  spec_mono (Usize.add_spec (x := a) (y := b) (by rw [Calls.wide]; omega)) fun _ p => p
theorem push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 63) : v.push x ⦃ r => r.val = v.val ++ [x] ⦄ :=
  Build.of_eq (Build.push_eq v x h) (Build.snoc_val x h)
omit [Fact Words64]
theorem sub_ok (h : b.val ≤ a.val) : (a - b : Result Usize) ⦃ r => r.val = a.val - b.val ⦄ :=
  spec_mono (Usize.sub_spec (x := a) (y := b) h) fun _ p => by omega
theorem div_ok (h : 0 < b.val) : (a / b : Result Usize) ⦃ r => r.val = a.val / b.val ⦄ :=
  spec_mono (Usize.div_spec a (y := b) (by omega)) fun _ p => p
theorem rem_ok (h : 0 < b.val) : (a % b : Result Usize) ⦃ r => r.val = a.val % b.val ⦄ :=
  spec_mono (Usize.rem_spec a (y := b) (by omega)) fun _ p => p
theorem ceil_ok (h : 0 < b.val) : core.num.Usize.div_ceil a b ⦃ r => r.val = upTo a.val b.val ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec a b h) fun _ p => p
theorem min_ok : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  by_cases h : b.val < a.val <;> simp [h] <;> omega
end
theorem node_ok (P : Plan) (i : Usize) (h : i.val < P.nodes.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node) P.nodes i = ok (nodeAt P i.val) := by
  rw [Build.idx _ _ h, Build.nodeAt_lt h]
theorem step_ok (P : Plan) (i : Usize) (h : i.val < P.steps.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) P.steps i = ok (stepAt P i.val) := by
  rw [Build.idx _ _ h, Build.stepAt_lt h]

theorem some_length (p : ℕ → Bool) (k : ℕ) : ((List.range k).filter p).length ≤ k := by
  simpa using List.length_filter_le p (List.range k)
theorem counts_le (P : Plan) : ((List.range P.nodes.val.length).map fun i => (nodeAt P i).count.val).sum ≤ mass P := by
  have e : (List.range P.nodes.val.length).map (nodeAt P) = P.nodes.val := List.ext_getElem (by simp) fun i h _ => by
    simpa using Build.nodeAt_lt (by simpa using h)
  have := List.sum_le_sum (l := P.nodes.val) (f := fun n => n.count.val) (g := fun n => n.count.val + named n.op + 1) fun _ _ => by omega
  rw [show (fun i => (nodeAt P i).count.val) = (fun n : program.Node => n.count.val) ∘ nodeAt P from rfl, ← List.map_map, e]
  unfold mass; omega
theorem lanes_le (P : Plan) : ((List.range P.steps.val.length).map fun i => (stepAt P i).count.val).sum ≤ mass P := by
  have e : (List.range P.steps.val.length).map (stepAt P) = P.steps.val := List.ext_getElem (by simp) fun i h _ => by
    simpa using Build.stepAt_lt (by simpa using h)
  have := List.sum_le_sum (l := P.steps.val) (f := fun n => n.count.val) (g := Build.weight) fun s _ => by
    have := Nat.mul_le_mul_right (s.count.val + 1) (show 1 ≤ s.form.products.val.length + 2 by omega)
    unfold Build.weight; omega
  have := Build.weights_le P
  rw [show (fun i => (stepAt P i).count.val) = (fun n : Step => n.count.val) ∘ stepAt P from rfl, ← List.map_map, e]
  omega
theorem filter_succ (p : ℕ → Bool) (k : ℕ) : (List.range (k + 1)).filter p = (List.range k).filter p ++ if p k then [k] else [] := by
  rw [List.range_succ, List.filter_append]
  by_cases h : p k <;> simp [h]

end Refine.LargeEngine.Proof.Places
