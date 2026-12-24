import Refine.GyreHelpedBatch.Statement.Values
import Refine.GyreHelped.Proof.Field
/-! # Draws from streams -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

variable [X : Streams] {s : X.Stream} {f : ℕ → Fq}
theorem Yields.draw (h : Yields X s f) : hash.uniform s ⦃ v s' => Is v (f 0) ∧ Yields X s' fun n => f (n + 1) ⦄ := by
  obtain ⟨σ, rfl, h⟩ := h
  refine WP.spec_mono (h 0) ?_
  rintro ⟨v, s'⟩ ⟨e, rfl⟩
  exact ⟨e, fun n => σ (n + 1), rfl, fun n => h (n + 1)⟩
/-- A draw from place `k` of `f`. -/
theorem Yields.next {k : ℕ} (h : Yields X s fun n => f (n + k)) :
    hash.uniform s ⦃ v s' => Is v (f k) ∧ Yields X s' fun n => f (n + (k + 1)) ⦄ := by
  refine WP.spec_mono h.draw ?_
  rintro ⟨v, s'⟩ ⟨e, y⟩
  refine ⟨by simpa using e, ?_⟩
  simpa only [Nat.add_assoc, Nat.add_comm 1 k] using y
theorem Yields.draws [Wide] (h : Yields X s f) (n : Usize) (hn : n.val < 2 ^ 32) : hash.uniforms s n ⦃ v s' =>
    Holds v.val ((List.range n.val).map f) ∧ Yields X s' fun i => f (i + n.val) ⦄ := by
  have := Wide.max
  unfold hash.uniforms hash.uniforms_loop
  refine index_loop _ (fun k (r : hash.Stream × alloc.vec.Vec U32) => Holds r.2.val ((List.range k).map f) ∧
    Yields X r.1 fun i => f (i + k)) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨g1, g2⟩
    have hl : o.val.length = i.val := by simpa using g1.length
    simp only [hash.uniforms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with Yields.next g2 as ⟨a, s', f1, f2⟩
    step with alloc.vec.Vec.push_spec o a (by omega) as ⟨o', ho⟩
    exact ⟨_, rfl, by rw [ho, List.range_succ, List.map_append]; exact g1.push f1, f2⟩
  · rintro it it' ⟨s, o⟩ e ⟨g1, g2⟩
    simp only [hash.uniforms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g1, g2⟩
end Refine.GyreHelpedBatch
