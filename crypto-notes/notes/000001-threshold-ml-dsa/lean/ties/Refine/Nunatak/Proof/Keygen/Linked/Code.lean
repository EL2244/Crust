import Refine.Nunatak.Statement.KeygenBind
import Refine.Nunatak.Proof.Keygen.Top
import Refine.Nunatak.Proof.Keygen.Linked.Listed
/-! # The public calls pass on the state that advance gives -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak
open nunatak (Abort)

theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {b} (h : x >>= f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | div => simp at h
  | vis e k => simp at h
variable [nunatak.Ext] {x x' : nunatak.keygen.Keygen}
theorem round_eq (a : x.step.val ≠ 1) (b : x.step.val ≠ 2) (z) :
    nunatak.keygen.Keygen.round x z = nunatak.keygen.Keygen.advance x z := by
  unfold nunatak.keygen.Keygen.round
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
theorem bind_state {keys z b r} (e : nunatak.keygen.Keygen.bind x keys z = ok (.Ok (b, r))) :
    ∃ v, nunatak.keygen.Keygen.advance x z = ok (.Ok (b.state, v)) := by
  unfold nunatak.keygen.Keygen.bind at e
  split at e
  · simp at e
  obtain ⟨t, -, e⟩ := bind_inv e
  split at e
  swap; · simp at e
  obtain ⟨a, ea, e⟩ := bind_inv e
  rcases a with ⟨s, v⟩ | a
  · simp only [branch_ok, bind_tc_ok] at e
    obtain ⟨_, -, e⟩ := bind_inv e
    obtain ⟨_, -, e⟩ := bind_inv e
    obtain ⟨_, -, e⟩ := bind_inv e
    obtain ⟨_, -, e⟩ := bind_inv e
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at e
    exact ⟨v, by rw [ea, ← e.1]⟩
  · simp at e
theorem checked_state {y : nunatak.keygen.Bound} {f s : Slice U8} {r} (lf : 85 ≤ f.val.length ∧ f.val.length < 2 ^ 20)
    (ls : 85 ≤ s.val.length ∧ s.val.length < 2 ^ 20) (e : nunatak.keygen.Bound.checked y f s = ok (.Ok r)) {z : Slice U8}
    (hz : bytes z.val = 2 :: ((bytes f.val).drop 85 ++ (bytes s.val).drop 85)) : nunatak.keygen.Keygen.advance y.state z = ok (.Ok r) := by
  unfold nunatak.keygen.Bound.checked at e
  obtain ⟨⟨lo, hi⟩, -, e⟩ := bind_inv e
  obtain ⟨a, -, e⟩ := bind_inv e
  rcases a with a | a
  swap; · simp at e
  simp only [branch_ok, bind_tc_ok] at e
  obtain ⟨a, -, e⟩ := bind_inv e
  rcases a with a | a
  swap; · simp at e
  simp only [branch_ok, bind_tc_ok] at e
  have big := usize_big
  have hd : nunatak.keygen.HEAD = ok 85#usize := by
    unfold nunatak.keygen.HEAD nunatak.keygen.RUN
    obtain ⟨v, ev, p⟩ := spec_imp_exists (Usize.add_spec (x := 21#usize) (y := 64#usize) (by scalar_tac))
    rw [ev]; congr 1; scalar_tac
  have key : (do
      let input ← alloc.vec.Vec.push (alloc.vec.Vec.new U8) 2#u8
      let a ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) f { start := 85#usize }
      let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input a
      let b ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := 85#usize }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 b) ⦃ v => v.val = 2#u8 :: (f.val.drop 85 ++ s.val.drop 85) ⦄ := by
    step*
  obtain ⟨v, ev, pv⟩ := spec_imp_exists key
  have zv : alloc.vec.Vec.deref v = z := Slice.ext _ _ (bytes_injective (by
    rw [hz, Honest.deref_val', pv]; simp [bytes, List.map_drop]; rfl))
  rw [hd] at e
  simp only [bind_tc_ok] at e
  obtain ⟨_, e₁, ev⟩ := bind_inv ev
  obtain ⟨_, e₂, ev⟩ := bind_inv ev
  obtain ⟨_, e₃, ev⟩ := bind_inv ev
  obtain ⟨_, e₄, ev⟩ := bind_inv ev
  simpa only [e₁, e₂, e₃, e₄, ev, bind_tc_ok, zv] using e

end Refine.Nunatak.Keygen.Linked
