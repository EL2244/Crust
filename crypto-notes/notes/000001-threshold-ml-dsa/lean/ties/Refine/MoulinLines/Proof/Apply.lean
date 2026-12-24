import Refine.MoulinLines.Proof.Skew
import Refine.MoulinLines.Proof.Calls
/-! # The product with the mixer -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open paley
/-- One turn of a loop that joins x and out, place by place. -/
theorem join_spec (op : U64 → U64 → Result U64) (φ : Fp → Fp → Fp) (x : Slice U64) (v : alloc.vec.Vec U64) (i : Usize) {H : ℕ}
    {f g : ℕ → Fp} (ho : ∀ a b u w, Fp1 a u → Fp1 b w → op a b ⦃ r => Fp1 r (φ u w) ⦄) (hx : Fps x.val H f) (hi : i.val < H)
    (hv : Fps v.val H fun k => if k < i.val then φ (f k) (g k) else g k) (it : Circ.Span) : (do
      let a ← Slice.index_usize x i
      let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i
      let c ← op a b
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) v i
      ok (.cont (it, back c) : ControlFlow (Circ.Span × alloc.vec.Vec U64) (alloc.vec.Vec U64))) ⦃ r =>
    ∃ v' : alloc.vec.Vec U64, r = .cont (it, v') ∧ Fps v'.val H fun k => if k < i.val + 1 then φ (f k) (g k) else g k ⦄ := by
  have h1 := hx.1
  have h2 := hv.1
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have fb : Fp1 b (g i.val) := by simpa [hb] using hv.get (i := i.val) (by omega)
  refine spec_bind (ho a b _ _ (ha ▸ hx.get _) fb) fun c hc => ?_
  step as ⟨w, back, hw, hback⟩
  refine ⟨_, rfl, ?_⟩
  rw [hback, alloc.vec.Vec.set_val_eq]
  refine (hv.set i.val hc).congr fun k _ => ?_
  by_cases e : k = i.val
  · simp [e]
  · simp only [if_neg e, show k < i.val + 1 ↔ k < i.val by omega]

theorem joins_spec (x : Slice U64) (v : alloc.vec.Vec U64) (H : Usize) {f g : ℕ → Fp} (hx : Fps x.val H.val f)
    (hv : Fps v.val H.val g) : Paley.apply_loop ⟨0#usize, H⟩ x v ⦃ r => Fps (held r) H.val fun i => f i + g i ⦄ := by
  unfold Paley.apply_loop
  refine Circ.span_loop _ (fun i (s : alloc.vec.Vec U64) => Fps s.val H.val fun k => if k < i then f k + g k else g k) _ _ _ _
    (by simp) (hv.congr fun _ _ => by simp) (fun i it it' s _ hi e hs => ?_) fun it it' s e hs => ?_
  · simp only [Paley.apply_loop.body, e, secret_deref, secret_deref_mut, bind_tc_ok, uncurry_apply_pair]
    exact join_spec _ (· + ·) x s i (fun _ _ _ _ => Circ.add_spec _ _ _ _) hx hi hs it'
  · simp only [Paley.apply_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun i hi => if_pos hi⟩

theorem mixes (h64 : Words64) {U : Paley} {M : Profile} {n : ℕ} (h : Made U M.lines n) : Mixes M U := by
  refine ⟨h.order, fun x hl hx => ?_⟩
  have fx : Fps x.val M.lines (vals x.val) := (show x.val.length = M.lines from hl) ▸ hx.fps
  have key v hv := joins_spec x v U.order (g := fun i => ∑ j ∈ range M.lines, skewAt M.lines i j * vals x.val j) (h.order ▸ fx) hv
  rw [h.order] at key
  refine spec_bind (skew_spec h64 h x fx) fun v hv => spec_mono (key v hv) fun r hr => ?_
  convert fps_below hr using 2 with i
  simp [mixer_eq h.four, add_mul, sum_add_distrib, sum_range]
theorem apply_stops (U : Paley) (x : Slice U64) (r) (h : Paley.apply U x = ok r) : x.length = U.order.val :=
  (of_bind h).elim fun y e => by simpa using congrArg (·.val) (of_assert e.1).1
end Refine.MoulinLines
