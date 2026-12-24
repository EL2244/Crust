import Refine.SeedEngine.Proof.Program.Finish.Small
/-! # Two rules that each call keeps: places have a round, and no line lies in a ring that serves checks alone -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c d : Program} {n : ℕ}

structure Fine (c : Program) : Prop where
  of : c.refused = false → Late c ∧ Outer c
theorem mem_snoc {α : Type} {v : alloc.vec.Vec α} {x y : α} (h : y ∈ (snoc v x).val) : y ∈ v.val ∨ y = x := by
  unfold snoc vec at h
  split at h
  · simpa using h
  · simp at h
namespace Fine
variable (h : Fine c)
include h
theorem same (e1 : d.plan.steps = c.plan.steps) (e2 : d.plan.lines = c.plan.lines) (e3 : d.refused = false → c.refused = false) : Fine d :=
  ⟨fun ok => by unfold Late Outer; rw [e1, e2]; exact h.of (e3 ok)⟩
theorem need (p : Prop) : Fine (need c p) := h.same rfl rfl fun e => ((Build.need_refused ..).1 e).1
theorem addNode (x : Node) : Fine (addNode x c).2 := h.same rfl rfl fun e => ((addNode_refused ..).1 e).1
theorem addShown (r k t b) : Fine (addShown r k t b c).2 := ⟨h.of⟩
theorem addStep (s : Step) : Fine (addStep s c).2 := ⟨fun ok =>
  let y := (addStep_refused ..).1 ok
  ⟨fun t ht => (mem_snoc ht).elim ((h.of y.1).1 t) fun e => e ▸ y.2.1, (h.of y.1).2⟩⟩
theorem addLine {r : Ring} (hr : c.refused = false → ¬ Inner r) (k f w u s i) : Fine (addLine r k f w u s i c) :=
  ⟨fun ok => ⟨(h.of ok).1, fun L hL => (mem_snoc hL).elim ((h.of ok).2 L) fun e => e ▸ hr ok⟩⟩
theorem drawnAs (u y r k t s b) : Fine (drawnAs u y r k t s b c).2 := h.same rfl rfl fun e => ((drawnAs_refused ..).1 e).1
theorem drawn (u y r k b) : Fine (drawn u y r k b c).2 := h.drawnAs ..
theorem apartAs (u r k s o t b) : Fine (apartAs u r k s o t b c).2 := h.same rfl rfl fun e => ((apartAs_refused ..).1 e).1
theorem second (w r b) : Fine (second w r b c).2 := by
  unfold Build.second; split
  exacts [h.addNode _, h]
theorem told (s : Step) : Fine (told s c).2 := (h.addShown ..).addStep _
theorem masked (s : Step) (y k) : Fine (masked s y k c).2 := by
  rw [Build.masked_eq]; exact (((h.drawn ..).addShown ..).addNode _).addStep _
theorem inSlotsAs (r k t b) (i : ℕ) : Fine (inSlotsAs c r k t b i).2 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [inSlotsAs_succ]; exact ih.apartAs ..
theorem call (x : Call) : Fine (x.next c) := by
  cases x <;> simp only [Call.next]
  case source => exact (h.need _).drawn ..
  case paired =>
    unfold Build.paired; dsimp only; split
    exacts [h.apartAs .., (h.apartAs ..).apartAs ..]
  case input => exact (h.need _).masked ..
  case keep f U t =>
    simp only [Build.keep]
    exact ((h.need _).masked ..).addLine (fun e => ((Build.need_refused ..).1 ((masked_refused ..).1 e).1).2.1.2.2.2.1) ..
  case «open» f U t => exact ((h.need _).told _).addLine (fun e => ((Build.need_refused ..).1 ((told_refused ..).1 e).1).2.2.2.2.1) ..
  case keepUnder f U t w =>
    simp only [Build.keepUnder, low, newNode_eq]
    refine ((((((h.need _).need _).addNode _).addShown ..).addNode _).addStep _).addLine (fun e => ?_) ..
    simp only [addStep_refused, addNode_refused, addShown_refused, Build.need_refused] at e
    exact e.1.1.1.1.2.1.2.2.2.1
  case loose => exact ((h.need _).drawn ..).addStep _
  case sum => exact h.told _
  case cut => exact (((h.need _).addShown ..).addShown ..).addStep _
  case claim f => exact (h.need _).addLine (fun e => ((Build.need_refused ..).1 e).2.2.2.2.1) ..
  case note => exact (h.need _).told _
  case sourceInAll => exact h.inSlotsAs ..
  case zeros => exact h.addNode _
  case sourceUp => exact (h.drawnAs ..).second ..
  case sourceDown => exact (h.drawnAs ..).second ..
  case sourceSmall => exact ((h.inSlotsAs ..).second ..).second ..
  case given | ofSet | xor | not | and | flip | concat | sumOf | low => exact (h.need _).addNode _
  case tie | numbers | checkRing | guard | «seal» => exact ⟨(h.need _).of⟩
  all_goals exact ⟨h.of⟩
end Fine
theorem fine_of (h : Built c n) : Fine c := by
  induction h with
  | new => exact ⟨fun _ => ⟨by simp [Late, Build.new], by simp [Outer, Build.new]⟩⟩
  | call x _ _ _ _ ih => exact ih.call x
  | pack _ _ ih => exact ⟨ih.of⟩

end Refine.SeedEngine.Batch.Build.Code
