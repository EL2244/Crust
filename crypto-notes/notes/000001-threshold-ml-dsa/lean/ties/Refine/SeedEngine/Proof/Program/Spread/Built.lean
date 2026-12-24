import Refine.SeedEngine.Proof.Program.Closed.Stages
import Refine.SeedEngine.Proof.Program.Cut
import Refine.SeedEngine.Proof.Program.Placing
/-! # What the programs of Spread keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build hiding Built May finish outside check checked closed levelsOf Splits
open Code (mem_snoc Evenly Fine)
variable {c d : Program} {n : ℕ}

/-- Lines have a slot, and no place lies in a ring that serves checks alone. -/
structure Outward (c : Program) : Prop where
  lines : ∀ L ∈ c.plan.lines.val, L.slot.isSome
  steps : c.refused = false → Outer c
namespace Outward
variable (h : Outward c)
include h
theorem same (e1 : d.plan.steps = c.plan.steps) (e2 : d.plan.lines = c.plan.lines) (e3 : d.refused = false → c.refused = false) : Outward d :=
  ⟨e2 ▸ h.1, fun ok => by unfold Outer; rw [e1]; exact h.2 (e3 ok)⟩
theorem need (p : Prop) : Outward (Build.need c p) := h.same rfl rfl fun e => ((need_refused ..).1 e).1
theorem addNode (x : Node) : Outward (addNode x c).2 := h.same rfl rfl fun e => ((addNode_refused ..).1 e).1
theorem addShown (r k t b) : Outward (addShown r k t b c).2 := ⟨h.1, h.2⟩
theorem addStep {s : Step} (hs : c.refused = false → ¬ Build.Inner s.ring) : Outward (addStep s c).2 := ⟨h.1, fun ok =>
  let y := (addStep_refused ..).1 ok
  fun t ht => (mem_snoc ht).elim (h.2 y.1 t) fun e => e ▸ hs y.1⟩
theorem addLine (r k f w u s i) : Outward (addLine r k f w u (some s) i c) :=
  ⟨fun L hL => (mem_snoc hL).elim (h.1 L) fun e => e ▸ rfl, h.2⟩
theorem drawnAs (u y r k t s b) : Outward (drawnAs u y r k t s b c).2 := h.same rfl rfl fun e => ((drawnAs_refused ..).1 e).1
theorem apartAs (u r k s o t b) : Outward (apartAs u r k s o t b c).2 := h.same rfl rfl fun e => ((apartAs_refused ..).1 e).1
theorem second (w r b) : Outward (second w r b c).2 := by
  unfold Build.second; split
  exacts [h.addNode _, h]
theorem told {s : Step} (hs : c.refused = false → ¬ Build.Inner s.ring) : Outward (told s c).2 := (h.addShown ..).addStep hs
theorem masked {s : Step} (hs : c.refused = false → ¬ Build.Inner s.ring) (y k) : Outward (Build.masked s y k c).2 := by
  rw [Build.masked_eq]
  have a : Outward (Build.drawn .Mask y s.ring s.count false c).2 := h.drawnAs ..
  have b (e : (Build.drawn .Mask y s.ring s.count false c).2.refused = false) := hs ((drawn_refused ..).1 e).1
  generalize Build.drawn .Mask y s.ring s.count false c = x at *
  exact ((a.addShown ..).addNode _).addStep fun e => b ((addNode_refused ..).1 e).1
theorem inSlotsAs (r k t b) (i : ℕ) : Outward (inSlotsAs c r k t b i).2 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [inSlotsAs_succ]; exact ih.apartAs ..
theorem call (x : Call) : Outward (x.next c) := by
  have r : ¬ Build.Inner .Residue := by simp [Build.Inner]
  cases x <;> simp only [Call.next]
  case source => exact (h.need _).drawnAs ..
  case paired =>
    unfold Build.paired; dsimp only; split
    exacts [h.apartAs .., (h.apartAs ..).apartAs ..]
  case input => exact (h.need _).masked (fun e => not_inner (((need_refused ..).1 e).2.imp id .inl)) ..
  case keep f U t =>
    simp only [Build.keep]
    exact ((h.need _).masked (fun e => ((need_refused ..).1 e).2.1.2.2.2.1) ..).addLine ..
  case «open» f U t => exact ((h.need _).told fun e => ((need_refused ..).1 e).2.2.2.2.1).addLine ..
  case keepUnder f U t w =>
    exact ((((((h.need (UnderOk c f U t w)).need _).addNode _).addShown ..).addNode _).addStep fun e => ((need_refused ..).1 ((need_refused ..).1
      ((addNode_refused ..).1 ((addNode_refused ..).1 e).1).1).1).2.1.2.2.2.1).addLine ..
  case loose => exact ((h.need _).drawnAs ..).addStep fun e => not_inner (.inr (.inr ((need_refused ..).1 ((drawn_refused ..).1 e).1).2.1))
  case sum => exact h.told fun _ => r
  case cut => exact (((h.need _).addShown ..).addShown ..).addStep fun _ => r
  case claim f => exact (h.need _).addLine ..
  case note => exact (h.need _).told fun _ => r
  case sourceInAll => exact h.inSlotsAs ..
  case zeros => exact h.addNode _
  case sourceUp => exact (h.drawnAs ..).second ..
  case sourceDown => exact (h.drawnAs ..).second ..
  case sourceSmall => exact ((h.inSlotsAs ..).second ..).second ..
  case given | ofSet | xor | not | and | flip | concat | sumOf | low => exact (h.need _).addNode _
  case tie | numbers | checkRing | guard | «seal» => exact ⟨h.1, (h.need _).2⟩
  all_goals exact ⟨h.1, h.2⟩
end Outward

/-- All that finish needs of a program. -/
structure Ready (c : Program) (n : ℕ) : Prop where
  inv : Inv c n
  unclosed : Unclosed c
  zoned : c.refused = false → Zoned c.plan
  outward : Outward c
  fine : Fine c
  even : Evenly c.hides c.plan.covered True False c
theorem Ready.flags (h : Ready c n) (s : Sound d n) (a b r p) (e : d = { c with hides := a, plan.covered := b, refused := r, packs := p })
    (ok : r = false → c.refused = false) : Ready d n := by
  subst e
  refine ⟨⟨s, fun x => ?_⟩, h.unclosed, fun x => (h.zoned (ok x)).of_eq rfl rfl, ⟨h.outward.1, fun x => h.outward.2 (ok x)⟩,
    ⟨fun x => h.fine.of (ok x)⟩, ⟨rfl, rfl, h.even.3, h.even.4, nofun⟩⟩
  obtain ⟨g, r⟩ := h.inv.2 (ok x)
  exact ⟨⟨g.parties, g.nodes, g.steps, g.regions, g.order, g.owned, g.shown, g.masks, g.second⟩, r.lines, r.forms, r.ties, r.numbers⟩
theorem Built.ready (h : Built c n) : Ready c n := by
  induction h with
  | new t p m ht hm =>
    refine ⟨⟨(Built.new t p m ht hm).sound, fun ok => ?_⟩, ⟨rfl, vec_nil, by simp [Build.new]⟩, fun _ => ?_,
      ⟨by simp [Build.new], fun _ => by simp [Outer, Build.new]⟩,
      ⟨fun _ => ⟨by simp [Code.Late, Build.new], by simp [Code.Outer, Build.new]⟩⟩, Code.even_new t p nofun⟩
    · have y : _ ∧ _ := of_decide_eq_true (by simpa only [Build.new, Bool.not_eq_false'] using ok)
      obtain ⟨y1, y2, y3, y4, y5, y6, -, y8⟩ := y
      refine ⟨⟨⟨y1, y2, y3, y4, y5, y6, y8⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Build.new]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [Build.new]
  | @call c n m x b hx h1 h2 ih =>
    have lt := h1.trans_lt h2
    have e := b.sound.extends x hx (by omega)
    have v := ih.even.call x
    refine ⟨⟨(b.call x hx h1 h2).sound, fun ok => ?_⟩, ih.unclosed.call b.sound x h1 h2,
      fun ok => call_zoned b.sound (ih.zoned (e.refused ok)) x hx lt ok, ih.outward.call x, ih.fine.call x, by rw [v.hides, v.covered]; exact v⟩
    have := ih.inv.2 (e.refused ok)
    exact ⟨call_core b.sound this.1 this.2 x hx lt ok, call_rest b.sound this.1 this.2 x hx lt e ok⟩
  | onCovering b ih => exact ih.flags b.onCovering.sound _ _ _ _ rfl fun e => ((need_refused ..).1 e).1
  | inParts b ih => exact ih.flags b.inParts.sound _ _ _ _ rfl fun e => ((need_refused ..).1 e).1
  | pack on b ih => exact ih.flags (b.pack on).sound _ _ _ _ rfl id

theorem Built.watched (h : Built c n) : c.refused = false → Watched c.plan := by
  induction h with
  | new => exact fun _ => Nat.zero_and _
  | call x b hx h1 h2 ih => exact .call x (b.sound.extends x hx (by omega)) ih
  | onCovering _ ih | inParts _ ih => exact fun e => ih ((need_refused ..).1 e).1
  | pack _ _ ih => exact ih

end Refine.SeedEngine.Batch.Spread
