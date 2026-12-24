import Refine.Frazil.Proof.Batch.Reads
import Refine.SeedEngine.Proof.Plan.Reduced
/-! # Gifts change the given wires alone -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Script renaming vec → toVec

theorem stage_eq (a b : seed_engine.run.Stage) : seed_engine.run.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [seed_engine.run.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant,
    seed_engine.run.Stage.read_discriminant]
theorem ring_self (a : seed_engine.program.Ring) : seed_engine.program.Ring.Insts.CoreCmpPartialEqRing.eq a a = ok true := by
  cases a <;> simp [seed_engine.program.Ring.Insts.CoreCmpPartialEqRing.eq, Std.lift]

theorem dval {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

/-- r' is r after gifts. -/
structure Like (r r' : Run) : Prop where
  plan : r'.plan = r.plan
  stage : r'.stage = r.stage
  done : r'.done = r.done
  small : r'.small = r.small
  publics : r'.store.publics = r.store.publics
  room : r'.store.points.val.length = r.store.points.val.length
  stopped : stopped r' = stopped r
  points : ∀ w : Wire, (∃ x ∈ r.plan.nodes.val[w.val]?, x.op ≠ .Given) → numbers r'.store.points w = numbers r.store.points w
  rest : r'.store.values = r.store.values ∧ r'.me = r.me ∧ r'.firm = r.firm
theorem Like.refl (r : Run) : Like r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
theorem give_points (r : Run) (g : Wire × List ℕ) :
    (give r g).store.points.val = r.store.points.val.set g.1.val (.Wide (words g.2)) :=
  toVec_le (by simpa using r.store.points.property)
theorem Like.give {r r' : Run} (h : Like r r') {w : Wire} {ring count} (hw : Given r.plan w ring count) (l : List ℕ) :
    Like r (give r' (w, l)) := by
  refine ⟨h.plan, h.stage, h.done, h.small, h.publics, by rw [give_points, List.length_set, h.room], h.stopped, fun v hv => ?_, h.rest⟩
  rw [← h.points v hv, numbers, numbers, give_points, List.getElem?_set_ne]
  rintro e
  obtain ⟨x, hx, -, o, -⟩ := hw
  obtain ⟨y, hy, o'⟩ := hv
  rw [show w.val = v.val from e, Option.mem_def, Option.mem_def.1 hy] at hx
  exact o' (Option.some.inj hx ▸ o)
/-- A lift whose value is drawn reads the same in both runs. -/
def Drawn' (r : Run) (l : Lift) : Prop := ∃ x ∈ r.plan.nodes.val[l.drawn.val]?, x.op ≠ .Given
theorem Like.lifted {r r' : Run} (h : Like r r') {l : Lift} (hl : Drawn' r l) (m n count i) :
    lifted r' m n count l i = lifted r m n count l i := by
  simp only [Batch.lifted, h.points _ hl, h.publics]
theorem Like.holds {r r' : Run} (h : Like r r') {l : Lift} (hl : Drawn' r l) {m count} (H : Holds r m count l) : Holds r' m count l := by
  simpa only [Holds, h.points _ hl, h.publics] using H
theorem Like.odd {r r' : Run} (h : Like r r') (l : List Lift) : OddIn r' l ↔ OddIn r l := by simp only [OddIn, h.publics]
theorem Like.binary {r r' : Run} (h : Like r r') {l : List Lift} (hl : ∀ x ∈ l, Drawn' r x) (m n count i) :
    binary r' m n count l i = binary r m n count l i := by
  unfold Batch.binary
  congr 1
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_mapIdx]
  rw [h.lifted (hl _ (List.getElem_mem _))]
theorem Like.signed {r r' : Run} (h : Like r r') {l : List Lift} (hl : ∀ x ∈ l, Drawn' r x) (m n count i) :
    signed r' m n count l i = signed r m n count l i := by
  unfold Batch.signed
  rw [h.binary fun x hx => hl x (List.mem_of_mem_dropLast hx)]
  cases e : l.getLast? with
  | none => rfl
  | some x => simp only [Option.map_some, h.lifted (hl x (List.mem_of_getLast? e))]
theorem odd_append (r : Run) (a b : List Lift) : OddIn r (a ++ b) ↔ OddIn r a ∨ OddIn r b := by
  simp only [OddIn, List.mem_append, or_and_right, exists_or]

variable [X : seed_engine.Ext]
theorem given_spec (r : Run) (w : Wire) (ring) {x} (hx : r.plan.nodes.val[w.val]? = some x) (hr : x.ring = ring) (ho : x.op = .Given)
    (hs : r.stage = .Ready) (hd : r.done.val ≤ x.ready.val) : Run.impl.given r w ring = ok true := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  unfold Run.impl.given Run.open_until
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec r.plan.nodes w hl)
  simp only [alloc.vec.Vec.index_slice_index, e, bind_tc_ok, hr, ring_self, ho, hs, stage_eq, if_true, decide_true]
  simpa using hd
theorem give_wide_spec (r : Run) (w : Wire) (v : alloc.vec.Vec U64) {n : Usize} {count h : ℕ} (hw : Given r.plan w (.Z n) count)
    (hs : r.stage = .Ready) (hd : r.done.val ≤ (node r.plan w.val).ready.val) (hl : v.val.length = r.small.m.val * count)
    (held : Plan.held r.plan n ⦃ x => x.val = h ⦄) (h64 : h < 64) (room : w.val < r.store.points.val.length) :
    Run.give_wide r w v ⦃ r' => r' = give r (w, (nats v.val).map (· % 2 ^ h)) ⦄ := by
  obtain ⟨x, hx, e1, e2, e3⟩ := hw
  obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 hx
  rw [node, getElem!_pos r.plan.nodes.val _ lt, ex] at hd
  have := v.property
  unfold Run.give_wide
  step as ⟨y, hy⟩
  rw [hy, ex, e1]
  dsimp only
  rw [given_spec r w _ hx e1 e2 hs hd]
  step
  step as ⟨i, hi⟩
  step
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with held as ⟨k, hk⟩
  step with SeedEngine.Proof.Gr.cut_spec as ⟨s1, h1⟩
  step as ⟨old, back', ho, hb⟩
  unfold give
  congr 2
  refine toVec_of ?_
  simp only [hb, alloc.vec.Vec.set_val_eq]
  congr 2
  refine words_of ?_
  rw [← hk]
  exact h1
theorem give_large_spec (r : Run) (w : Wire) (v : alloc.vec.Vec U64) {count : ℕ} (hw : Given r.plan w .Large count)
    (hs : r.stage = .Ready) (hd : r.done.val = 0) (hv : Sized count P v.val) (room : w.val < r.store.points.val.length) :
    Run.give_large r w v ⦃ r' => r' = give r (w, nats v.val) ⦄ := by
  obtain ⟨hl, red⟩ := hv
  obtain ⟨x, hx, e1, e2, e3⟩ := hw
  obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 hx
  unfold Run.give_large
  rw [given_spec r w _ hx e1 e2 hs (by omega), SeedEngine.Batch.Proof.Range.reduced_ok
    (show SeedEngine.Batch.InRange .Large (.Wide v) by simpa [SeedEngine.Batch.InRange, SeedEngine.Large.RedP] using red)]
  step
  step as ⟨y, hy⟩
  step
  step as ⟨old, back', ho, hb⟩
  unfold give
  congr 2
  refine toVec_of ?_
  simp only [hb, alloc.vec.Vec.set_val_eq]
  congr 2
  exact words_of rfl
omit X in
theorem nothing_spec (n : Usize) : seed_engine.run.nothing n ⦃ v => v = toVec (List.replicate n.val .None) ⦄ := by
  unfold seed_engine.run.nothing seed_engine.run.nothing_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Data) => v.val = List.replicate k .None) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have : v.val.length < Usize.max := by rw [hv, List.length_replicate]; scalar_tac
    simp only [seed_engine.run.nothing_loop.body, e, bind_tc_ok]
    step as ⟨v', h'⟩
    exact ⟨_, rfl, by rw [h', hv, List.replicate_succ']⟩
  · intro it it' v e hv
    simp only [seed_engine.run.nothing_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, toVec_of hv⟩
omit X in
theorem each_ok {Z : Type} (f : Z → Result Z) (h : ∀ x, ∃ y, f x = ok y) (l : List Z) : ∃ y, zeroize.each f l = ok y := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨y, e⟩ := h x
    obtain ⟨m, e'⟩ := ih
    simp [zeroize.each, e, e']
omit X in
theorem wipe_spec {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ r => r = alloc.vec.Vec.new Z ⦄ := by
  obtain ⟨y, e⟩ := each_ok i.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]
omit X in
theorem stop_spec (r : Run) (h : r.firm = none) : Run.stop r ⦃ r' => r' = stopped r ⦄ := by
  unfold Run.stop
  step with nothing_spec as ⟨a, ha⟩
  step with nothing_spec as ⟨b, hb⟩
  step with nothing_spec as ⟨c, hc⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun z hz => spec_bind (wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun y hy => ?_
  simp only [seed_engine.run.firm.Run.stop_firm, h, spec_ok, stopped, toVec_nil, ha, hb, hc, hz, hy, alloc.vec.Vec.len_val]

end Refine.Frazil.Batch
