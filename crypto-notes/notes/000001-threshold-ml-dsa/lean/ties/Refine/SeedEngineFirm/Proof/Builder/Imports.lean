import Refine.SeedEngineFirm.Statement.Program
import Refine.SeedEngineFirm.Proof.Plans.Reads
import Refine.SeedEngine.Proof.Full.Runs.Clone
/-! # The copy of a line in an audit -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
open seed_engine.program.audit (Taken)
variable {P : Plan}

theorem served_eq {ring : Ring} (hr : RingOk ring) : program.served ring = ok true := by
  rcases hr with hr | hr | rfl | rfl
  exacts [Build.Code.served_eq (.inl hr), Build.Code.served_eq (.inr hr), by simp [program.served], by simp [program.served]]
theorem slot_of_ok (c : Program) (ring : Ring) : ∃ s, Program.slot_of c ring = ok s := by
  unfold Program.slot_of; cases ring <;> cases c.follows <;> simp
/-- All lists that a copy extends have room for k items. -/
def Fits (k : ℕ) (s : Program × Taken) : Prop := ∀ n ∈ [s.1.plan.nodes.val.length, s.1.plan.publics.val.length, s.1.plan.lines.val.length,
  s.2.wires.val.length, s.2.publics.val.length], n + k < 2 ^ 32
theorem Fits.mono {k n : ℕ} {s} (h : Fits k s) (hn : n ≤ k) : Fits n s := fun x hx => by have := h x hx; omega
theorem Fits.copy {k : ℕ} {s} (h : Fits (1 + k) s) (w : Wire) : Fits k (copyWire P w s).2 := by
  obtain ⟨c, t⟩ := s
  unfold copyWire
  dsimp only
  split
  · exact h.mono (by omega)
  simp only [Fits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  rw [snoc_val _ (by omega), snoc_val _ (by omega)]
  simp only [List.length_append, List.length_singleton]
  omega
/-- A wire that can be copied. -/
def Copyable (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length ∧ 0 < (node P w.val).count.val ∧ RingOk (node P w.val).ring
theorem copy_wire_eq {c : Program} {t : Taken} (h : Fits 1 (c, t)) {w : Wire} (hw : Copyable P w) :
    audit.Program.copy_wire c P w t = ok (copyWire P w (c, t)) := by
  have l1 : c.plan.nodes.val.length + 1 < 2 ^ 32 := h _ (by simp)
  have l2 : t.wires.val.length + 1 < 2 ^ 32 := h _ (by simp)
  unfold audit.Program.copy_wire audit.Program.copy_wire_loop
  have : loop (fun it => audit.Program.copy_wire_loop.body c P w t.wires it) ⟨0#usize, t.wires.len⟩ = ok (let r := copyWire P w (c, t); (r.1, r.2.1, r.2.2.wires)) := by
    refine eq_ok (span_scan stepsSize _ (fun k => ∀ a ∈ t.wires.val.take k, a.1 ≠ w) _ _ _ (by simp) (fun i it it' _ hi e hs => ?_) fun it it' e hs => ?_)
    · have hi : i.val < t.wires.val.length := by simpa using hi
      simp only [audit.Program.copy_wire_loop.body, e, bind_tc_ok, unc, idx _ _ hi, wireEq_eq]
      rw [getElem!_pos t.wires.val _ hi]
      refine ite_spec (fun q => (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)) fun q => (spec_ok _).2 (.inl ⟨rfl, fun a ha => ?_⟩)
      · have : t.wires.val.find? (·.1 = w) = some t.wires.val[i.val] := List.find?_eq_some_iff_getElem.2 ⟨q, _, hi, rfl, fun j hj => by
          simpa using hs _ (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)⟩
        simp only [copyWire, this]
      · rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at ha
        exact ha.elim (hs a) fun e => e ▸ by simpa using q
    · have : t.wires.val.find? (·.1 = w) = none := List.find?_eq_none.2 fun a ha => by simpa using hs a (by simpa using ha)
      obtain ⟨s, es⟩ := slot_of_ok (need c True) (node P w.val).ring
      simp only [audit.Program.copy_wire_loop.body, e, bind_tc_ok, unc, idx _ _ hw.1, ← node.eq_1, Program.node, served_eq hw.2.2, need_eq,
        Bool.and_true, decide_eq_true_eq, show (node P w.val).count > 0#usize ↔ True from iff_true_intro hw.2.1, es, Build.need_plan, push_eq _ _ l1,
        last_eq _ _ l1, Build.Code.idxMut_last _ _ l1, push_eq _ _ l2]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [copyWire, this, need_true c trivial]
  simp only [this, bind_tc_ok, unc, copyWire]
  split <;> rfl
theorem copy_some_eq {c : Program} {t : Taken} {o : Option Wire} {k : ℕ} (h : Fits (o.toList.length + k) (c, t)) (hw : ∀ w ∈ o, Copyable P w) :
    audit.Program.copy_some c P o t = ok (o.mapM (copyWire P) (c, t)) ∧ Fits k (o.mapM (copyWire P) (c, t)).2 := by
  unfold audit.Program.copy_some
  cases o with
  | none => exact ⟨rfl, h.mono (by omega)⟩
  | some w => exact ⟨by simp only [copy_wire_eq (h.mono (by simp)) (hw w rfl), bind_tc_ok, unc]; rfl, Fits.copy h w⟩
theorem mapM_snoc {α : Type} (g : α → Copies α) (l : List α) (x : α) (s) : (l ++ [x]).mapM g s =
    (let r := l.mapM g s; let y := g x r.2; (r.1 ++ [y.1], y.2)) := by
  simp only [List.mapM_append, List.mapM_cons, List.mapM_nil]; rfl
/-- A loop that replaces each item of a list by its copy. -/
theorem copy_loop {α : Type} [Inhabited α] (g : α → Copies α) (cost k : ℕ) (l : Slice α) (c : Program) (t : Taken)
    (body : Span × Program × Slice α × Taken → Result (ControlFlow (Span × Program × Slice α × Taken) (Program × Slice α × Taken)))
    (h : Fits (cost * l.val.length + k) (c, t)) (hg : ∀ x s n, Fits (cost + n) s → Fits n (g x s).2)
    (hs : ∀ (i : Usize) it it' c (v : Slice α) t x, i.val < v.val.length → v.val[i.val]! = x → x ∈ l.val → Fits cost (c, t) →
      nextOf it = ok (some i, it') → body (it, c, v, t) = ok (.cont (it', (g x (c, t)).2.1, v.set i (g x (c, t)).1, (g x (c, t)).2.2)))
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    ∃ v : Slice α, loop body (⟨0#usize, l.len⟩, c, l, t) = ok ((l.val.mapM g (c, t)).2.1, v, (l.val.mapM g (c, t)).2.2) ∧
      v.val = (l.val.mapM g (c, t)).1 ∧ Fits k (l.val.mapM g (c, t)).2 := by
  suffices loop body (⟨0#usize, l.len⟩, c, l, t) ⦃ r => (r.1, r.2.2) = (l.val.mapM g (c, t)).2 ∧ r.2.1.val = (l.val.mapM g (c, t)).1 ∧
      Fits k (r.1, r.2.2) ⦄ by
    obtain ⟨⟨a, v, b⟩, e, h1, h2, h3⟩ := spec_imp_exists this
    exact ⟨v, by rw [e, ← h1], h2, h1 ▸ h3⟩
  refine each_loop l.val _ (fun p (r : Program × Slice α × Taken) => (r.1, r.2.2) = (p.mapM g (c, t)).2 ∧ (p.mapM g (c, t)).1.length = p.length ∧
    r.2.1.val = (p.mapM g (c, t)).1 ++ l.val.drop p.length ∧ Fits (cost * (l.val.length - p.length) + k) (r.1, r.2.2)) _ _ _ (by simp)
    ⟨rfl, rfl, rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨a, v, b⟩ p x hi hx hp sub e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [hp, show l.val.length - i.val = l.val.length - (i.val + 1) + 1 by omega, Nat.mul_succ] at h4
    rw [hp, List.drop_eq_getElem_cons hi, ← getElem!_pos l.val _ hi, hx] at h3
    refine of_eq (hs i it it' a v b x (by rw [h3]; simp; omega) (by rw [h3, ← hp, ← h2]; simp) (last_mem sub) (h4.mono (by omega)) e) ⟨_, rfl, ?_⟩
    simp only [mapM_snoc, ← h1, List.length_append, h2, List.length_singleton, hp, true_and]
    refine ⟨?_, hg _ _ _ (h4.mono (by omega))⟩
    rw [Slice.set_val_eq, h3, ← hp, ← h2]
    simp
  · rintro it it' ⟨a, v, b⟩ e ⟨h1, -, h3, h4⟩
    exact of_eq (hd _ _ _ e) ⟨_, rfl, h1, by simpa using h3, by simpa using h4⟩
theorem update_eq {α : Type} (v : Slice α) (i : Usize) (x : α) (h : i.val < v.val.length) : Slice.update v i x = ok (v.set i x) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact hy
theorem copy_products_eq {c : Program} {t : Taken} {l : Slice (Wire × Wire)} {k : ℕ} (h : Fits (2 * l.val.length + k) (c, t))
    (hw : ∀ x ∈ l.val, Copyable P x.1 ∧ Copyable P x.2) : let r := l.val.mapM (m := Copies) (fun p => do return (← copyWire P p.1, ← copyWire P p.2)) (c, t)
    ∃ v : Slice _, audit.Program.copy_products c P l t = ok (r.2.1, v, r.2.2) ∧ v.val = r.1 ∧ Fits k r.2 :=
  copy_loop _ 2 _ l c t (fun (it, c, v, t) => audit.Program.copy_products_loop.body P it c v t) h
    (fun x s n h => Fits.copy (Fits.copy (k := 1 + n) (h.mono (by omega)) _) _) (fun j it it' c v t x hj hx m f e => by
      simp only [audit.Program.copy_products_loop.body, e, bind_tc_ok, unc, sidx _ _ hj, hx, copy_wire_eq (f.mono (by omega)) (hw x m).1,
        copy_wire_eq (Fits.copy (k := 1) f x.1) (hw x m).2, update_eq _ _ _ hj]
      rfl) fun it it' s e => by simp only [audit.Program.copy_products_loop.body, e, bind_tc_ok, unc]
theorem copy_parts_eq {c : Program} {t : Taken} {l : Slice Wire} {k : ℕ} (h : Fits (1 * l.val.length + k) (c, t)) (hw : ∀ x ∈ l.val, Copyable P x) :
    let r := l.val.mapM (copyWire P) (c, t)
    ∃ v : Slice _, audit.Program.copy_parts c P l t = ok (r.2.1, v, r.2.2) ∧ v.val = r.1 ∧ Fits k r.2 :=
  copy_loop _ 1 _ l c t (fun (it, c, v, t) => audit.Program.copy_parts_loop.body P it c v t) h (fun x s n h => h.copy x)
    (fun j it it' c v t x hj hx m f e => by
      simp only [audit.Program.copy_parts_loop.body, e, bind_tc_ok, unc, sidx _ _ hj, hx, copy_wire_eq f (hw x m), update_eq _ _ _ hj])
    fun it it' s e => by simp only [audit.Program.copy_parts_loop.body, e, bind_tc_ok, unc]
theorem copy_dot_eq {c : Program} {t : Taken} {o : Option Dot} {k : ℕ} (h : Fits (2 * o.toList.length + k) (c, t))
    (hw : ∀ d ∈ o, Copyable P d.left.wire ∧ Copyable P d.right.wire) :
    let r := o.mapM (m := Copies) (fun d => do
      let a ← copyWire P d.left.wire
      let b ← copyWire P d.right.wire
      return { d with left.wire := a, right.wire := b }) (c, t)
    audit.Program.copy_dot c P o t = ok (r.2.1, r.1, r.2.2) ∧ Fits k r.2 := by
  unfold audit.Program.copy_dot
  cases o with
  | none => exact ⟨rfl, h.mono (by omega)⟩
  | some d =>
    have h : Fits (1 + (1 + k)) (c, t) := h.mono (by simp; omega)
    refine ⟨?_, (h.copy _).copy _⟩
    simp only [copy_wire_eq (h.mono (by omega)) (hw d rfl).1, copy_wire_eq ((h.copy d.left.wire).mono (by omega)) (hw d rfl).2, bind_tc_ok, unc]
    rfl
theorem run_bind {α β : Type} (x : Copies α) (f : α → Copies β) (s) : (x >>= f) s = f (x s).1 (x s).2 := rfl

theorem _root_.Refine.SeedEngineFirm.Builder.imports_holds : Imports := by
  intro W c P i t hP hn hi room
  obtain ⟨-, h2, -⟩ := hP.lines _ (line_eq hi ▸ List.getElem_mem hi)
  have can : ∀ w : Wire, w.val ∈ readBy (line P i.val) → Copyable P w := fun w hw =>
    ⟨h2 _ hw, hn _ (node_eq (h2 _ hw) ▸ List.getElem_mem _)⟩
  have fit : Fits ((readBy (line P i.val)).length + 1) (c, t) := fun n hn => by have := room n hn; rw [cap_eq] at this; omega
  unfold audit.Program.import importLine
  rw [idx _ _ hi, bind_tc_ok, Full.Code.cloneLine, bind_tc_ok, ← line]
  generalize line P i.val = L at *
  have len : (readBy L).length = 2 * L.form.products.val.length + (L.form.linear.toList.length + (L.wire.toList.length +
      (2 * L.dot.toList.length + (1 * L.parts.val.length)))) := by
    simp only [readBy, nats_length, List.length_append, List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul]
    omega
  simp only [readBy, nats, List.mem_map, List.mem_append, List.mem_flatMap, forall_exists_index, and_imp] at can
  rw [len] at fit
  simp only [Nat.add_assoc] at fit
  simp only [lift, bind_tc_ok, unc, run_bind]
  obtain ⟨v1, e1, w1, f1⟩ := copy_products_eq (P := P) (l := L.form.products.deref_mut.1) fit fun x m =>
    ⟨can _ _ (.inl (.inl (.inl (.inl ⟨x, m, .head _⟩)))) rfl, can _ _ (.inl (.inl (.inl (.inl ⟨x, m, .tail _ (.head _)⟩)))) rfl⟩
  rw [e1, bind_tc_ok]
  change Fits _ (L.form.products.val.mapM (m := Copies) _ _).2 at f1
  change _ = (L.form.products.val.mapM (m := Copies) _ _).1 at w1
  change (do let x ← audit.Program.copy_some (L.form.products.val.mapM (m := Copies) _ _).2.1 _ _ (L.form.products.val.mapM (m := Copies) _ _).2.2; _) = _
  generalize L.form.products.val.mapM (m := Copies) _ (c, t) = r1 at w1 f1 ⊢
  obtain ⟨e2, f2⟩ := copy_some_eq (P := P) f1 fun w hw => can _ _ (.inl (.inl (.inr (by simpa using hw)))) rfl
  rw [e2, bind_tc_ok]
  generalize L.form.linear.mapM (copyWire P) _ = r2 at f2 ⊢
  simp only [unc]
  obtain ⟨e3, f3⟩ := copy_some_eq (P := P) f2 fun w hw => can _ _ (.inl (.inr (by simpa using hw))) rfl
  rw [e3, bind_tc_ok]
  generalize L.wire.mapM (copyWire P) _ = r3 at f3 ⊢
  simp only [unc]
  obtain ⟨e4, f4⟩ := copy_dot_eq (P := P) f3 fun d hd => ⟨can _ _ (.inl (.inl (.inl (.inr ⟨d, by simpa using hd, .head _⟩)))) rfl,
    can _ _ (.inl (.inl (.inl (.inr ⟨d, by simpa using hd, .tail _ (.head _)⟩)))) rfl⟩
  rw [e4, bind_tc_ok]
  generalize L.dot.mapM (m := Copies) _ _ = r4 at f4 ⊢
  simp only [unc]
  obtain ⟨v5, e5, w5, f5⟩ := copy_parts_eq (P := P) (l := L.parts.deref_mut.1) f4 fun w hw => can _ _ (.inr hw) rfl
  rw [e5, bind_tc_ok]
  change Fits _ (L.parts.val.mapM (m := Copies) _ _).2 at f5
  change _ = (L.parts.val.mapM (m := Copies) _ _).1 at w5
  simp only [unc, show L.parts.deref_mut.1.val = L.parts.val from rfl]
  generalize L.parts.val.mapM (copyWire P) _ = r5 at w5 f5 ⊢
  rw [show L.form.products.deref_mut.2 v1 = vec r1.1 from vec_eq w1, show L.parts.deref_mut.2 v5 = vec r5.1 from vec_eq w5]
  have l1 : r5.2.1.plan.publics.val.length + 1 < 2 ^ 32 := f5 _ (by simp)
  have l2 : r5.2.1.plan.lines.val.length + 1 < 2 ^ 32 := f5 _ (by simp)
  have l3 : r5.2.2.publics.val.length + 1 < 2 ^ 32 := f5 _ (by simp)
  cases L.public with
  | none => simp only [bind_tc_ok, unc, push_eq _ _ l2]; rfl
  | some u => simp only [Build.Code.shown_eq' l1, bind_tc_ok, unc, push_eq _ _ l3, Build.addShown_lines, push_eq _ _ l2]; rfl

end Refine.SeedEngineFirm.Builder.Local
