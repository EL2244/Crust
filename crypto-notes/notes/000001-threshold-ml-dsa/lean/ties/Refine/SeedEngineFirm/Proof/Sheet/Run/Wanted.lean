import Refine.SeedEngineFirm.Proof.Sheet.Run.Kinds
import Refine.SeedEngineFirm.Proof.Mirror.Clone
import Refine.SeedEngine.Proof.After.Equal
import Refine.SeedEngineFirm.Proof.Sketch.Signers
/-! # The wires that rows read -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open Vectors
variable {B : Plan} {r : ℕ} {l : Load} {c : Scene} {lines : List ℕ}

/-- The wires that the rows of a place read. -/
def readsOf (s : Step) : List ℕ := dotWires s ++ s.form.toList.flatMap reads ++ nats s.mask.toList ++ nats s.parts.val
/-- A place stands under a line. -/
def Below (s : Step) (L : Line) : Prop := if L.wire.isSome then L.wire = s.out else L.public = s.public
/-- The list v has the wires of u and those in L, and at most n more entries. -/
def More (u v : alloc.vec.Vec Wire) (n : ℕ) (L : List ℕ) : Prop := v.val.length ≤ u.val.length + n ∧ ∀ w, w ∈ nats v.val ↔ w ∈ nats u.val ∨ w ∈ L
theorem More.refl (u) : More u u 0 [] := ⟨le_rfl, by simp⟩
theorem More.trans {u v x n n' L L'} (h : More u v n L) (h' : More v x n' L') : More u x (n + n') (L ++ L') :=
  ⟨by have := h.1; have := h'.1; omega, fun w => by rw [h'.2, h.2, List.mem_append, or_assoc]⟩
theorem More.of {u v n n' L L'} (h : More u v n L) (hn : n ≤ n') (e : ∀ w, w ∈ L ↔ w ∈ L') : More u v n' L' :=
  ⟨h.1.trans (by omega), fun w => by rw [h.2, e]⟩
theorem more_of {u v : alloc.vec.Vec Wire} {x : List Wire} (h : v.val = u.val ++ x) : More u v x.length (nats x) := ⟨by simp [h], by simp [h, nats]⟩
theorem push_more (W : Words64) (u : alloc.vec.Vec Wire) (a : Wire) (h : u.val.length < 2 ^ 62) : u.push a ⦃ v => More u v 1 [a.val] ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec u a (by have := umax W; omega)) fun _ e => more_of e
theorem extend_more (W : Words64) (u : alloc.vec.Vec Wire) (x : Slice Wire) (h : u.val.length + x.val.length < 2 ^ 62) :
    alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone u x ⦃ v => More u v x.val.length (nats x.val) ⦄ :=
  spec_mono (extend_spec' _ (fun _ => rfl) u x (by have := umax W; omega)) fun _ e => more_of e
theorem reads_spec (W : Words64) (h : Online B) {q} (hq : q < B.steps.val.length) (u : alloc.vec.Vec Wire) (hu : u.val.length < 2 ^ 61) :
    firm.account.course.reads (step B q) u ⦃ v => More u v 40 (readsOf (step B q)) ⦄ := by
  have P := h.place hq
  have dot : ∀ (d : Option Dot) both (u : alloc.vec.Vec Wire), u.val.length < 2 ^ 61 + 8 → firm.account.course.dot_reads d both u ⦃ v =>
      More u v 2 (d.toList.flatMap fun d => d.left.wire.val :: if both then [d.right.wire.val] else []) ⦄ := fun d both u k => by
    unfold firm.account.course.dot_reads
    cases d with
    | none => exact (spec_ok _).2 ((More.refl u).of (by omega) (by simp))
    | some d =>
      refine spec_bind (push_more W u _ (by omega)) fun v hv => ?_
      split
      · exact spec_mono (push_more W v _ (by have := hv.1; omega)) fun x hx => (hv.trans hx).of le_rfl (by simp [*])
      · exact (spec_ok _).2 (hv.of (by omega) (by simp [*]))
  have one : ∀ (a : Option Wire) (u : alloc.vec.Vec Wire), u.val.length < 2 ^ 61 + 8 → firm.account.course.one_read a u ⦃ v =>
      More u v 1 (nats a.toList) ⦄ := fun a u k => by
    cases a with
    | none => exact (spec_ok _).2 ((More.refl u).of (by omega) (by simp [nats]))
    | some a => exact push_more W u a (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, inner, parts, -⟩ := P.rules
  unfold firm.account.course.reads
  refine spec_bind (dot _ _ u (by omega)) fun v1 h1 => spec_bind (dot _ _ v1 (by have := h1.1; omega)) fun v2 h2 => ?_
  have k2 := h1.trans h2
  refine spec_bind (Pₘ := fun v => More v2 v 3 ((step B q).form.toList.flatMap reads)) ?_ fun v3 h3 => ?_
  · unfold firm.account.course.form_reads
    cases e : (step B q).form with
    | none => exact (spec_ok _).2 ((More.refl v2).of (by omega) (by simp))
    | some f =>
      have p := (P.admitted.2.2.1 f e).1
      refine spec_bind (one f.linear v2 (by have := k2.1; omega)) fun v hv => ?_
      rcases es : f.star with _ | ⟨a, b⟩
      · exact (spec_ok _).2 (hv.of (by omega) (by simp [reads, formWires, starWires, p, es, nats]))
      · simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
        exact spec_mono (extend_more W v _ (by have := k2.1; have := hv.1; simp; omega)) fun x hx =>
          (hv.trans hx).of (by simp) (by simp [reads, formWires, starWires, p, es, nats])
  have k3 := k2.trans h3
  refine spec_bind (one _ v3 (by have := k3.1; omega)) fun v4 h4 => ?_
  have k4 := k3.trans h4
  refine spec_mono (extend_more W v4 _ (by have := k4.1; have := parts.1; simp; omega)) fun x hx => (k4.trans hx).of (by have := parts.1; simp; omega) fun w => ?_
  cases ei : (step B q).inner with
  | none => simp [readsOf, dotWires, ei]
  | some e =>
    obtain ⟨d, ed⟩ := Option.isSome_iff_exists.1 (inner e ei).1
    simp [readsOf, dotWires, ei, ed, or_assoc]
theorem places_spec (h : Kind B l) {a} (ha : IsLoad a l) : firm.account.course.places B a ⦃ v => v.val.map (fun x => (x.1.val, x.2.1.val, x.2.2.val)) = l.places B ⦄ := by
  have e := ha.fields.2.2.2.2.2
  have p := h.places.2
  unfold firm.account.course.places Load.places at *
  rw [← e] at p ⊢
  cases k : a.carry <;> simp only [k, carryOf, List.mem_singleton, forall_eq] at p ⊢
  · rw [vecClone_eq _ (fun _ => rfl)]; exact (spec_ok _).2 rfl
  all_goals
    have := p.1
    step as ⟨s, hs⟩
    simp [Std.lift, alloc.slice.Slice.into_vec, hs, step, this]
theorem places_total (h : Online B) (h1 : 1 ≤ r) (h2 : r ≤ rounds B) : ((loads B r).map fun l => (l.places B).length).sum < 2 ^ 43 := by
  have few : (places B r).length ≤ 2 ^ 32 := by
    rw [h.laid.rounds r h1 h2]; have := h.laid.lengths.2.1; exact (List.length_filter_le ..).trans (by simp [cap] at *; omega)
  have fold : ∀ (L : List ℕ) (out : List Load), ((L.foldl (init := out) fun out p => out ++ [single B p (out.filter (·.word.isSome)).length]).map
      fun l => (l.places B).length).sum = (out.map fun l => (l.places B).length).sum + L.length := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      intro out
      have : ∀ w, ((single B q w).places B).length = 1 := fun w => by unfold single; dsimp only; split_ifs <;> rfl
      rw [List.foldl_cons, ih]; simp [this]; omega
  have each : ∀ l ∈ bundles B r, (l.places B).length ≤ 2 ^ 32 := fun l hl =>
    (h.kind h1 h2 (show l ∈ loads B r from (List.foldlRecOn (motive := fun out => l ∈ out) _ _ hl fun _ k _ _ => List.mem_append_left _ k))).places.1.le
  have many : (bundles B r).length ≤ 16 * 67 := by
    have v := h.laid.terms
    have s := h.laid.span.1
    have : upto B.terms.slots.val (span B) ≤ 16 := (upto_le s).2.trans (by unfold Valid at v; omega)
    rw [bundles, List.length_mapIdx, List.length_flatMap]
    exact (List.sum_le_card_nsmul _ 67 (by simpa using fun _ _ => (List.length_filterMap_le ..).trans (by simp))).trans (by simp; omega)
  have := List.sum_le_card_nsmul ((bundles B r).map fun l => (l.places B).length) (2 ^ 32) (by simpa using each)
  have := List.length_filter_le (fun p => decide ((step B p).packed = none)) (places B r)
  rw [loads, fold]
  simp only [List.length_map, smul_eq_mul] at *
  nlinarith
theorem under_spec (W : Words64) (h : Online B) (x : Slice Usize) (hx : ∀ i ∈ nats x.val, i < B.lines.val.length) (hl : x.val.length < cap) (u) (hu : u.val = []) :
    firm.account.course.under B x u ⦃ o v => o.val.length = B.steps.val.length ∧ (∀ q < B.steps.val.length, (o.val[q]! = true ↔
      ∃ i ∈ nats x.val, Below (step B q) (line B i))) ∧ More u v (40 * x.val.length) ((nats x.val).flatMap fun i => readBy (line B i)) ⦄ := by
  unfold firm.account.course.under firm.account.course.under_loop
  obtain ⟨-, -, -, -, L, few, -⟩ := h.facts
  simp only [cap] at hl
  step as ⟨o, ho, lo⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec Wire × alloc.vec.Vec Bool) => y.2.val.length = B.steps.val.length ∧ (∀ q < B.steps.val.length,
    (y.2.val[q]! = true ↔ ∃ i ∈ (nats x.val).take k, Below (step B q) (line B i))) ∧ More u y.1 (40 * k) (((nats x.val).take k).flatMap fun i => readBy (line B i)))
    _ _ _ _ (by simp) ⟨by simpa using lo, fun q k => by simp [ho, k], More.refl u⟩ ?_ ?_
  · rintro k it it' ⟨v, o⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk' : k.val < x.val.length := by simpa using hk
    have lt := hx _ (List.mem_map_of_mem (List.getElem_mem hk'))
    simp only [firm.account.course.under_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    subst hi
    step as ⟨y, hy⟩
    obtain rfl : y = line B x.val[k.val].val := by rw [hy, line, getElem!_pos B.lines.val _ lt]
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine spec_bind (Pₘ := fun s : Slice Bool => s.val.length = B.steps.val.length ∧ ∀ q < B.steps.val.length, (s.val[q]! = true ↔ o.val[q]! = true ∨
      Below (step B q) (line B x.val[k.val].val))) ?_ fun s ⟨s1, s2⟩ => ?_
    · unfold firm.account.course.mark_under firm.account.course.mark_under_loop
      refine spec_mono (set_loop (fun s : Slice Bool => s.val) _ (fun q b => b = true ↔ o.val[q]! = true ∨ Below (step B q) (line B x.val[k.val].val))
        (fun _ => True) _ _ o.slice (by simp) (by rw [show o.slice.val = o.val from rfl, h1]; simp) trivial ?_ ?_) fun s ⟨k1, _, k2, _⟩ => ⟨k1.trans h1, fun q hq => k2 q (by simp) (by simpa)⟩
      · intro q it it' s _ hq e hl _ same
        have hq' : q.val < B.steps.deref.val.length := by simpa using hq
        have : q.val < s.val.length := by rw [hl]; simpa [show o.slice.val = o.val from rfl, h1] using hq
        simp only [firm.account.course.mark_under_loop.body, e, bind_tc_ok]
        step as ⟨t, ht⟩
        refine spec_bind (Pₘ := fun b : Bool => b = true ↔ Below t (line B x.val[k.val].val)) (by
          unfold firm.account.course.stands_under Below
          dsimp only
          split <;> rw [After.option_is (fun a b => by simp only [After.is]; exact congrArg ok (decide_eq_decide.2 Iff.rfl))] <;> simp_all [After.is]) fun b hb => ?_
        step as ⟨b1, hb1⟩
        step as ⟨s1, hs1⟩
        refine ⟨_, _, rfl, by rw [hs1, Slice.set_val_eq], ?_⟩
        rw [Bool.or_eq_true, hb, hb1, ← getElem!_pos s.val, same, ht, step, getElem!_pos B.steps.val _ (by simpa using hq')]; simp; rfl
      · intro it it' s e
        simp [firm.account.course.mark_under_loop.body, e]
    step as ⟨i, hi⟩
    subst hi
    have m := few _ (show line B x.val[k.val].val ∈ B.lines.val by rw [line, getElem!_pos B.lines.val _ lt]; exact List.getElem_mem lt)
    refine spec_bind ((listed_holds W B L).2.1 _ v lt (by have := h3.1; simp [hu] at this; omega)) fun v1 hv => (spec_ok _).2 ⟨_, rfl, s1, fun q hq => ?_, ?_⟩
    · rw [vec_mk_val, s2 q hq, h2 q hq, Signers.take_snoc (by simpa), ← getElem!_pos]; simp [or_and_right, exists_or, nats, hk']
    · have lv := congrArg List.length hv
      simp only [nats_length, List.length_append] at lv
      rw [Signers.take_snoc (by simpa), List.flatMap_append]
      exact (h3.trans (n' := 40) (L' := readBy (line B x.val[k.val].val)) ⟨by dsimp only at lv m ⊢; omega, by simp [hv]⟩).of (by omega) (by simp [nats])
  · rintro it it' ⟨v, o⟩ e h
    simp only [firm.account.course.under_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, by simpa using h⟩
theorem checked_spec (W : Words64) (h : Online c.P) (k : Option Usize) (hk : c.check = k.map (·.val)) (lt : ∀ n ∈ c.check, n < (tallies c.P).length) (u)
    (hu : u.val.length < 2 ^ 60) : firm.account.course.checked c.P k u ⦃ a v => a.1.val = c.commit ∧ nats a.2.val = c.whole ∧ More u v cap (c.check.elim [] fun n =>
      let w := (tallies c.P)[n]!.wires; List.range' w.1.val (w.2.val - w.1.val)) ⦄ := by
  unfold firm.account.course.checked Scene.commit Scene.whole Scene.tests
  have M := umax W
  rcases k with _ | n <;> simp only [hk, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some] at lt ⊢
  · exact (spec_ok _).2 ⟨rfl, rfl, (More.refl u).of (by omega) (by simp)⟩
  step with (reads_holds c.P).2.2.1 as ⟨s, hs⟩
  have lt := lt _ rfl
  have : n.val < s.val.length := hs ▸ lt
  step as ⟨t, ht⟩
  obtain rfl : t = (tallies c.P)[n.val]! := by rw [ht, getElem!_pos (tallies c.P) _ lt]; simp only [hs]
  have m : (tallies c.P)[n.val]! ∈ tallies c.P := by rw [getElem!_pos (tallies c.P) _ lt]; exact List.getElem_mem lt
  generalize (tallies c.P)[n.val]! = t at m ⊢
  obtain ⟨-, -, wires, -, few⟩ := h.facts.2.2.2.2.2.2 t m
  have four := (h.laid.tallies.2 t m).1
  have nodes := h.laid.lengths.1
  simp only [cap] at nodes
  rw [show ∀ {β : Type} (f : Usize → Usize → β), Aeneas.Std.uncurry f t.wires = f t.wires.1 t.wires.2 from fun _ => rfl]
  refine spec_bind (Pₘ := fun v => More u v cap (List.range' t.wires.1.val (t.wires.2.val - t.wires.1.val))) ?_ fun v hv => ?_
  · unfold firm.account.course.put_wires firm.account.course.put_wires_loop
    refine span_loop stepsSize _ (fun k v => More u v (k - t.wires.1.val) (List.range' t.wires.1.val (k - t.wires.1.val))) _ _ _ _ ((More.refl u).of (by omega) (by simp)) ?_ ?_
    · intro i it it' v h1 h2 e hv
      simp only [firm.account.course.put_wires_loop.body, e, bind_tc_ok]
      refine spec_bind (push_more W v i (by have := hv.1; omega)) fun x hx => (spec_ok _).2 (.inl ⟨_, rfl, (hv.trans hx).of (by omega) fun w => ?_⟩)
      simp [List.mem_range'_1]; omega
    · intro it it' v e hv
      simp only [firm.account.course.put_wires_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hv.of (by simp [cap]; omega) fun w => by simp [List.mem_range'_1]; omega⟩
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec Place => nats x.val = t.tests.val.flatMap fun t => nats t.levels.val ++ t.lasts.val.map (·.place.val)) ?_
    fun x hx => (spec_ok _).2 ⟨rfl, hx, hv⟩
  unfold firm.account.course.tested firm.account.course.tested_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Place) => nats x.val = (t.tests.val.take k).flatMap (fun t => nats t.levels.val ++ t.lasts.val.map (·.place.val)) ∧
    x.val.length ≤ 96 * k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi' : i.val < t.tests.val.length := by simpa using hi
    have : i.val < t.tests.deref.val.length := by simpa using hi
    obtain ⟨a1, a2⟩ := few _ (List.getElem_mem hi')
    simp only [firm.account.course.tested_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    obtain rfl : y = t.tests.val[i.val] := by simpa using hy
    refine spec_bind (extend_spec' _ (fun _ => rfl) x _ (by simp; omega)) fun x1 e1 => ?_
    step as ⟨y, hy⟩
    obtain rfl : y = t.tests.val[i.val] := by simpa using hy
    unfold firm.account.course.put_lasts firm.account.course.put_lasts_loop
    refine spec_bind (push_loop (fun v : alloc.vec.Vec Place => v.val) _ (fun k a => a = (t.tests.val[i.val].lasts.val[k]!).place) (fun _ _ => True) _ _ x1 (by simp)
      trivial (fun k it it' v _ hk e hl _ => ?_) fun it it' v e => by simp [firm.account.course.put_lasts_loop.body, e]) fun x2 ⟨_, z, z1, z2⟩ => (spec_ok _).2 ?_
    · have : k.val < t.tests.val[i.val].lasts.deref.val.length := by simpa using hk
      have : v.val.length < Usize.max := by simp [e1] at hl this; omega
      simp only [firm.account.course.put_lasts_loop.body, e, bind_tc_ok]
      step*
      exact ⟨_, _, rfl, out1_post, by simp_all⟩
    have ez : z = t.tests.val[i.val].lasts.val.map (·.place) := by
      rw [← List.map_id z, map_of_rel (f := id) z2]
      exact List.ext_getElem (by simp) fun k h1 h2 => by simp at h1; simp [h1]
    exact ⟨_, rfl, by rw [z1, e1, Signers.take_snoc hi', List.flatMap_append, ← h1, ez]; simp [nats], by simp [z1, e1, ez]; omega⟩
  · rintro it it' x e h
    simp only [firm.account.course.tested_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h.1⟩


end Refine.SeedEngineFirm.Proof.Sheet.Run
