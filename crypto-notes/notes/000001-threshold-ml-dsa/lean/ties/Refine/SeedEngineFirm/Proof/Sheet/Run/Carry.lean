import Refine.SeedEngineFirm.Proof.Sheet.Run.Base
import Refine.SeedEngineFirm.Proof.Sheet.Add
import Refine.SeedEngineFirm.Proof.Vectors.InSlot
import Refine.SeedEngineFirm.Proof.Vectors.Factors
import Refine.SeedEngineFirm.Proof.Fit.Build
import Refine.SeedEngine.Proof.Dot.Forms
/-! # What the rows of a vector need of the plan -/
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
open Vectors (triples)
open Fit (slice_at vec_at slice_put Cells cells_loop nats_bang take_next at_mem)
variable {B : Plan} {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {l : Load} {s : Sheet} {a : program.firm.Load}

/-- The rules of a firm run on one place. -/
structure Ruled (B : Plan) (s : Step) : Prop where
  form : IsWholeRing s.ring ∨ s.form.isSome
  plain : ∀ f ∈ s.form, f.products.val = []
  sizes : ∀ d ∈ s.dot, ∀ e ∈ s.inner, s.packed = none ∧ d.cols.val * d.inner.val * d.outer.val = e.rows.val * e.cols.val * e.outer.val
  right : ∀ d ∈ s.dot, d.right.wire.val < B.nodes.val.length ∧ (node B d.right.wire.val).ring = s.ring
  wide : ∀ n, s.ring = .Z n → s.packed.isSome ∧ n.val = 17 ∧ s.mask = none ∧ s.parts.val = []
theorem Online.ruled (h : Online B) {q : ℕ} (hq : q < B.steps.val.length) : B.run = true ∧ Ruled B (step B q) := by
  have ok := h.laid.toFramed.steps q hq
  obtain ⟨P, b, F, R, run, rfl⟩ := h
  have O : OnlineOk P := by simpa [run] using F.mode
  simp only [Mirror.bent_steps, Mirror.bent_step] at hq ⊢
  have m : step P q ∈ P.steps.val := step_eq hq ▸ List.getElem_mem hq
  simp only [StepOk, Mirror.bent_step] at ok
  obtain ⟨-, -, -, -, -, -, -, -, dot, -, -, -, -, -, -, form, -, -, kind⟩ := ok
  refine ⟨(bent_same P b).2.2.2.2.2.1.trans run, (R _ m).1, fun f hf => ((O.places q hq).1.2.2.1 f hf).1, (R _ m).2, fun d hd => ?_, fun n e => ?_⟩
  · cases hi : (step P q).inner with
    | none => exact ⟨((dot d hd).2.2.2 hi).1, ((dot d hd).2.2.2 hi).2.1⟩
    | some e =>
      obtain ⟨-, L, w, e1, e2⟩ := O.early _ m e hi
      obtain rfl : d = _ := Option.some.inj (hd.symm.trans e1)
      have := (form _ e2).1.2.2 w.val (by simp [formWires, Full.lone])
      exact ⟨this.1, this.2.1⟩
  · obtain ⟨k1, k2⟩ := (F.places _ m).2.2.2.1 n e
    rw [k1] at kind
    exact ⟨((O.places q hq).2 n e).1, ((O.places q hq).2 n e).2.1, kind.1.1, k2⟩
/-- The vector l of the scene, with places whose wires are there. -/
structure Carries (c : Scene) (st : store.Store) (l : Load) : Prop where
  plan : Online c.P
  store : Stands c.P st c.x
  holder : c.j < c.P.terms.n.val
  slots : l.slots.1 + l.slots.2 ≤ c.P.terms.slots.val ∧ l.senders < 2 ^ c.P.terms.n.val
  count : 0 < l.count ∧ l.count < cap ∧ (l.places c.P).length < cap
  places : ∀ e ∈ l.places c.P, e.1 < c.P.steps.val.length ∧ (step c.P e.1).ring = l.ring ∧ e.2.1 < c.P.terms.slots.val ∧
    e.2.2 + (step c.P e.1).count.val ≤ if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then deg c.P * l.count else l.count
  apart : l.slots.2 ≤ 1 → (l.places c.P).Pairwise fun e e' => e.2.2 + (step c.P e.1).count.val ≤ e'.2.2
  there : ∀ e ∈ l.places c.P, ∀ w ∈ dotWires (step c.P e.1) ++ (step c.P e.1).form.toList.flatMap reads, (c.x.points w).There
  wide : ∀ n, l.ring = .Z n → l.Packed
  many : 1 < l.slots.2 → ∀ e ∈ l.places c.P, (step c.P e.1).packed.isSome
theorem Staged.carries (h : Staged c p st lines last) (h1 : 1 ≤ r) (h2 : r ≤ last) (hi : i ∈ c.taken lines r)
    (hr : LaneRing (loads c.P r)[i]!.ring ∨ ∃ n, (loads c.P r)[i]!.ring = .Z n) : Carries c st (loads c.P r)[i]! := by
  have L := h.plan.laid
  have m := at_mem (List.mem_range.1 (List.mem_filter.1 hi).1)
  have there (e) (he : e ∈ (loads c.P r)[i]!.places c.P) (w) (hw : w ∈ dotWires (step c.P e.1) ++ (step c.P e.1).form.toList.flatMap reads) :
      (c.x.points w).There := h.there w (by
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range'_1.2 (by omega), List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩⟩)
    exact List.mem_append_left _ (List.mem_append_left _ hw))
  generalize (loads c.P r)[i]! = l at m hr there ⊢
  have all : preparers c.P < 2 ^ c.P.terms.n.val := Nat.left_le_or.trans_lt L.parties.1
  have hj := Fit.members_lt all h.sheet.2.2.1
  have dm : 2 ≤ deg c.P := (degree_of L.terms).1.bounds.1
  have word {n} (h0 : 0 < n) (hn : n < cap) : 0 < wordCount (deg c.P) l.ring n ∧ wordCount (deg c.P) l.ring n < cap ∧
      n ≤ if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then deg c.P * wordCount (deg c.P) l.ring n else wordCount (deg c.P) l.ring n := by
    have := Nat.div_add_mod (n + deg c.P - 1) (deg c.P)
    have := Nat.mod_lt (n + deg c.P - 1) (show 0 < deg c.P by omega)
    have k : 0 < upto n (deg c.P) ∧ upto n (deg c.P) < cap ∧ n ≤ deg c.P * upto n (deg c.P) :=
      ⟨Nat.div_pos (by omega) (by omega), (Nat.div_lt_iff_lt_mul (by omega)).2 (by have := Nat.mul_le_mul_left (cap - 1) dm; have := Nat.sub_one_mul cap (deg c.P); have := Nat.le_mul_of_pos_left (deg c.P) (show 0 < cap by omega); omega),
        by unfold upto; omega⟩
    rcases hr with (e | e | e) | ⟨k, e⟩ <;> simp [wordCount, *]
  obtain ⟨t, most, b⟩ | ⟨q, b⟩ := Vectors.load_cases (Vectors.spaced L) h1 (h2.trans h.check.2.2.1) m
  · have e : l.places c.P = t := by rw [Load.places, b.carry]
    have w := b.count ▸ word b.full.1 b.full.2
    refine ⟨h.plan, h.store, hj, ⟨b.slots, b.senders ▸ all⟩, ⟨w.1, w.2.1, e ▸ b.length⟩, e ▸ fun x hx => ?_, e ▸ fun one => ?_, there, fun _ _ => ⟨t, b.carry⟩,
      e ▸ fun _ x hx => by simpa using congrArg Option.isSome (b.places x hx).2.2.1⟩
    · obtain ⟨k1, k2, -, -, k3, k4⟩ := b.places x hx
      exact ⟨k1, k2, k3.trans_le b.slots, k4.trans w.2.2⟩
    · refine List.pairwise_iff_getElem.2 fun x y hx hy lt => ?_
      have same (z) (hz : z ∈ t) : z.2.1 = l.slots.1 := by have := b.places z hz; omega
      have lanes (k) (hk : k < t.length) : t[k].2.2 = ((t.take k).map fun z => (step c.P z.1).count.val).sum := by
        rw [b.lanes k hk, Vectors.lanesOf, List.filter_eq_self.2 fun z hz => by simp [same z (List.mem_of_mem_take hz), same _ (List.getElem_mem hk)]]
      rw [lanes x hx, lanes y hy]
      refine le_trans (le_of_eq (by rw [List.take_succ_eq_append_getElem hx, List.map_append, List.sum_append]; simp only [List.map_singleton, List.sum_singleton])) (b := ((t.take (x + 1)).map fun z => (step c.P z.1).count.val).sum) ?_
      exact ((List.take_sublist_take_left lt).map _).sum_le_sum fun _ _ => Nat.zero_le _
  · have ok := L.toFramed.steps q b.place.1
    obtain ⟨run, R⟩ := h.plan.ruled b.place.1
    have e : l.count = wordCount (deg c.P) l.ring (step c.P q).count.val := by
      obtain ⟨-, -, w, rfl⟩ := b.place
      unfold single
      dsimp only
      split_ifs <;> rfl
    have w := e ▸ word ok.2.1 ok.2.2.1
    refine ⟨h.plan, h.store, hj, ⟨by rw [b.slots]; exact L.terms.2.2.2.2.1, by rw [b.senders, ← ok.2.2.2.2.2.2.1]; exact Nat.and_le_right.trans_lt all⟩,
      ⟨w.1, w.2.1, by rw [b.places, cap_eq]; simp⟩, by simpa [b.places] using ⟨b.place.1, b.ring.symm, ok.2.2.2.2.2.2.2.1, by simpa using w.2.2⟩,
      fun _ => by simp [b.places], there, fun n k => ?_, by simp [b.slots]⟩
    simpa [b.place.2.1] using (R.wide n (b.ring ▸ k)).1

theorem spot_mem {v : List (Usize × Usize × Usize)} {L} (hv : triples v = L) {k : ℕ} (hk : k < v.length) :
    ((v[k]!).1.val, (v[k]!).2.1.val, (v[k]!).2.2.val) ∈ L := hv ▸ (List.mem_map_of_mem (at_mem hk) : _ ∈ triples v)
theorem spot_next {v : List (Usize × Usize × Usize)} {L} (hv : triples v = L) {k : ℕ} (hk : k < v.length) :
    L.take (k + 1) = L.take k ++ [((v[k]!).1.val, (v[k]!).2.1.val, (v[k]!).2.2.val)] := by
  rw [← hv, List.take_succ_eq_append_getElem (by simpa using hk), Vectors.triples_get _ hk, getElem!_pos v k hk]
variable (h : Carries c st l) (ha : IsLoad a l)
include h ha
theorem carried_spec : firm.account.course.places c.P a ⦃ v => triples v.val = l.places c.P ⦄ := by
  have hp := h.places
  unfold firm.account.course.places
  rw [ha.2] at hp ⊢
  unfold Load.places at hp ⊢
  generalize a.carry = k at hp ⊢
  cases k
  case Packed s => dsimp only; rw [vecClone_eq _ (fun _ => rfl) s]; exact (spec_ok _).2 rfl
  all_goals
    rename_i q
    step with step_at (P := c.P) q (hp (q.val, (step c.P q.val).slot.val, 0) (by simp [carryOf])).1 as ⟨t, e⟩
    simp [lift, alloc.slice.Slice.into_vec, Array.make, triples, carryOf, e]
theorem factor_spec (hs : s.terms = c.P.terms ∧ s.j.val = c.j) (hr : LaneRing l.ring) (k : Usize) (hk : k.val < c.P.terms.slots.val) :
    Sheet.factor s a k ⦃ x => IsFactor (deg c.P) (classAt l.ring) x (c.factor l k.val) ⦄ := by
  have sl := h.slots
  have F := factors c.P.terms s.j a.ask.slots.1 a.ask.slots.2 a.senders h.plan.laid.terms (hs.2 ▸ h.holder) (by rw [ha.2] at sl; exact sl.1)
    (by rw [ha.2] at sl; exact sl.2) |>.2.2 k hk
  have small : classNo a.ask.class < 3 := by rw [ha.1]; rcases hr with e | e | e <;> rw [e] <;> decide
  unfold Sheet.factor Scene.factor
  rw [← Vectors.class_at ha.1, hs.1, ← hs.2, ha.2]
  cases e : a.carry <;> simp only [Load.Packed, carryOf, reduceCtorEq, exists_false, if_false, Carry.packed.injEq, exists_eq', if_true]
  exacts [F.1 _, F.2.2 _ small, F.2.2 _ small, F.2.2 _ small]
omit ha in
theorem all_linear_spec (hr : LaneRing l.ring) (v : Slice (Usize × Usize × Usize)) (hv : triples v.val = l.places c.P) :
    firm.account.rows.all_linear c.P v ⦃ x => x = .Ok () ⦄ := by
  unfold firm.account.rows.all_linear firm.account.rows.all_linear_loop
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial (fun k it it' _ lt e _ => ?_) fun it it' e _ => by simp [firm.account.rows.all_linear_loop.body, e]
  have lt : k.val < v.val.length := by simpa using lt
  have m := spot_mem hv lt
  simp only [firm.account.rows.all_linear_loop.body, e, slice_at v _ lt, bind_tc_ok, uncurry_apply_pair]
  generalize v.val[k.val]! = t at m ⊢
  obtain ⟨q, _, _⟩ := t
  obtain ⟨k1, k2, -⟩ := h.places _ m
  dsimp only at k1 k2
  have R := (h.plan.ruled k1).2
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (R.form.resolve_left (by rcases hr with e | e | e <;> simp [k2, e, IsWholeRing]))
  have star : f.star = none := Option.eq_none_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨_, -, k⟩ := ((h.plan.laid.toFramed.steps _ k1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f ef).1.1 x hx
    rcases hr with e | e | e <;> simp [k2, e] at k
  step with step_at (P := c.P) q k1 as ⟨z, ez⟩
  simp [ez, ef, firm.account.rows.linear_only, alloc.vec.Vec.is_empty, R.plain f ef, star]
omit h ha in
/-- The points of a wire in the store. -/
theorem point_at (hs : Stands c.P st c.x) (w : Wire) (hw : w.val < c.P.nodes.val.length) : store.Store.point st w = ok st.points.val[w.val]! :=
  Dots.point_eq (by rw [getElem!_pos st.points.val _ (hs.points.1 ▸ hw)]; exact List.getElem?_eq_getElem _)

end Refine.SeedEngineFirm.Proof.Sheet.Run
