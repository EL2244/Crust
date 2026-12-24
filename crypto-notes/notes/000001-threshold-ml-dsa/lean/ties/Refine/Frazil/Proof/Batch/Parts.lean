import Refine.Frazil.Proof.Batch.Lifts
import Refine.Frazil.Proof.Tables.Laws
/-! # Nonces and kits follow their scripts -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical ControlFlow
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout Builder)
open frazil.tables (Table Constants Terms)
open seed_engine.program (Plan Program Wire Public)
open Script Tables Tables.Proof Refine.Frazil.Proof
variable {p : Profile} {k : Constants} {o : Order}

theorem model_eq (p : Profile) : model p.row = rowOf p := by unfold rowOf; cases p.row <;> rfl
theorem shaped (hk : tables.constants p.row = ok k) : Tables.Shaped k (rowOf p) := by
  have := laws_holds p.row
  rw [hk, spec_ok] at this
  exact model_eq p ▸ this.1
theorem row_facts (p : Profile) : 1 ≤ (rowOf p).t₁ ∧ ((rowOf p).digits.map (·.1)).sum + 1 + Nat.log 2 (cells p) = 22 ∧
    (rowOf p).k₀ < 2 ^ Nat.log 2 (cells p) ∧ 2 ^ Nat.log 2 (cells p) = cells p := by
  unfold cells rowOf
  cases p.row <;> decide
theorem cell_facts (h : Tables.Shaped k (rowOf p)) {a : ℕ} (ha : a < 2) : Fit k.cells.val[a]! (4 + a) ∧
    FitRows (k.rows.val[a]!).val (3 + a) ((k.cells.val[a]!).bits.val + 1) := by
  obtain ⟨x, y, e, f1, b1, f2, b2⟩ := h.cells
  have := (row_facts p).1
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · rw [e]; exact ⟨f1, by rw [show [x, y][0]! = x from rfl, b1, Nat.sub_add_cancel this]; exact h.rows.1⟩
  · rw [e]; exact ⟨f2, by rw [show [x, y][1]! = y from rfl, b2]; exact h.rows.2⟩
theorem array_at {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by rw [SeedEngine.Proof.Gr.aget v i h, spec_ok]

/-- The digits of the value of an alias table. -/
theorem digit_forms_sim (b : Builder) (T : Table) (w : Usize) (f : alloc.vec.Vec U128) (index rest : Slice Wire) {bits : List Wire}
    (hT : Fit T w.val) (hb : bits.length = w.val + T.bits.val) (hi : index.val = bits.take w.val) (hr : rest.val = bits.drop w.val)
    (hf : f.val.length = w.val ∧ ∀ i < w.val, ∀ x, ((f.val[i]!).val.testBit x = true) = (x < 2 ^ w.val ∧ x.testBit i)) :
    Sim (tables.alias builder b T f.deref index rest) (digitForms T w.val bits b)
      (Made w.val fun t => other T 0 = 0 → t.one = false) := by
  have li : index.val.length = w.val := by rw [hi, List.length_take]; omega
  have e : f.deref.val.map (·.val.testBit) = (List.range w.val).map fun i x => decide (x < 2 ^ w.val ∧ x.testBit i) := by
    rw [dval]
    refine List.ext_getElem (by simp [hf.1]) fun i h₁ h₂ => funext fun x => ?_
    have hi : i < w.val := by simpa using h₂
    have := hf.2 i hi x
    rw [getElem!_pos f.val i (by omega)] at this
    simp only [List.getElem_map, List.getElem_range]
    rw [Bool.eq_iff_iff, this, decide_eq_true_eq]
  have := alias_sim builder b T f.deref index rest (li ▸ hT) (by rw [hr, List.length_drop]; omega)
  rw [e, calls_eq, hi, hr, dval, hf.1] at this
  refine this.mono fun a s h => ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun z => (h.2 t ht).2 z fun φ hφ => ?_⟩⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hφ
  have := hf.2 i (by omega) 0
  rw [getElem!_pos f.val i lt] at this
  simpa using this

theorem magnitude_sim (hk : tables.constants p.row = ok k) (b : Builder) (short : Bool) (a : Usize) (ha : a.val < 2) (bits : Slice Wire)
    (hb : bits.val.length = 4 + a.val + (k.cells.val[a.val]!).bits.val) :
    Sim (Builder.magnitude b p short a bits) ((if short then digitForms k.cells.val[a.val]! (4 + a.val) bits.val else
      rows gates (nats (k.rows.val[a.val]!).val) (bits.val.take (4 + a.val - 1)) (bits.val.drop (4 + a.val - 1))) b)
      (Made (4 + a.val) fun t => short = false → Zeroed (nats (k.rows.val[a.val]!).val) (3 + a.val) ((k.cells.val[a.val]!).bits.val + 1) → t.one = false) := by
  obtain ⟨fit, fitRows⟩ := cell_facts (shaped hk) ha
  unfold Builder.magnitude
  rw [hk, bind_tc_ok]
  refine .step (array_at _ a ha) fun T hT => .step (index_spec T _ (hT ▸ fit)) fun w hw => ?_
  split
  · refine .step (array_at _ a ha) fun T' hT' => .step (digits_spec w (by omega)) fun f hf => ?_
    refine .step (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ bits (by simp; omega)) fun s1 h1 => ?_
    refine .step (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ bits (by simp; omega)) fun s2 h2 => ?_
    rw [← hw, hT']
    exact (digit_forms_sim b _ w f s1 s2 (hw ▸ fit) (by omega) (by simpa [List.slice] using h1.1) h2.1 hf).mono
      fun _ _ h => ⟨h.1, fun t ht => ⟨(h.2 t ht).1, by simp [*]⟩⟩
  · refine .step (array_at _ a ha) fun v hv => .step (Usize.sub_spec (x := w) (y := 1#usize) (by scalar_tac)) fun i hi => ?_
    have hi : i.val = 4 + a.val - 1 := by scalar_tac
    refine .step (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ bits (by simp; omega)) fun s1 h1 => ?_
    refine .step (Usize.sub_spec (x := w) (y := 1#usize) (by scalar_tac)) fun j hj => ?_
    have hj : j.val = 4 + a.val - 1 := by scalar_tac
    refine .step (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ bits (by simp; omega)) fun s2 h2 => ?_
    have e1 : s1.val = bits.val.take (4 + a.val - 1) := by simpa [List.slice, hi] using h1.1
    have e2 : s2.val = bits.val.drop (4 + a.val - 1) := hj ▸ h2.1
    have l1 : s1.val.length = 3 + a.val := by rw [e1, List.length_take]; omega
    have := rows_sim builder b v.deref s1 s2 (by rw [dval, hv, l1, e2, List.length_drop, hb]; convert fitRows using 1; omega)
    rw [calls_eq, dval, l1, show s2.val.length = (k.cells.val[a.val]!).bits.val + 1 by rw [e2, List.length_drop, hb]; omega, e1, e2,
      show 3 + a.val + 1 = 4 + a.val by omega] at this
    rw [← hv]
    exact this.mono fun _ _ h => ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun _ => (h.2 t ht).2⟩⟩

theorem part_sim (hk : tables.constants p.row = ok k) (b : Builder) (a lanes : Usize) (ha : a.val < 2) :
    Sim (Builder.part b p o.short a lanes 0#usize) (part p k o a.val lanes.val b) fun x s =>
      x.1.1.val = s.1.1 ∧ x.1.2.val = s.1.2 ∧ x.2 = s.2 ∧ s.1.1.length = 5 + a.val := by
  obtain ⟨fit, -⟩ := cell_facts (shaped hk) ha
  have rb := ringBits_le p
  have ra : 16 ≤ ringBits p a.val := by unfold ringBits at *; omega
  have := fit.bits
  unfold Builder.part part
  rw [hk, bind_tc_ok]
  refine .step (array_at _ a ha) fun T hT => .step (index_spec T _ (hT ▸ fit)) fun w hw => .step (array_at _ a ha) fun T' hT' => ?_
  refine .step (Usize.add_spec (x := w) (y := T'.bits) (by rw [hT']; scalar_tac)) fun c hc => ?_
  simp only [run_bind]
  rw [← hw, ← hT', ← hc]
  refine .bind' (fair_sim b c lanes) ?_
  rintro ⟨bits, b1⟩ ⟨_, _⟩ ⟨h1, l1, rfl⟩
  obtain rfl : bits.val = _ := by simpa using h1
  refine .step (ring_spec p a ha) fun n hn => ?_
  rw [← hn]
  refine .bind' (lifts_sim b1 n w lanes (by omega)) ?_
  rintro ⟨lifts, b2⟩ ⟨_, _⟩ ⟨h2, l2, rfl⟩
  obtain rfl : lifts.val = _ := by simpa using h2
  refine .step (ring_spec p a ha) fun n' hn' => .step (Usize.sub_spec (x := n') (y := 0#usize) (by scalar_tac)) fun j hj => ?_
  rw [show n.val = j.val by scalar_tac]
  refine .bind' (lift_sim b2 j lanes) ?_
  rintro ⟨sign, b3⟩ _ rfl
  dsimp only at l1 l2
  refine .step (alloc.vec.Vec.push_spec lifts sign (by scalar_tac)) fun all hall => ?_
  have mg := magnitude_sim hk b3 o.short a ha bits.deref (by rw [dval, l1, hc, hw, hT'])
  rw [dval, ← hw, ← hT'] at mg
  refine .bind' mg ?_
  rintro ⟨sums, b4⟩ ⟨_, _⟩ ⟨⟨rfl, l4, rfl⟩, h4⟩
  refine .step (alloc.vec.Vec.index_usize_spec all w (by simp [hall]; omega)) fun l hl => ?_
  obtain rfl : l = sign := by simp [hl, hall, ← l2]
  refine .bind' (call_sim rfl) ?_
  rintro ⟨s, c1⟩ _ rfl
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine .left (under_sim (pre := []) (post := []) _ sums (some s) all.slice 0#usize (fun t ht => ⟨(h4 t ht).1, fun _ => by simp⟩)
    (by rw [List.nil_append, List.append_nil]; exact hall) rfl (by dsimp only at l4; simp; omega)) ?_
  rintro ⟨r, b5, out⟩ s ⟨e1, e2, e3, e4⟩
  refine (spec_ok _).2 ⟨by simpa using e3, e1, e2, ?_⟩
  rw [e4]; simp; omega

theorem make_val {α : Type} {n : Usize} (l : List α) (h) : (Array.make n l h).val = l := by simp
theorem added_two {l : Nonces} {x y} (h : l.added.val = [x, y]) {a : ℕ} (ha : a < 2) {s t} :
    (shownOf l a = s ∧ piecesOf l a = t) ↔ (if a = 0 then x else y).shown.val = s ∧ (if a = 0 then x else y).pieces.val = t := by
  unfold shownOf piecesOf; rw [h]; interval_cases a <;> simp
theorem nothing_added : batch.levers.Added.Insts.CoreDefaultDefault.default = ok ⟨vector [], vector []⟩ := by
  simp only [batch.levers.Added.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  rw [← vector_of (v := alloc.vec.Vec.new Wire) (l := []) (by simp)]
theorem nonces_sim (hk : tables.constants p.row = ok k) (hr : ¬ Redraws p) (b : Builder) (count : Usize) (hc : count.val ≤ 128) :
    Sim (Builder.nonces b p o.short count 0#usize) (nonces p k o count.val b) fun x s =>
      x = s ∧ (ofNonces x.1 0).length = 5 ∧ (ofNonces x.1 1).length = 6 ∧ ∀ a < 2, shownOf x.1 a = [] ∧ piecesOf x.1 a = [] := by
  unfold Builder.nonces nonces anyPart
  simp only [run_bind, if_pos hr, run_map, bind_assoc, bind_tc_ok]
  refine .step (places_spec 0#usize (by simp)) fun a ha => .step (Usize.mul_spec (x := a) (y := count) (by
    rw [show a.val = 1280 from ha]; scalar_tac)) fun la hla => ?_
  rw [← show a.val = 1280 from ha, ← hla]
  refine .bind' (part_sim hk b 0#usize la (by simp)) ?_
  rintro ⟨⟨first, early⟩, b1⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, l1⟩
  refine .step (places_spec 1#usize (by simp)) fun c hc' => .step (Usize.mul_spec (x := c) (y := count) (by
    rw [show c.val = 1536 from hc']; scalar_tac)) fun lc hlc => ?_
  rw [← show c.val = 1536 from hc', ← hlc]
  refine .bind' (part_sim hk b1 1#usize lc (by simp)) ?_
  rintro ⟨⟨second, late⟩, b2⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, l2⟩
  refine .step (ring_spec p 0#usize (by simp)) fun n hn => .step (Usize.mul_spec (x := profile.BOTH) (y := count) (by
    rw [BOTH_val]; scalar_tac)) fun lx hlx => .step (core.cmp.Ord.max.trait_default_Usize.spec early late) fun m hm => ?_
  have hm : m.val = max early.val late.val := by rw [hm]; simp
  rw [BOTH_val] at hlx
  simp only [call, run_bind, map_bind, given, opens, ← hm, ← hlx, ← show n.val = ringBits p 0 from hn, word_self, word_zero, set_self,
    ← word_of BOTH_val]
  refine .bind' (.refl _) ?_
  rintro ⟨x, c1⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨key, c2⟩ _ rfl
  refine .step (Usize.mul_spec (x := 256#usize) (y := count) (by scalar_tac)) fun lm hlm => ?_
  rw [← word_of (show lm.val = 256 * count.val by simpa using hlm)]
  refine .bind' (.refl _) ?_
  rintro ⟨minus, c3⟩ _ rfl
  simp only [uncurry_apply_pair, Script.star, toVec_nil]
  refine .bind' (.refl _) ?_
  rintro ⟨shown, c4⟩ _ rfl
  simp only [uncurry_apply_pair, run_pure, map_ok, vector_val]
  refine .step (P := fun a => a = .make 2#usize [⟨vector [], vector []⟩, ⟨vector [], vector []⟩]) (by
    simp only [core.default.DefaultArray.default, nothing_added, bind_tc_ok, spec_ok]; rfl) ?_
  rintro _ rfl
  exact .ret ⟨rfl, by simpa [ofNonces, Array.make] using l1, by simpa [ofNonces, Array.make] using l2, fun a ha => by
    rw [added_two (x := ⟨vector [], vector []⟩) (y := ⟨vector [], vector []⟩) rfl ha]; split <;> simp [vector]⟩

end Refine.Frazil.Batch
