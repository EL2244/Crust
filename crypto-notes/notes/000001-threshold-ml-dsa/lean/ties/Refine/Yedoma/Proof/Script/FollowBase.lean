import Refine.Yedoma.Proof.Script.Keeps
import Refine.Yedoma.Proof.Script.ReadLists
import Refine.Yedoma.Proof.Request
/-! # Calls on the program of a script, and its small functions -/
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64)
variable [X : Engine] {α : Type} {c : sign.Script} {t : Script}

theorem on_answers {fits : Prop} {f : X.Program → Result (α × X.Program)} {a}
    (h : on (answers fits f) (.of c) = some (a, t)) : fits ∧ ∃ p, f c.program = ok (a, p) ∧ t = .of { c with program := p } := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  exact ⟨(run_answers.1 e).1, p, (run_answers.1 e).2, rfl⟩
theorem on_changes {fits : Prop} {f : X.Program → Result X.Program} {u}
    (h : on (changes fits f) (.of c) = some (u, t)) : fits ∧ ∃ p, f c.program = ok p ∧ t = .of { c with program := p } := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  exact ⟨(run_changes.1 e).1, p, (run_changes.1 e).2, rfl⟩
theorem named_call {a i : Usize} {k n u} (h : on (Build.named k n) (.of c) = some (u, t)) (ea : a.val = k) (ei : i.val = n) :
    ∃ p, yedoma.seed_engine.program.runs.Program.named c.program a i = ok p ∧ t = .of { c with program := p } := by
  subst ea ei
  obtain ⟨-, p, e, rfl⟩ := on_changes h
  simp only [word_of_val] at e
  exact ⟨p, e, rfl⟩
theorem turn_call {a : Usize} {k u} (h : on (Build.turnTo k) (.of c) = some (u, t)) (ea : a.val = k) :
    ∃ p, yedoma.seed_engine.program.Program.turn_to c.program a = ok p ∧ t = .of { c with program := p } := by
  subst ea
  obtain ⟨-, p, e, rfl⟩ := on_changes h
  simp only [word_of_val] at e
  exact ⟨p, e, rfl⟩
theorem pack_call {b u} (h : on (Build.pack b) (.of c) = some (u, t)) :
    ∃ p, yedoma.seed_engine.program.Program.pack c.program b = ok p ∧ t = .of { c with program := p } := (on_changes h).2
theorem tag_call {r u} (h : on (Build.tag r) (.of c) = some (u, t)) :
    ∃ p, yedoma.seed_engine.program.runs.Program.tag c.program r = ok p ∧ t = .of { c with program := p } := (on_changes h).2
theorem pack_word (c : sign.Script) : decide (c.p.slots > 1#usize) = decide (1 < (Script.of c).p.slots) :=
  decide_eq_decide.2 (by simp [Script.of, Profile.of])
omit X in
theorem rule_eq {r : U64} {i : ℕ} (h : r.val = 2 ^ i) (hi : i < 64) : (⟨.ofNat _ (2 ^ i)⟩ : U64) = r := by
  apply UScalar.eq_of_val_eq
  rw [h]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hi)
theorem tagged_call {i u} {r : U64} (h : tagged i (.of c) = some (u, t)) (e : r.val = 2 ^ i) (hi : i < 64) :
    ∃ p, yedoma.seed_engine.program.runs.Program.tag c.program r = ok p ∧ t = .of { c with program := p } := by
  rw [← rule_eq e hi]; exact tag_call h
omit X in
theorem rules : (rule.FETCH_ROWS ⦃ r => r.val = 2 ^ 44 ⦄) ∧ (rule.SHIFT_ROWS ⦃ r => r.val = 2 ^ 45 ⦄) ∧
    (rule.MARK_ROWS ⦃ r => r.val = 2 ^ 46 ⦄) ∧ (rule.TOP_ROWS ⦃ r => r.val = 2 ^ 47 ⦄) ∧ (rule.NEXT_GATE ⦃ _ => True ⦄) ∧
    (rule.TOP_FROM_ALL ⦃ _ => True ⦄) ∧ rule.CHECKS ⦃ a => nats a.val = [2 ^ 48, 2 ^ 49, 2 ^ 50] ⦄ := by
  unfold rule.FETCH_ROWS rule.SHIFT_ROWS rule.MARK_ROWS rule.TOP_ROWS rule.NEXT_GATE rule.TOP_FROM_ALL rule.CHECKS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> step* <;> simp_all [nats, U64.size, U64.numBits]
omit X in
theorem form_linear (w : Wire) : seed_engine.program.Form.impl.linear w = ok (form [] (some w)) := by
  simp only [seed_engine.program.Form.impl.linear, form]
  rw [show vec ([] : List (Wire × Wire)) = alloc.vec.Vec.new _ from vec_of_val (alloc.vec.Vec.new _)]
theorem open_call {w U} {r : Usize} {k u} (h : on (Build.open [] (some w) U k) (.of c) = some (u, t)) (e : r.val = k) :
    ∃ p, yedoma.seed_engine.program.Program.open c.program (form [] (some w)) U r = ok (u, p) ∧ t = .of { c with program := p } := by
  subst e
  obtain ⟨-, p, e, rfl⟩ := on_answers h
  simp only [word_of_val] at e
  exact ⟨p, e, rfl⟩
omit X in
theorem dot_eq {d : Dot} {a b z} (h : product d = (a, b, z)) : dotOf a b z = d := by
  cases h; simp [dotOf, view]
theorem keep_dot_call {d : Dot} {a b z U} {r : Usize} {k u} (h : on (Build.keepDot a b z U k) (.of c) = some (u, t))
    (ed : product d = (a, b, z)) (e : r.val = k) :
    ∃ p, yedoma.seed_engine.program.Program.keep_dot c.program d U r = ok (u, p) ∧ t = .of { c with program := p } := by
  subst e
  obtain ⟨-, p, e, rfl⟩ := on_answers h
  simp only [word_of_val, dot_eq ed] at e
  exact ⟨p, e, rfl⟩
theorem open_dot_call {d : Dot} {a b z w U} {r : Usize} {k u} (h : on (Build.openDot a b z w U k) (.of c) = some (u, t))
    (ed : product d = (a, b, z)) (e : r.val = k) :
    ∃ p, yedoma.seed_engine.program.Program.open_dot c.program d (some w) U r = ok (u, p) ∧ t = .of { c with program := p } := by
  subst e
  obtain ⟨-, p, e, rfl⟩ := on_answers h
  simp only [word_of_val, dot_eq ed] at e
  exact ⟨p, e, rfl⟩
theorem early_call {d : Dot} {v : View} {l a b z w} {r : Usize} {k u} (h : on (Build.early l a b z w k) (.of c) = some (u, t))
    (ed : product d = (a, b, z)) (ev : view l = v) (e : r.val = k) :
    ∃ p, yedoma.seed_engine.program.runs.Program.early c.program v d w r = ok (u, p) ∧ t = .of { c with program := p } := by
  subst e ev
  obtain ⟨-, p, e, rfl⟩ := on_answers h
  simp only [word_of_val, dot_eq ed] at e
  exact ⟨p, e, rfl⟩
theorem verdict_call {x k} (h : on (Build.verdict x) (.of c) = some (k, t)) :
    ∃ v, yedoma.seed_engine.program.runs.Program.verdict c.program x = ok v ∧ v.val = k ∧ t = .of c := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  obtain ⟨v, e', g, rfl⟩ := run_reads.1 e
  exact ⟨v, e', (under_eq.1 g).1, rfl⟩

section Words
omit X
theorem vec_get (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val] ⦄ := by step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem vec_mut (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val], v.set i) := by
  have : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = (v.val[i.val], v.set i) ⦄ := by
    step as ⟨x, hx, hb⟩; exact Prod.ext hx hb
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem slice_get (v : Slice α) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  have : Slice.index_usize v i ⦃ x => x = v.val[i.val] ⦄ := by step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem arr_get {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) : Array.index_usize v i = ok v.val[i.val] := by
  have : Array.index_usize v i ⦃ x => x = v.val[i.val] ⦄ := by step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem arr_mut {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) :
    Array.index_mut_usize v i = ok (v.val[i.val], v.set i) := by
  have : Array.index_mut_usize v i ⦃ x => x = (v.val[i.val], v.set i) ⦄ := by
    step as ⟨x, hx, hb⟩; exact Prod.ext hx hb
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem vec_push (v : alloc.vec.Vec α) (x : α) (h : v.val.length < lanes) : ∃ w, v.push x = ok w ∧ w.val = v.val ++ [x] :=
  spec_imp_exists (alloc.vec.Vec.push_spec v x (by have := usize_big; simp only [lanes] at h; omega))
theorem succ_word (k : Usize) (h : k.val ≤ 2 ^ 31) : ∃ j, k + 1#usize = ok j ∧ j.val = k.val + 1 :=
  spec_imp_exists (Usize.add_spec (by scalar_tac))
theorem arr_same {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) : v.set i v.val[i.val] = v := by
  ext1; simp
end Words

/-- want, with the new state written out. -/
theorem want_call {ring} {n : Usize} {k what} {w : sign.Want} {a} (h : want ring k what (.of c) = some (a, t)) (e : n.val = k)
    (ew : Want.of w = what) : k < lanes ∧ ∃ p v, sign.Script.want c ring n w = ok (a, { c with program := p, wants := v }) ∧
      t = .of { c with program := p, wants := v } := by
  subst e ew
  obtain ⟨p, e, hl, rfl⟩ := run_want.1 h
  obtain ⟨hf, e⟩ := run_answers.1 e
  have := lanes_le
  have hv : c.wants.val.length < Usize.max := by simp [Script.of] at hl; omega
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec c.wants (a, w) hv)
  refine ⟨hf.1, p, v, ?_, by simp [Script.of, hv]⟩
  have e' : X.program_given c.program ring n c.done 0#u32 = ok (a, p) := by simpa [Script.of] using e
  simp [sign.Script.want, yedoma.seed_engine.program.Program.given, e', ev]

theorem attempt_of {a : Usize} {k x} (h : attempt k (.of c) = some (x, t)) (e : a.val = k) :
    ∃ h : a.val < c.tries.val.length, x = .of c.tries.val[a.val] ∧ t = .of c := by
  subst e
  obtain ⟨h1, e⟩ := run_attempt.1 h
  cases e
  exact ⟨by simpa [Script.of] using h1, by simp [Script.of], rfl⟩
theorem places_of {a part : Usize} {k j x} (h : places k j (.of c) = some (x, t)) (e : a.val = k) (e' : part.val = j) :
    ∃ h : a.val < c.tries.val.length, ∃ h' : part.val < c.tries.val[a.val].parts.val.length,
      x = .of c.tries.val[a.val].parts.val[part.val] ∧ t = .of c := by
  subst e e'
  obtain ⟨h1, h', e⟩ := run_places.1 h
  cases e
  exact ⟨by simpa [Script.of] using h1, by simpa [Script.of, Try.of] using h', by simp [Script.of, Try.of], rfl⟩
theorem edit_of {a part : Usize} {k j f u} (h : edit k j f (.of c) = some (u, t)) (e : a.val = k) (e' : part.val = j) :
    ∃ h : a.val < c.tries.val.length, ∃ h' : part.val < c.tries.val[a.val].parts.val.length,
      (f (.of c.tries.val[a.val].parts.val[part.val])).Small ∧ ∀ x, Places.of x = f (.of c.tries.val[a.val].parts.val[part.val]) →
        t = .of { c with tries := c.tries.set a { c.tries.val[a.val] with parts := c.tries.val[a.val].parts.set part x } } := by
  subst e e'
  obtain ⟨h1, h', hs, e⟩ := run_edit.1 h
  cases e
  refine ⟨by simpa [Script.of] using h1, by simpa [Script.of, Try.of] using h', by simpa [Script.of, Try.of] using hs, fun x hx => ?_⟩
  simp [Script.of, Try.of, hx, List.map_set]
/-- Plain, one round later. -/
def Script.Fine (s : Script) : Prop := s.p.Valid ∧ 0 < card s.online ∧ s.done ≤ 2 ^ 31 ∧ s.tries.length ≤ 16 ∧ ∀ t ∈ s.tries, t.facts.Fits s.p
theorem Same.fine {s t : Script} (a : Same s t) (h : s.Fine) : t.Fine := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨a.p ▸ h1, a.online ▸ h2, a.done ▸ h3, a.length ▸ h4, fun x hx => ?_⟩
  have : x.facts ∈ s.tries.map (·.facts) := a.facts ▸ List.mem_map_of_mem hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 this
  rw [a.p, ← e]; exact h5 y hy
theorem Script.Fine.fits (h : (Script.of c).Fine) {a : ℕ} (ha : a < c.tries.val.length) :
    (Facts.of c.tries.val[a].facts).Fits (.of c.p) :=
  h.2.2.2.2 (.of c.tries.val[a]) (List.mem_map_of_mem (List.getElem_mem ha))

/-- A view as a side. -/
def sideOf (v : View) : Side Wire := ⟨v.wire, v.start.val, v.row.val, v.step.val⟩
omit X in
theorem view_side (v : View) : view (sideOf v) = v := by simp [view, sideOf]
omit X in
@[step] theorem plain_word (w : Wire) (row : Usize) (h : row.val < 2 ^ 31) : sign.plain w row ⦃ v => sideOf v = plain w row.val ⦄ := by
  unfold sign.plain
  step with UScalar.hcast_inBounds_spec as ⟨i, hi⟩
  simp [sideOf, plain, hi]
omit X in
theorem product_mk (a b : View) (o n k i : Usize) : product ⟨a, b, o, n, k, i⟩ = (sideOf a, sideOf b, ⟨o.val, n.val, k.val, i.val⟩) := rfl
omit X in
theorem cut_le (total i count : ℕ) (h : i < count) : cut total i count ≤ cut total (i + 1) count := by
  unfold cut
  rw [if_neg (by omega)]
  split
  · calc total * i / count / 8 * 8 ≤ total * i / count := Nat.div_mul_le_self _ _
      _ ≤ total := Nat.div_le_of_le_mul (by nlinarith)
  · exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.div_le_div_right (by nlinarith)))
omit X in
@[step] theorem cut_word (h64 : Words64) (total i count : Usize) (ht : total.val < lanes) (hi : i.val ≤ count.val) (hc : count.val < 64) :
    sign.cut total i count ⦃ r => r.val = cut total.val i.val count.val ⦄ := by
  have : total.val * i.val ≤ 2 ^ 24 * 64 := Nat.mul_le_mul (by simp [lanes] at ht; omega) (by omega)
  have : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from h64]
  unfold sign.cut cut
  split
  · simp [*]
  · have : i.val ≠ count.val := by scalar_tac
    step*
omit X in
theorem parts_shape (part : Usize) (h : part.val < 3) : ∃ k s, Array.index_usize sign.PARTS part = ok k ∧ profile.Kind.shape k = ok s ∧
    s.places.val = (partShape part.val).places ∧ s.inner.val = (partShape part.val).inner ∧ s.slots.val = (partShape part.val).slots := by
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Array.index_usize_spec sign.PARTS part (by simpa using h))
  have shape_spec : profile.Kind.shape k ⦃ s => Shape.of s = shape k ⦄ := by
    cases k <;> simp [profile.Kind.shape, Shape.of, shape, nats, profile.LOW]
  obtain ⟨s, es, hs⟩ := spec_imp_exists shape_spec
  have : Shape.of s = partShape part.val := by
    rw [hs]
    obtain h | h | h : part.val = 0 ∨ part.val = 1 ∨ part.val = 2 := by omega
    all_goals simp [hk, sign.PARTS, h, partShape, partKind]
  exact ⟨k, s, ek, es, by rw [← this]; rfl, by rw [← this]; rfl, by rw [← this]; rfl⟩
omit X in
theorem shape_small (part : ℕ) : (partShape part).slots ≤ 26 ∧ (partShape part).inner ≤ 6 ∧ (partShape part).places ≤ 1536 := by
  unfold partShape partKind; split <;> decide
omit X in
theorem held_word (h64 : Words64) (f : sign.Facts) (p : profile.Profile) (part s : Usize) (hp : (Profile.of p).Valid)
    (hpart : part.val < 3) (hf : (Facts.of f).Fits (.of p)) :
    sign.Facts.held_in f p part s ⦃ r => nats r.val = (Facts.of f).heldIn (.of p) part.val s.val ⦄ := by
  refine (Proof.onRequests h64).2.2.2.1 f |>.2 p part s hp hpart ?_
  have h3 : part.val < (Facts.of f).index.length := hf.1 ▸ hpart
  have := hf.2.2.1 _ (List.getElem_mem h3)
  rw [getElem!_pos (Facts.of f).index part.val h3]; omega
omit X in
theorem slots_word (h64 : Words64) (f : sign.Facts) : sign.Facts.slots f ⦃ r => nats r.val = (Facts.of f).slots ⦄ :=
  ((Proof.onRequests h64).2.2.2.1 f).1

end Refine.Yedoma.Sign
