import Refine.GlazeLevers.Statement.Chain
import Refine.GlazeLevers.Proof.Layout.Calls
import Refine.GlazeJoined.Proof.Sign.Base
/-! # The chain meets its laws -/
noncomputable section
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow Classical
open Glaze (Words64)
open Lay

namespace Links
theorem advance_at (c : Chain) (word : Bool) {b} (hb : b < c.steps.length) :
    (c.advance word).steps[b]! = if c.steps[b]! < c.ready then c.steps[b]! + 1 else c.steps[b]! := by
  simp [Chain.advance, List.getElem!_eq_getElem?_getD, List.getElem?_append_left, hb]
theorem keep_list (P : ℕ → Prop) [DecidablePred P] {β : Type} (f : ℕ → β) (l : List ℕ) : l.flatMap (fun i => if P i then [f i] else []) = (l.filter P).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : P a <;> simp [c, ih]
/-- A loop that pushes at most one item a turn, on any count of turns. -/
theorem grow {α β : Type} (R : α → β → Prop) (g : ℕ → List β) (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (b : Usize) (hg : ∀ i, (g i).length ≤ 1)
    (hs : ∀ (i : Usize) it it' v u, i.val < b.val → nextOf it = ok (some i, it') → List.Forall₂ R v.val u → v.val.length < Usize.max →
      body (it, v) ⦃ r => ∃ v', r = cont (it', v') ∧ List.Forall₂ R v'.val (u ++ g i.val) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, b⟩, alloc.vec.Vec.new α) ⦃ r => List.Forall₂ R r.val ((List.range b.val).flatMap g) ⦄ := by
  refine index_loop body (fun k v => List.Forall₂ R v.val ((List.range k).flatMap g) ∧ v.val.length ≤ k) _ _ b _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' v hi nx ⟨hv, hl⟩
    refine spec_mono (hs i it it' v _ hi nx hv (by scalar_tac)) ?_
    rintro _ ⟨v', rfl, h'⟩
    refine ⟨v', rfl, by simpa [List.range_succ] using h', ?_⟩
    have := hg i.val
    rw [h'.length_eq, List.length_append, ← hv.length_eq]; omega
  · rintro it it' v nx ⟨hv, -⟩
    exact spec_mono (hd it it' v nx) fun r hr => ⟨v, hr, hv⟩
theorem put {α β : Type} {R : α → β → Prop} {v : alloc.vec.Vec α} {u : List β} (h : List.Forall₂ R v.val u) (hl : v.val.length < Usize.max) {x y} (hx : R x y) :
    alloc.vec.Vec.push v x ⦃ r => List.Forall₂ R r.val (u ++ [y]) ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x hl) fun r hr => by rw [hr]; exact List.rel_append h (.cons hx .nil)

variable {x : chain.Chain} {c : Chain} (h : ChainIs x c)
include h
theorem squared_spec : x.squared ⦃ r => nats r.val = c.squared ⦄ := by
  subst h
  unfold chain.Chain.squared chain.Chain.squared_loop
  refine spec_mono (grow (fun (a : Usize) (b : ℕ) => a.val = b) (fun i => if (nats x.steps.val)[i]! = 0 then [i] else []) _ _ (fun i => by split <;> simp) ?_ ?_) fun r hr => ?_
  · intro i it it' v u hi nx hv hl
    have hi : i.val < x.steps.val.length := by simpa using hi
    simp only [chain.Chain.squared_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨s, hs⟩
    have e : (nats x.steps.val)[i.val]! = s.val := by rw [at_nats hi, hs]; try simp [hi]
    split
    · rename_i d
      exact spec_bind (put hv hl (y := i.val) rfl) fun v' hv' => (spec_ok _).2 ⟨v', rfl, by rwa [if_pos (by rw [e, d]; rfl)]⟩
    · exact (spec_ok _).2 ⟨v, rfl, by rw [if_neg (by rw [e]; scalar_tac), List.append_nil]; exact hv⟩
  · intro it it' v nx
    simp only [chain.Chain.squared_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [nats_of hr, keep_list (fun i => (nats x.steps.val)[i]! = 0) (fun i => i), List.map_id', Chain.squared]; simp only [nats_length, alloc.vec.Vec.len_val]
theorem running_spec : x.running ⦃ r => twos r.val = c.running ⦄ := by
  subst h
  unfold chain.Chain.running chain.Chain.running_loop
  refine spec_mono (grow Two (fun i => if 0 < (nats x.steps.val)[i]! ∧ (nats x.steps.val)[i]! < x.end.val then [(i, (nats x.steps.val)[i]! - 1)] else []) _ _
    (fun i => by split <;> simp) ?_ ?_) fun r hr => ?_
  · intro i it it' v u hi nx hv hl
    have hi : i.val < x.steps.val.length := by simpa using hi
    simp only [chain.Chain.running_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have one : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) x.steps i ⦃ s => (nats x.steps.val)[i.val]! = s.val ⦄ := by
      step as ⟨s, hs⟩; rw [at_nats hi, hs]; try simp [hi]
    refine spec_bind one fun s e => ?_
    split
    · refine spec_bind one fun s2 e2 => ?_
      split
      · refine spec_bind one fun s3 e3 => ?_
        have : 1 ≤ s3.val := by scalar_tac
        step as ⟨d, hd⟩
        refine spec_bind (put hv hl (two_make i d)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, ?_⟩
        rw [if_pos ⟨by scalar_tac, by scalar_tac⟩, e3, show s3.val - 1 = d.val by omega]; exact hv'
      · exact (spec_ok _).2 ⟨v, rfl, by rw [if_neg (by scalar_tac), List.append_nil]; exact hv⟩
    · exact (spec_ok _).2 ⟨v, rfl, by rw [if_neg (by scalar_tac), List.append_nil]; exact hv⟩
  · intro it it' v nx
    simp only [chain.Chain.running_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [twos_of hr, keep_list (fun i => 0 < (nats x.steps.val)[i]! ∧ (nats x.steps.val)[i]! < x.end.val) (fun i => (i, (nats x.steps.val)[i]! - 1)), Chain.running]
    simp only [nats_length, alloc.vec.Vec.len_val]
omit h in
theorem empty_iff (c : Chain) : c.Empty ↔ c.squared = [] ∧ c.running = [] := by
  simp only [Chain.Empty, Chain.squared, Chain.running, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun ⟨h1, h2⟩ s hs => ?_⟩
  · have := h _ (List.getElem_mem hb); rw [getElem!_pos c.steps b hb]; omega
  · have := h _ (List.getElem_mem hb); rw [getElem!_pos c.steps b hb]; omega
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hs
    have a := h1 b hb; have d := h2 b hb
    rw [getElem!_pos c.steps b hb] at a d; omega
theorem empty_spec : x.empty ⦃ r => r ↔ c.Empty ⦄ := by
  unfold chain.Chain.empty
  step with squared_spec h as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have e : b = true ↔ c.squared = [] := by rw [← hv]; simp [hb, nats]
  rw [empty_iff]
  split
  · step with running_spec h as ⟨u, hu⟩
    step as ⟨d, hd⟩
    rw [← hu]; simp [hd, twos, e.1 ‹_›]
  · rename_i n; exact (spec_ok _).2 ⟨fun x => by simp at x, fun x => absurd (e.2 x.1) n⟩
theorem waits_spec : x.waits ⦃ r => r ↔ c.Waits ⦄ := by
  subst h; refine (spec_ok _).2 ?_; simp [Chain.Waits]; try scalar_tac
theorem values_spec (w : Words64) {l L} (hl : LayoutIs l L) (b : c.steps.length ≤ 2 ^ 20) : x.values l ⦃ r => r.val = c.values L ⦄ := by
  have := big w; have z := sizes hl.fits.1; have := lanes_val; have := hl.fits.1.2.2.2.1
  have ep : L.per = l.per_block.val := by rw [hl.shape]
  have eg : L.groups = l.groups.val := by rw [hl.shape]
  have er : c.round = x.round.val := by rw [h]
  unfold chain.Chain.values
  step with running_spec h as ⟨run, hr⟩
  step with squared_spec h as ⟨v, hv⟩
  have lv : v.val.length = c.squared.length := by rw [← hv, nats_length]
  have l1 : c.squared.length ≤ 2 ^ 20 := (List.length_filter_le _ _).trans (by simpa using b)
  have lr : run.val.length = c.running.length := by rw [← hr]; simp [twos]
  have l2 : c.running.length ≤ 2 ^ 20 := by rw [Chain.running, List.length_map]; exact (List.length_filter_le _ _).trans (by simpa using b)
  have m1 : v.val.length * l.per_block.val ≤ 2 ^ 20 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, h1⟩
  step with sources_spec w hl as ⟨i2, h2⟩
  have m2 : i1.val * i2.val ≤ 2 ^ 20 * 65536 * 30 := Nat.mul_le_mul (by simp at h1; omega) (by omega)
  step as ⟨o, ho⟩
  have eo : o.val = c.squared.length * (L.per * L.sources) := by simp at h1; rw [ho, h1, h2, lv, ep, Nat.mul_assoc]
  refine spec_bind (Pₘ := fun r => r.val = o.val + (c.running.map (L.openings ·.2)).sum ∧ r.val ≤ 2 ^ 50) ?_ fun o1 ⟨e1, b1⟩ => ?_
  · unfold chain.Chain.values_loop
    refine index_loop _ (fun k (s : Usize) => s.val = o.val + ((c.running.take k).map (L.openings ·.2)).sum ∧ s.val ≤ o.val + k * 2 ^ 22) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi nx ⟨g1, g2⟩
      have hi : i.val < run.val.length := by simpa using hi
      simp only [chain.Chain.values_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨a, ha⟩
      step as ⟨r, hr'⟩
      refine spec_bind (openings_spec w hl r) fun y hy => ?_
      have := each_le w hl r.val
      step as ⟨s', hs⟩
      refine ⟨_, rfl, ?_, by omega⟩
      have e : c.running[i.val]'(by omega) = (a.val[0]!.val, r.val) := by simp [← hr, twos, ha, hr']
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), e, hs, g1, hy]; simp [Nat.add_assoc]
    · rintro it it' s nx ⟨g1, g2⟩
      simp only [chain.Chain.values_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      have e : run.len.val = c.running.length := by simp [lr]
      rw [e] at g1 g2
      exact (spec_ok _).2 ⟨_, rfl, by rw [g1, List.take_length], by omega⟩
  simp only [chain.Chain.spare, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.val = if c.round = 1 then 5 * L.groups else 0) ?_ fun i4 h4 => ?_
  · split
    · step as ⟨y, hy⟩; rw [if_pos (by scalar_tac), hy, lanes_val, eg]
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  · have : i4.val ≤ 320 := by rw [h4]; split <;> omega
    step as ⟨r, hr⟩
    rw [hr, e1, eo, h4, Chain.values]
theorem advance_spec (w : Words64) (b : c.steps.length < 2 ^ 20) (n : c.round < 2 ^ 32) (word : Bool) : x.advance word ⦃ r => ChainIs r (c.advance word) ⦄ := by
  have := big w
  subst h
  simp only [nats_length] at b n
  unfold chain.Chain.advance
  refine spec_bind (Pₘ := fun r => nats r.val = (nats x.steps.val).map fun s => if s < x.end.val then s + 1 else s) ?_ fun v hv => ?_
  · unfold chain.Chain.advance_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length = x.steps.val.length ∧ ∀ u < x.steps.val.length, v.val[u]!.val =
      if u < k ∧ x.steps.val[u]!.val < x.end.val then x.steps.val[u]!.val + 1 else x.steps.val[u]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi nx ⟨lv, hv⟩
      have hi : i.val < x.steps.val.length := by simpa using hi
      have e := hv _ hi
      rw [if_neg (by omega), getElem!_pos v.val _ (by omega)] at e
      simp only [chain.Chain.advance_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨s, hs⟩
      have es : s.val = x.steps.val[i.val]!.val := by rw [← e, hs]
      simp only [lift, bind_tc_ok]
      step as ⟨y, back, hy, hb⟩
      have ey : y.val = s.val := by rw [hy, hs]
      have ec : (UScalar.cast_fromBool .Usize (decide (s < x.end))).val = if s.val < x.end.val then 1 else 0 := by
        by_cases d : s.val < x.end.val <;> simp [d, UScalar.lt_equiv]
      have : y.val + (UScalar.cast_fromBool .Usize (decide (s < x.end))).val ≤ Usize.max := by rw [ec]; split <;> scalar_tac
      step as ⟨t, ht⟩
      refine ⟨_, rfl, by simp [hb, lv], fun u hu => ?_⟩
      by_cases d : u = i.val
      · subst d
        rw [show (back t).val[i.val]! = t by simp [hb, lv, hu], ht, ec, ey, es]; split_ifs <;> omega
      · rw [show (back t).val[u]! = v.val[u]! by simp [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)], hv u hu]
        split_ifs <;> omega
    · rintro it it' v nx ⟨lv, hv⟩
      simp only [chain.Chain.advance_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [lv]) fun u h1 h2 => ?_⟩
      have hu : u < x.steps.val.length := by simpa using h2
      have := hv u hu
      rw [getElem!_pos v.val u (by omega), getElem!_pos x.steps.val u hu] at this
      simp [nats, this, hu]
  have lv : v.val.length = x.steps.val.length := by simpa using congrArg List.length hv
  refine spec_bind (Pₘ := fun r => nats r.val = nats v.val ++ if word then [0] else []) ?_ fun v1 h1 => ?_
  · split
    · exact spec_mono (alloc.vec.Vec.push_spec v _ (by omega)) fun r hr => by simp [hr, nats]
    · exact (spec_ok _).2 (by simp)
  · step as ⟨r, hr⟩
    simp only [ChainIs, Chain.advance, h1, hv, hr]
end Links
open Links

theorem Chain.ends : Chain.Ends := by
  intro c words
  induction words generalizing c with
  | nil => exact ⟨rfl, fun b _ h => by simp only [List.foldl_nil, List.length_nil]; omega⟩
  | cons x t ih =>
    obtain ⟨a, d⟩ := ih (c.advance x)
    have len : (c.advance x).steps.length = c.steps.length + if x then 1 else 0 := by cases x <;> simp [Chain.advance]
    refine ⟨by rw [List.foldl_cons, a, len]; cases x <;> simp only [List.count_cons, if_true, beq_self_eq_true, Bool.false_eq_true, if_false, beq_iff_eq] <;> omega, fun b hb h => ?_⟩
    have e := advance_at c x hb
    have r : (c.advance x).ready = c.ready := rfl
    rw [List.foldl_cons, d b (by omega) (by rw [e, r]; split <;> omega), e, r, List.length_cons]
    split <;> omega
theorem Chain.claim : Chain.Claim := fun w _ =>
  { fold := fun before x hx => by
      unfold chain.fold
      simp only [lift, bind_tc_ok]
      refine spec_mono (GlazeJoined.Sign.digest_spec (l := "glaze-levers/fold") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _
        (by simp at hx ⊢; omega)) fun r hr => ?_
      simpa [parts, Chain.fold] using hr
    new := fun {l L} h ahead => by
      have := big w; have := h.fits.2.1
      have eb : L.blocks = l.blocks.val := by rw [h.shape]
      unfold chain.Chain.new
      refine spec_bind (Pₘ := fun f => f.val = if ahead then min 2 L.blocks else L.blocks) ?_ fun f hf => ?_
      · split_ifs <;> refine (spec_ok _).2 ?_ <;> simp [*] <;> scalar_tac
      refine spec_bind (alloc.vec.from_elem_spec _ _ f rfl) fun v ⟨ev, _⟩ => ?_
      step with rounds_spec h as ⟨i, hi⟩
      step as ⟨e, he⟩
      simp [ChainIs, Chain.start, ev, nats, hf, he, hi, eb]
    tests := fun {x c} h => by
      refine ⟨(spec_ok _).2 ?_, (spec_ok _).2 ?_, waits_spec h, empty_spec h, ?_⟩
      · rw [h]; simp; try scalar_tac
      · rw [h]; simp; try scalar_tac
      · unfold chain.Chain.over
        step with empty_spec h as ⟨b, hb⟩
        split
        · rename_i p
          refine spec_bind (waits_spec h) fun d hd => (spec_ok _).2 ?_
          rw [← hd]; cases d <;> simp [hb.1 p]
        · rename_i p; exact (spec_ok _).2 ⟨fun x => by simp at x, fun x => absurd (hb.2 x.1) p⟩
    lists := fun h => ⟨squared_spec h, running_spec h⟩
    values := fun h hl b => values_spec h w hl b
    advance := fun h b n word => advance_spec h w b n word }

end Refine.GlazeLevers
