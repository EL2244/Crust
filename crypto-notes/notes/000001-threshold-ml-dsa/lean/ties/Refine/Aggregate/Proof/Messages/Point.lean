import Refine.Aggregate.Proof.Messages.Row
import Refine.Aggregate.Proof.Table.Lib
open Aggregate.Reader

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Finset
open Aggregate.Iop.Fields (E4)

theorem clone_E (x : field.E 4#usize) : (field.E.Insts.CoreCloneClone 4#usize).clone x = ok x := by
  obtain ⟨r, h1, h2⟩ := spec_imp_exists (E_clone_spec x)
  exact h2 ▸ h1

theorem to_vec_E (s : Slice (field.E 4#usize)) :
    alloc.slice.Slice.to_vec (field.E.Insts.CoreCloneClone 4#usize) s ⦃ v => v.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ s fun x _ => clone_E x) fun v h => by rw [h]; rfl

@[step] theorem widened_spec (slot : Slice (field.E 4#usize)) (h : 6 ≤ slot.length) :
    messages.widened slot ⦃ v => v.val = slot.val ⦄ := by
  unfold messages.widened
  step with to_vec_E slot as ⟨v, hv⟩
  unfold messages.widened_loop
  rw [loop]
  unfold messages.widened_loop.body
  dsimp only
  rw [if_neg (by
    have : v.val.length = slot.val.length := by rw [hv]
    unfold messages.LOW
    scalar_tac)]
  simpa using hv

@[step] theorem named_spec (of : Slice Usize) (lists : Usize) :
    messages.named of lists ⦃ b => b = true ↔ ∀ c ∈ nats of.val, c < lists.val ⦄ := by
  unfold messages.named messages.named_loop
  refine loop.spec_decr_nat (fun it => of.length - it.start.val) (fun it => it.end.val = of.length ∧
    it.start.val ≤ of.length ∧ ∀ j, (h : j < of.length) → j < it.start.val → of.val[j].val < lists.val) _ _ _ ?_
    ⟨by simp, by simp, by simp⟩
  rintro it ⟨h1, h2, h3⟩
  unfold messages.named_loop.body
  by_cases hi : it.start.val < of.length
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it (by omega) as ⟨o, it', e, e1, e2⟩
    subst e
    step as ⟨c, hc⟩
    split
    · rename_i hge
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro h
      have := h c.val (List.mem_map.2 ⟨c, hc ▸ List.getElem_mem _, rfl⟩)
      scalar_tac
    · rename_i hge
      rw [spec_ok]
      refine ⟨by rw [← h1, ← e2], by omega, fun j hj hl => ?_, by omega⟩
      by_cases d : j = it.start.val
      · subst d
        rw [← hc]
        scalar_tac
      · exact h3 j hj (by omega)
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, it', e, e1⟩
    subst e
    simp only [spec_ok, true_iff]
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact h3 j hj (lt_of_lt_of_le hj (Nat.le_of_not_lt hi))

theorem pt_append {α : Type} (f : α → E4) (a b : List α) (i : ℕ) : pt ((a ++ b).map f) i =
    if i < a.length then pt (a.map f) i else pt (b.map f) (i - a.length) := by
  unfold pt
  rw [List.map_append]
  split_ifs with c
  · exact List.getD_append _ _ _ _ (by rwa [List.length_map])
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map]
theorem pt4_append (a b) (i : ℕ) : pt4 (a ++ b) i = if i < a.length then pt4 a i else pt4 b (i - a.length) :=
  pt_append toE4 a b i

theorem zeros_spec (x : field.E 4#usize) (r : Slice (field.E 4#usize)) : messages.zeros x r
    ⦃ e => toE4 e = toE4 x * ∏ i ∈ range r.length, (1 + pt4 r.val i) ⦄ := by
  unfold messages.zeros messages.zeros_loop
  refine Field.range_loop _ r.length (fun k e => toE4 e = toE4 x * ∏ i ∈ range k, (1 + pt4 r.val i)) _ _ _
    (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h1
    unfold messages.zeros_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    exact ⟨_, rfl, by rw [hd, hc, hb, ha, ← pt4_lt, h1, prod_range_succ, mul_assoc]⟩
  · intro it s e h1
    unfold messages.zeros_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

theorem weights_spec (of : Slice Usize) (leaf : Slice (field.E 4#usize)) (hk : of.length ≤ 4)
    (hof : ∀ c ∈ nats of.val, c < 4) (hl : leaf.val.length = 2 ^ 2) : messages.weights of leaf
    ⦃ r => ∃ w, r = some w ∧ ∀ q < 4,
      pt4 w.val q = ∑ c ∈ range of.length, if pt (nats of.val) c = q then pt4 leaf.val c else 0 ⦄ := by
  unfold messages.weights messages.weights_loop
  step as ⟨z, hz, _⟩
  step with Field.min_usize_spec as ⟨n, hn⟩
  refine Field.range_loop _ of.length (fun k (w : Array (field.E 4#usize) 4#usize) => ∀ q < 4,
    pt4 w.val q = ∑ c ∈ range k, if pt (nats of.val) c = q then pt4 leaf.val c else 0) _ _ _
    (by scalar_tac) (by simp) ?_ ?_ ?_
  · intro q hq
    rw [Array.repeat_val, pt4_replicate _ _ _ (by simpa using hq), hz]
    simp
  · intro i it it' s hi e h1
    unfold messages.weights_loop.body messages.LEAF
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with one_shl 2#usize (by simp) as ⟨b, hb⟩
    have h4 := hof a.val (List.mem_map.2 ⟨a, ha ▸ List.getElem_mem _, rfl⟩)
    have hp : pt (nats of.val) i.val = a.val := by simp [pt, nats, ha, hi]
    rw [if_neg (by scalar_tac)]
    step as ⟨a2, ha2⟩
    have : a2 = a := by rw [ha, ha2]
    subst this
    step as ⟨x, back, hx, hback⟩
    step as ⟨y, hy⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, fun q hq => ?_⟩
    rw [hback, Array.set_val_eq, pt4_set _ _ _ _ (by scalar_tac), sum_range_succ, hp, ← h1 q hq]
    by_cases c : q = a2.val
    · rw [if_pos c, if_pos c.symm, hu, hx, hy, c, ← pt4_lt, ← pt4_lt]
    · rw [if_neg c, if_neg (Ne.symm c), add_zero]
  · intro it s e h1
    unfold messages.weights_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, _, rfl, h1⟩

@[step] theorem table_by_spec (st : layout.Stack) (ln : Usize) (of : Slice Usize) (p : Slice (field.E 4#usize))
    (hk : of.length ≤ 4) (hof : ∀ c ∈ nats of.val, c < 4) (hMU : ln.val + 2 ≤ st.mu_max.val) (hM : 18 ≤ st.m_max.val)
    (hp : p.length = st.mu_max.val + st.m_max.val + 6) : messages.table_by st ln of p ⦃ r =>
      ∃ w slot row, r = some (w, slot, row) ∧
        (∀ q < 4, pt4 w.val q = weightM st.mu_max.val st.m_max.val ln.val (pt4 p.val) (pt (nats of.val)) of.length q) ∧
        slot.length = ln.val ∧ (∀ i < ln.val, pt4 slot.val i = slotM (pt4 p.val) i) ∧
        ∀ i < 20, pt4 row.val i = rowM st.mu_max.val st.m_max.val (pt4 p.val) i ⦄ := by
  unfold messages.table_by
  have br {α : Type} (x : α) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x) := rfl
  step as ⟨cols, rest, o, ho, lc, lr, ec, er⟩
  subst ho
  simp only [br, bind_tc_ok]
  step as ⟨rows, rest1, o, ho, lw, lr1, ew, er1⟩
  subst ho
  simp only [br, bind_tc_ok]
  step as ⟨sel, code, o, ho, ls, lcode, es, ecode⟩
  subst ho
  simp only [br, bind_tc_ok]
  have l4 : code.length = 4 := by scalar_tac
  change spec (ite _ _ _) _
  split
  · rename_i c
    exact absurd (UScalar.eq_of_val_eq l4 : code.len = 4#usize) (bne_iff_ne.1 c)
  unfold messages.LEAF messages.ROW messages.CODE
  step as ⟨leaf, cols1, o, ho, ll, lc1, el, ec1⟩
  subst ho
  simp only [br, bind_tc_ok]
  step as ⟨slot, above, o, ho, lsl, la, esl, ea⟩
  subst ho
  simp only [br, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step as ⟨rows1, higher, o, ho, lw1, lh, ew1, eh⟩
  subst ho
  simp only [br, bind_tc_ok]
  step as ⟨e, he⟩
  step with zeros_spec as ⟨e1, he1⟩
  step with zeros_spec as ⟨sc, hsc⟩
  step as ⟨s, hs, ls4⟩
  step with to_vec_E as ⟨row, hrow⟩
  have hpm : p.length ≤ Usize.max := p.property
  step with Table.extend_spec _ row sel clone_E (by rw [hrow]; scalar_tac) as ⟨row1, hrow1⟩
  step as ⟨s1, hs1, ls1⟩
  step with Table.extend_spec _ row1 s1 clone_E (by rw [hrow1, hrow, List.length_append]; scalar_tac) as ⟨row2, hrow2⟩
  step as ⟨v, hv⟩
  obtain ⟨vl, vv⟩ := pt4_eqTab hv
  have l2 : leaf.length = 2 := ll
  have i18 : i1.val = 18 := hi1
  rw [l2] at vl vv
  have vd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  rw [← vd] at vl vv
  step with weights_spec of v.deref hk hof vl as ⟨w, o, ho, hw⟩
  subst ho
  simp only [br, bind_tc_ok, spec_ok]
  have pc : ∀ i < st.mu_max.val, pt4 cols.val i = pt4 p.val i := fun i h => by rw [ec, pt4_take _ _ _ h]
  have pw : ∀ i < st.m_max.val, pt4 rows.val i = pt4 p.val (st.mu_max.val + i) := fun i h => by
    rw [ew, pt4_take _ _ _ h, er, pt4_drop]
  have pr : ∀ i, pt4 rest1.val i = pt4 p.val (st.mu_max.val + st.m_max.val + i) := fun i => by
    rw [er1, pt4_drop, er, pt4_drop, add_assoc]
  have pw1 : ∀ i < 18, pt4 rows1.val i = pt4 p.val (st.mu_max.val + i) := fun i h => by
    rw [ew1, i18, pt4_take _ _ _ h, pw i (by omega)]
  have scale : toE4 sc = scaleM st.mu_max.val st.m_max.val ln.val (pt4 p.val) := by
    rw [hsc, he1, he, l4, eqv_eqN, scaleM]
    congr 1
    · congr 1
      · refine eqN_congr (fun b _ => ?_) _
        rw [ecode, pt4_drop, pr, add_assoc (_ + _)]
      · rw [show above.length = st.mu_max.val - (ln.val + 2) by scalar_tac]
        refine prod_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        rw [ea, pt4_drop, ec1, pt4_drop, pc _ (by scalar_tac)]
        congr 2
        scalar_tac
    · rw [show higher.length = st.m_max.val - 18 by scalar_tac]
      refine prod_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [eh, pt4_drop, i18, pw _ (by omega), add_assoc]
  refine ⟨_, _, _, rfl, fun q hq => ?_, lsl, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hw q hq, weightM]
    refine sum_congr rfl fun c hc => if_congr Iff.rfl ?_ rfl
    have := mem_range.1 hc
    refine (vv c (by omega)).trans ?_
    rw [scale]
    refine congrArg _ (eqN_congr (fun b hb => ?_) _)
    rw [el, pt4_take _ _ _ hb, pc _ (by omega)]
  · rw [esl, pt4_take _ _ _ hi, ec1, pt4_drop, pc _ (by scalar_tac)]
    rfl
  · have a4 : s.val.length = 4 := ls4
    have a2 : sel.val.length = 2 := ls
    rw [hrow2, hrow1, hrow, pt4_append, pt4_append, List.length_append, a4, a2, rowM]
    by_cases c4 : i < 4
    · rw [if_pos (by omega), if_pos c4, if_pos c4, hs, List.slice, pt4_take _ _ _ (by simpa using c4), List.drop_zero,
        pw1 _ (by omega)]
    · by_cases c6 : i < 6
      · rw [if_pos c6, if_neg c4, if_neg c4, if_pos c6, es, pt4_take _ _ _ (by scalar_tac), pr]
      · rw [if_neg c6, if_neg c4, if_neg c6, hs1, pt4_drop, pw1 _ (by scalar_tac)]
        congr 2
        scalar_tac

end Refine.Aggregate.Messages
