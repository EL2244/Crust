import Refine.SeedEngine.Proof.Full.Finish.Link
import Refine.SeedEngine.Proof.Program.Finish.Weigh
/-! # The tests at the start of finish, and the round of the weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_nil word_eq most_le most_append)
open Build.Code (Late Short mem_at moduli0 moduli1 check0 check1 formClone_eq squares_eq reads_eq lowsOf Squares serve_iff set_get exists_take)
open Build (ServeOnce)

theorem first_eq [Mode] (h : Firm c n) : Program.finish_loop0 ⟨0#usize, 2#usize⟩ c =
    ok (need c (((∃ i, Tests c.plan .F i) ↔ ∃ j, Deals c.plan j 0) ∧ ((∃ i, Tests c.plan .P26 i) ↔ ∃ j, Deals c.plan j 1))) := by
  have all (k : ℕ) : core.num.U32.MAX.val.testBit (k % 32) := by
    rw [show core.num.U32.MAX.val = 2 ^ 32 - 1 by simp [U32.rMax], Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ (by norm_num))
  have dl (m : ℕ) : (∃ j, Deals c.plan j m) ↔ ∃ x ∈ c.plan.numbers.val, x.modulus.val = m :=
    ⟨fun ⟨_, x, a, _, b⟩ => ⟨x, a, b⟩, fun ⟨x, a, b⟩ => ⟨_, x, a, rfl, b⟩⟩
  unfold Program.finish_loop0
  refine range_eq _ (fun k => need c ((0 < k → ((∃ i, Tests c.plan .F i) ↔ ∃ j, Deals c.plan j 0)) ∧
    (1 < k → ((∃ i, Tests c.plan .P26 i) ↔ ∃ j, Deals c.plan j 1)))) _ _ _ _ (by simp) (need_true _ (by simp)).symm ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < 2 := hi
    simp only [Program.finish_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rcases (show i = 0#usize ∨ i = 1#usize by simp only [UScalar.eq_equiv]; simp; omega) with rfl | rfl
    · simp only [moduli0, bind_tc_ok, linked_eq h, deals_eq h, uncurry_apply_pair, need_eq, need_need, check0,
        Build.need_plan, all]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (need_congr _ ?_)
      simp [dl]
      exact decide_eq_decide
    · simp only [moduli1, bind_tc_ok, linked_eq h, deals_eq h, uncurry_apply_pair, need_eq, need_need, check1,
        Build.need_plan, all]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (need_congr _ ?_)
      simp [dl]
      exact fun _ => decide_eq_decide
  · intro it it' e
    simp only [Program.finish_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact congrArg (fun x => ok (ControlFlow.done x)) (need_congr _ (by simp))
theorem form_in [Mode] (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : ∀ w ∈ formWires L.form, w < c.plan.nodes.val.length := fun w hw =>
  (h.lines _ hL).2.2.2.1 w (by simp only [lineWires, List.mem_append]; exact .inl (.inl (.inl hw)))
theorem reads_in [Mode] (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : ∀ w ∈ reads L.form, w < c.plan.nodes.val.length := fun w hw =>
  (List.mem_append.1 hw).elim (form_in h hL w) fun e => ((h.lines _ hL).2.1 w e).2
theorem masks_any [Mode] (h : Firm c n) (hn : n < 2 ^ 31) : Program.masks_serve_once c = ok (decide (ServeOnce c.plan)) := by
  have hl := h.lengths.1
  obtain ⟨lows, e1, hz⟩ := spec_imp_exists (fromElem_spec core.clone.CloneI32 0#i32 rfl c.plan.nodes.len)
  obtain ⟨masks, e2, hm⟩ := spec_imp_exists (fromElem_spec core.clone.CloneBool false rfl c.plan.nodes.len)
  have low {w : ℕ} (hw : w < c.plan.nodes.val.length) {a : Usize} (e : (node c.plan w).op = .Low a) : a.val < c.plan.nodes.val.length :=
    ((h.wire hw).2.2.2.2.2 a e).2
  obtain ⟨ls, l0, n0, v0⟩ := spec_imp_exists (show Program.masks_serve_once_loop0 ⟨0#usize, c.plan.nodes.len⟩ c.plan.nodes lows ⦃ r =>
      r.val.length = c.plan.nodes.val.length ∧ ∀ w < c.plan.nodes.val.length, (r.val[w]!).val = lowsOf c.plan.nodes.val w ⦄ by
    unfold Program.masks_serve_once_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec I32) => r.val.length = c.plan.nodes.val.length ∧
      ∀ w < c.plan.nodes.val.length, (r.val[w]!).val = lowsOf (c.plan.nodes.val.take k) w) _ _ _ _ (by simp)
      ⟨by simp [hz], fun w hw => by simp [hz, hw, lowsOf]⟩ ?_ ?_
    · rintro i it it' r hi e ⟨r1, r2⟩
      have hi : i.val < c.plan.nodes.val.length := by simpa using hi
      have nx (w : ℕ) : lowsOf (c.plan.nodes.val.take (i.val + 1)) w = lowsOf (c.plan.nodes.val.take i.val) w +
          if ∃ a, (node c.plan i.val).op = .Low a ∧ a.val = w then 1 else 0 := by
        rw [List.take_succ_eq_append_getElem hi, Batch.Proof.node_eq hi, lowsOf, List.filter_append, List.length_append, List.filter_singleton]
        split <;> simp [*, lowsOf]
      simp only [Program.masks_serve_once_loop0.body, e, bind_tc_ok, uncurry_apply_pair, nodeAt c i hi, wire]
      cases hx : (node c.plan i.val).op
      case Low a =>
        have ha := low hi hx
        have b : lowsOf (c.plan.nodes.val.take i.val) a.val ≤ i.val := (List.length_filter_le ..).trans (by simp)
        have := r2 _ ha
        simp only [idxMut r a (r1 ▸ ha), bind_tc_ok, uncurry_apply_pair]
        step as ⟨y, hy⟩
        have lv : (vec (r.val.set a.val y)).val = _ := vec_val (by simp; omega)
        refine ⟨_, rfl, by simp [lv, r1], fun w hw => ?_⟩
        rw [lv, set_get _ (r1 ▸ ha), nx, hx]
        by_cases q : w = a.val
        · subst q; simp [hy, ← this]
        · have : ¬ ∃ b, Op.Low a = .Low b ∧ b.val = w := fun ⟨b, x, y⟩ => q (by cases x; exact y.symm)
          rw [if_neg q, if_neg this, r2 w hw]; rfl
      all_goals exact (spec_ok _).2 ⟨_, rfl, r1, fun w hw => by rw [nx, hx, r2 w hw]; simp⟩
    · rintro it it' r e ⟨r1, r2⟩
      simp only [Program.masks_serve_once_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, r1, by simpa using r2⟩)
  obtain ⟨⟨ms, good⟩, l1, n1, v1, g1⟩ := spec_imp_exists (show Program.masks_serve_once_loop1 ⟨0#usize, c.plan.steps.len⟩ c.plan.nodes
      c.plan.steps ls masks true ⦃ r => r.1.val.length = c.plan.nodes.val.length ∧
        (∀ w < c.plan.nodes.val.length, r.1.val[w]! = decide (Build.Code.Marked c.plan c.plan.steps.val w)) ∧
        r.2 = decide (∀ w, Build.Code.Marked c.plan c.plan.steps.val w → lowsOf c.plan.nodes.val w = 1) ⦄ by
    unfold Program.masks_serve_once_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec Bool × Bool) => r.1.val.length = c.plan.nodes.val.length ∧
      (∀ w < c.plan.nodes.val.length, r.1.val[w]! = decide (Build.Code.Marked c.plan (c.plan.steps.val.take k) w)) ∧
      r.2 = decide (∀ w, Build.Code.Marked c.plan (c.plan.steps.val.take k) w → lowsOf c.plan.nodes.val w = 1)) _ _ _ _ (by simp)
      ⟨by simp [hm], fun w hw => by simp [hm, hw, Build.Code.Marked], by simp [Build.Code.Marked]⟩ ?_ ?_
    · rintro i it it' ⟨r, g⟩ hi e ⟨r1, r2, r3⟩
      dsimp only at r1 r2 r3
      have hi : i.val < c.plan.steps.val.length := by simpa using hi
      have hs := (h.steps _ (mem_at hi)).2.2.2.2.1
      have nx (w : ℕ) : Build.Code.Marked c.plan (c.plan.steps.val.take (i.val + 1)) w ↔ Build.Code.Marked c.plan (c.plan.steps.val.take i.val) w ∨
          ∃ a ∈ (c.plan.steps.val[i.val]!).mask, ∃ b, (node c.plan a.val).op = .Low b ∧ b.val = w := exists_take hi _
      simp only [Program.masks_serve_once_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi]
      cases hk : (c.plan.steps.val[i.val]!).mask with
      | none =>
        simp only [hk] at nx
        exact (spec_ok _).2 ⟨_, rfl, r1, by simpa [nx] using r2, by simpa [nx] using r3⟩
      | some a =>
        simp only [nodeAt c a (hs a hk), bind_tc_ok, wire]
        simp only [hk, Option.mem_def, Option.some.injEq, exists_eq_left'] at nx
        cases hx : (node c.plan a.val).op
        case Low b =>
          have hb := low (hs a hk) hx
          simp only [hx, Op.Low.injEq, exists_eq_left'] at nx
          have lv : (vec (r.val.set b.val true)).val = _ := vec_val (by simp; omega)
          have one : ls.val[b.val]! = 1#i32 ↔ lowsOf c.plan.nodes.val b.val = 1 := by
            rw [IScalar.eq_equiv, v0 _ hb]; simp
          simp only [idxMut r b (r1 ▸ hb), idx ls b (n0 ▸ hb), bind_tc_ok, uncurry_apply_pair]
          refine (spec_ok _).2 ⟨_, rfl, by simp [lv, r1], fun w hw => ?_, ?_⟩
          · dsimp only
            rw [lv, set_get _ (r1 ▸ hb), nx]
            by_cases q : w = b.val
            · simp [q]
            · simp [q, Ne.symm q, r2 w hw, -List.getElem!_eq_getElem?_getD]
          · simp only [r3, nx, one, or_imp, forall_and, forall_eq', Bool.decide_and]
        all_goals exact (spec_ok _).2 ⟨_, rfl, r1, by simpa [nx, hx] using r2, by simpa [nx, hx] using r3⟩
    · rintro it it' ⟨r, g⟩ e hr
      simp only [Program.masks_serve_once_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩)
  dsimp only at n1 v1 g1
  unfold Program.masks_serve_once
  simp only [e1, e2, bind_tc_ok, l0, l1, uncurry_apply_pair, serve_iff, Bool.decide_and, ← g1]
  unfold Program.masks_serve_once_loop2
  refine range_eq _ (fun k => good && decide (∀ L ∈ c.plan.lines.val.take k,
    L.public.isSome ∧ Squares L.form ∨ ¬ ∃ w ∈ reads L.form, Build.Code.Marked c.plan c.plan.steps.val w)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    have b := reads_in h (mem_at hi)
    have := reads_eq (c.plan.lines.val[i.val]!).form ms.deref (Build.Code.Marked c.plan c.plan.steps.val) fun w hw => by
      rw [show ms.deref.val = ms.val by simp [alloc.vec.Vec.deref]]; exact ⟨n1 ▸ b w hw, v1 w (b w hw)⟩
    simp only [Program.masks_serve_once_loop2.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, squares_eq, this,
      List.take_succ_eq_append_getElem hi, List.forall_mem_append, List.forall_mem_singleton, ← getElem!_pos c.plan.lines.val i.val hi,
      core.option.Option.is_some, Bool.decide_and, Bool.and_assoc, Bool.decide_or, decide_not, Bool.decide_coe]
  · intro it it' e
    simp [Program.masks_serve_once_loop2.body, e]
theorem masks_eq (h : Firm c n) (hn : n < 2 ^ 31) : Program.masks_serve_once c = ok true := by
  rw [masks_any h hn, decide_eq_true (p := ServeOnce c.plan) fun s hs a ha w e => absurd e (h.lowless (mem_at ((h.steps s hs).2.2.2.2.1 a ha)) w)]
theorem steps_eq [Mode] (h : Firm c n) : Program.finish_loop1 ⟨0#usize, c.plan.steps.len⟩ c.plan.steps 1#usize =
    ok (word (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))) := by
  have hn := h.small
  unfold Program.finish_loop1
  refine range_eq _ (fun k => word (max 1 (most (((c.plan.steps.val.take k).filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val)))))
    _ _ _ _ (by simp) (word_eq (by simp)) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.steps.val.length := by simpa using hi
    have hb : most (((c.plan.steps.val.take i.val).filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val)) ≤ n := most_le fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact (h.steps s (List.mem_of_mem_take (List.mem_filter.1 hs).1)).1
    have wv := word_val ((max_le (show 1 ≤ n + 1 by omega) (hb.trans (Nat.le_succ n))).trans_lt (show n + 1 < 2 ^ 32 by omega))
    simp only [Program.finish_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, larger_eq, wv,
      List.take_succ_eq_append_getElem hi, List.filter_append, List.map_append, most_append, getElem!_pos c.plan.steps.val i.val hi,
      List.filter_singleton]
    have lo (a : Usize) : decide (∀ v, Kind.Loose a ≠ .Loose v) = false := decide_eq_false fun x => x a rfl
    cases c.plan.steps.val[i.val].kind <;> (try simp only [lo]) <;> simp [most, max_assoc]
  · intro it it' e
    simp [Program.finish_loop1.body, e]
theorem readyOf_le [Mode] (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : readyOf c L.form ≤ n := most_le fun y hy => by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
  exact (h.wire (form_in h hL w hw)).2.2.1
/-- The line keeps the rules on forms in its slot. -/
def InShape (c : Program) (L : Line) : Prop :=
  Shaped { c with slot := L.slot.getD 0#usize } L.form ∧ Build.Starred { c with slot := L.slot.getD 0#usize } L.form
theorem lines_any [Mode] (W : Words64) (h : Firm c n) (hs : Short c) (w : ℕ) (hw : w < 2 ^ 32) :
    ∃ s, Program.finish_loop2 ⟨0#usize, c.plan.lines.len⟩ c (word w) =
    ok (need { c with slot := s } (∀ L ∈ formed c, InShape c L),
      word (max w (most ((formed c).map fun L => Build.readyOf c L.form)))) := by
  have hn := h.small
  let slot (k : ℕ) : Usize := if k = 0 then c.slot else (c.plan.lines.val[k - 1]!).slot.getD 0#usize
  refine ⟨slot c.plan.lines.val.length, ?_⟩
  unfold Program.finish_loop2
  refine range_eq _ (fun k => (need { c with slot := slot k } (∀ L ∈ (c.plan.lines.val.take k).filter (·.dot = none),
      InShape c L),
    word (max w (most (((c.plan.lines.val.take k).filter (·.dot = none)).map fun L => Build.readyOf c L.form))))) _ _ _ _ (by simp)
    (Prod.ext (need_true _ (by simp)).symm (by simp)) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    have hm := List.getElem_mem hi
    obtain ⟨-, -, h2, -, -, h4⟩ := h.lines _ hm
    have h3 := reads_in h hm
    have hr := reads_le h h3
    set L := c.plan.lines.val[i.val] with hL
    have lt : (L.slot.getD 0#usize).val < 32 := by
      cases e : L.slot with
      | none => simp
      | some s => exact h4 s e
    have hb : most (((c.plan.lines.val.take i.val).filter (·.dot = none)).map fun L => Build.readyOf c L.form) ≤ n := most_le fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact reads_le h (reads_in h (List.mem_of_mem_take (List.mem_of_mem_filter hs)))
    have un : core.option.Option.unwrap_or L.slot 0#usize = L.slot.getD 0#usize := by cases L.slot <;> rfl
    have sl : slot (i.val + 1) = L.slot.getD 0#usize := by simp [slot, hL, hi]
    simp only [Program.finish_loop2.body, e, bind_tc_ok, uncurry_apply_pair, Build.need_plan, idx _ _ hi, getElem!_pos c.plan.lines.val i.val hi,
      ← hL, formClone_eq, lift, un, core.option.Option.is_none, Option.isNone_iff_eq_none, sl, List.take_succ_eq_append_getElem hi,
      List.filter_append, List.filter_singleton]
    by_cases hd : L.dot = none
    · have sh := shape_eq W ((h.atSlot lt).need (∀ L ∈ (c.plan.lines.val.take i.val).filter (·.dot = none),
        InShape c L)) (f := L.form) ⟨h2 hd, h3, hs _ hm⟩
      rw [if_pos hd]
      erw [sh]
      simp only [bind_tc_ok, uncurry_apply_pair, larger_eq, need_need, hd, decide_true, cond_true]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Prod.ext ?_ ?_)
      · refine need_congr _ ?_
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]; rfl
      · dsimp only
        rw [word_val (by omega), List.map_append, most_append]
        erw [word_val (show Build.readyOf c L.form < 2 ^ 32 by omega)]
        simp [most, max_assoc]
    · simp only [hd, if_false, decide_false, cond_false, List.append_nil]
      rfl
  · intro it it' e
    simp [Program.finish_loop2.body, e, formed]
theorem lines_eq (W : Words64) (h : Firm c n) (hs : Short c) (w : ℕ) (hw : w < 2 ^ 32) :
    ∃ s, Program.finish_loop2 ⟨0#usize, c.plan.lines.len⟩ c (word w) =
    ok (need { c with slot := s } (∀ L ∈ formed c, Shaped { c with slot := L.slot.getD 0#usize } L.form),
      word (max w (most ((formed c).map fun L => readyOf c L.form)))) := by
  obtain ⟨s, e⟩ := lines_any W h hs w hw
  have z (L) (hL : L ∈ formed c) := h.starless (List.mem_of_mem_filter hL)
  refine ⟨s, ?_⟩
  rw [e, List.map_congr_left (g := fun L => readyOf c L.form) fun L hL => by rw [readyOf_split, stars_none (z L hL)]; exact Nat.zero_max _,
    need_congr _ (p := ∀ L ∈ formed c, InShape c L) (forall₂_congr fun L hL => and_iff_left ⟨?_, by simp [z L hL]⟩)]
  have m := List.mem_filter.1 hL
  exact (head_facts h ⟨(h.lines L m.1).2.2.1 (of_decide_eq_true m.2), reads_in h m.1, hs L m.1⟩).1.served.form.outer
theorem wide_eq (h : Firm c n) : Program.finish_loop3 ⟨0#usize, c.plan.lines.len⟩ c.plan.lines 17#usize = ok 17#usize := by
  unfold Program.finish_loop3
  refine range_eq _ (fun _ => 17#usize) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    simp only [Program.finish_loop3.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi]
    rcases (h.lines _ (mem_at hi)).1.served with (r | r | r | r) | r | r <;> rw [r]
  · intro it it' e
    simp [Program.finish_loop3.body, e]
/-- Each line lies in one of the six rings. -/
theorem lines_count (h : Firm c n) : let k (r : Ring) := (linesIn c.plan (everyLine c.plan) r).length
    k .Bit + k .K + (k .Residue + k .F) + (k .Short + k .P26) = c.plan.lines.val.length := by
  have : ∀ j ≤ c.plan.lines.val.length, let k (r : Ring) := (linesIn c.plan (List.range j) r).length
      k .Bit + k .K + (k .Residue + k .F) + (k .Short + k .P26) = j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have := ih (by omega)
      simp only [List.range_succ, linesIn_snoc, List.length_append] at this ⊢
      rcases (h.lines _ (mem_at (show j < _ from hj))).1.served with (r | r | r | r) | r | r <;>
        (have r' : (line c.plan j).ring = _ := r) <;> simp [r'] <;> omega
  exact this _ le_rfl
theorem short_of [Mode] (h : Firm c n) (hn : n < 2 ^ 31) : Short c := fun L hL => by
  have := List.single_le_sum (l := c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L) (by simp) _
    (List.mem_map_of_mem hL)
  have h2 := h.sums.2.2.1
  have h3 : L.form.products.val.length + 1 ≤ (L.count.val + 1) * (L.form.products.val.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega
theorem firm_opening [Mode] (h : Firm c n) : Firm (Build.opening c) n :=
  have h' := h.atSlot (s := 0#usize) (by simp)
  { h' with extra := fun F e => { h'.extra F e with } }
theorem firm_weighed [Mode] (h : Firm c n) (w : Usize) : Firm { c with plan.weighed := w } n :=
  { h with extra := fun F e => { h.extra F e with } }

end Refine.SeedEngine.Batch.Full.Code
