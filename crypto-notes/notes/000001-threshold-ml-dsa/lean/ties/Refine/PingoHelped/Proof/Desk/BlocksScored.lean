import Refine.PingoHelped.Proof.Desk.BlocksScores
import Refine.Pingo.Proof.Steps.Commit.Loops
/-! # passing and scored -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)
namespace Bk
open Signer (scoreBytes)
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}
variable (hw : Words64) (h : IsDesk co K D) (full : D.coins.length = K.blocks * K.size)
include hw h full

theorem passing_spec {s y} (hs : IsAsked K s y) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.passing co s x ⦃ r => Res (·.val = ·) r (K.passing (owned x.val) D y) ⦄ := by
  have mx := hw.max
  have f := h.group.1.facts
  have row := h.group.1.row.1
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.layout
  unfold Coordinator.passing Signer.passing
  step with owns_spec h hs.1 as ⟨r, hr⟩
  subst hr
  by_cases k : K.Owns D y.block
  swap
  · simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok, not_false_eq_true, if_true]; rfl
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, not_true_eq_false, if_false]
  step as ⟨n, hn⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [hn, row.1.active, l2] at hr
  subst hr
  by_cases c : Counted (owned x.val) Γ.row.active (2 * K.size)
  swap
  · simp only [c, if_false, branch_err, bind_tc_ok, residual_err, spec_ok, false_and]; rfl
  simp only [c, if_true, branch_ok, bind_tc_ok, true_and]
  have eb := hs.1.2.1
  have lb : s.block.b.val < K.blocks := eb ▸ k.2
  unfold Coordinator.passing_loop
  refine span_loop stepsSize _ (fun j (o : Usize) => o.val = (range j).countP (K.Passes (owned x.val) D y.block.b ·) ∧ o.val ≤ j ∧
    ∀ i < j, Signer.Scores (owned x.val) i) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' o _ hi e ⟨h1, h2, h3⟩
    simp only [Coordinator.passing_loop.body, e, bind_tc_ok]
    step with scores_of_spec c l4 (by omega) i (by omega) as ⟨r, hr⟩
    by_cases q : Signer.Scores (owned x.val) i.val
    swap
    · rw [if_neg q] at hr
      rcases r with _ | _ <;> cases hr
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [if_neg fun t => q (t _ (by omega))]; rfl⟩
    rw [if_pos q] at hr
    rcases r with v | _ <;> first | exact hr.elim | skip
    simp only [branch_ok, bind_tc_ok, lift]
    have : s.block.b.val * K.size + i.val < K.blocks * K.size := by nlinarith
    step as ⟨a, ha⟩
    rw [l2] at ha
    step as ⟨b, hb⟩
    have p := passes_at h full c s.block.b i b lb (by omega) (by rw [hb, ha]) v hr
    rw [← bind_assoc]
    refine spec_bind p fun t ht => ?_
    step as ⟨o1, ho1⟩
    · cases t <;> simp <;> omega
    refine .inl ⟨_, rfl, ?_, by cases t <;> simp at ho1 <;> omega, fun j hj => ?_⟩
    · rw [List.range_succ, List.countP_append, ← h1, ho1, ← eb]
      cases t
      · simp [show ¬ _ from fun a => by simpa using ht.2 a]
      · simp [ht.1 rfl]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
      exacts [h3 j g, q]
  · intro it it' o e ⟨h1, _, h3⟩
    simp only [Coordinator.passing_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val co.layout.attempts.val = K.size by simp [l2]] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos h3]; exact h1⟩

section
variable {steer} (hp : Picks co.group.val steer) {x : Slice (alloc.vec.Vec U8)} (c : Counted (owned x.val) Γ.row.active (2 * K.size))
  (b : Usize) (lb : b.val < K.blocks) (mu : Digest) (cells : Slice (Std.Array U16 256#usize)) {l} (hl : cells.val.flatMap (nats ·.val) = l)
  (ll : l.length = K.size * 1536) (small : ∀ v ∈ l, v < 1024)
include hp c lb hl ll small
theorem pick_spec (k : Usize) (hk : k.val < K.size) : Coordinator.pick co b mu cells x k ⦃ r => Res (fun a o => a = o ∧ ∀ p ∈ o, Formed (bytes mu.val) p) r
    (if ¬ Signer.Scores (owned x.val) k.val then .error .Malformed else
      .ok (if K.Passes (owned x.val) D b.val k.val then steer (bytes mu.val) ((l.drop (1536 * k.val)).take 1536) else none)) ⦄ := by
  have mx := hw.max
  have f := h.group.1.facts
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.layout
  have lc : cells.val.length = 6 * K.size := by have := Cm.flat_length cells.val; rw [hl, ll] at this; omega
  unfold Coordinator.pick
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with scores_of_spec c l4 (by omega) k hk as ⟨r, hr⟩
  by_cases q : Signer.Scores (owned x.val) k.val
  swap
  · rw [if_neg q] at hr
    rcases r with _ | _ <;> cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok, q, not_false_eq_true, if_true]; rfl
  rw [if_pos q] at hr
  rcases r with v | _ <;> first | exact hr.elim | skip
  simp only [branch_ok, bind_tc_ok, q, not_true_eq_false, if_false]
  have : b.val * K.size + k.val < K.blocks * K.size := by nlinarith
  step as ⟨a, ha⟩
  rw [l2] at ha
  step as ⟨i, hi⟩
  have p := passes_at h full c b k i lb hk (by rw [hi, ha]) v hr
  rw [← bind_assoc]
  refine spec_bind p fun t ht => ?_
  cases t
  · rw [if_neg (show ¬ K.Passes _ D b.val k.val from fun a => by simpa using ht.2 a)]
    exact (spec_ok _).2 ⟨rfl, by simp⟩
  rw [if_pos (ht.1 rfl), if_pos rfl]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨u, hu, _⟩
  have hu : u.val = (cells.val.drop (6 * k.val)).take 6 := by rw [hu, List.slice, h1, h3, h2]; simp
  have e : u.val.flatMap (nats ·.val) = (l.drop (1536 * k.val)).take 1536 := by
    rw [hu, Sr.flat_cut, hl, show 256 * (6 * k.val) = 1536 * k.val by omega]
  step with hp mu u (by simp [hu, lc]; omega) (fun p hp v hv => small _ (hl ▸ List.mem_flatMap.2
    ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take (hu ▸ hp)), List.mem_map_of_mem hv⟩)) as ⟨o, h4, h5⟩
  exact ⟨e ▸ h4, e ▸ h4 ▸ h5⟩
theorem first_pick_spec (s : Asked) (hb : s.block.b = b.val) (hm : s.mu = bytes mu.val) (start : Usize) : Coordinator.first_pick co b mu cells x start ⦃ r =>
    Res (fun a o => a.map (fun p => (p.1.val, p.2)) = o ∧ ∀ p ∈ o, p.1 < K.size ∧ Formed s.mu p.2) r
      (K.firstPick (owned x.val) D steer s l ((range K.size).drop start.val)) ⦄ := by
  have l2 := h.layout.2.1
  unfold Coordinator.first_pick Coordinator.first_pick_loop
  refine span_scan stepsSize _ (fun j => K.firstPick (owned x.val) D steer s l ((range K.size).drop start.val) =
    K.firstPick (owned x.val) D steer s l ((range K.size).drop j)) _ _ _ rfl ?_ ?_
  · intro i it it' _ hi e g
    simp only [Coordinator.first_pick_loop.body, e, bind_tc_ok]
    step with pick_spec hw h full hp c b lb mu cells hl ll small i (by omega) as ⟨r, hr⟩
    rw [g, List.drop_eq_getElem_cons (by simp; omega), List.getElem_range, Signer.firstPick, hb, hm]
    split at hr
    · rename_i q
      rcases r with _ | _ <;> cases hr
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [if_pos q]; rfl⟩
    rename_i q
    rw [if_neg q]
    rcases r with o | _ <;> first | exact hr.elim | skip
    obtain ⟨e1, e2⟩ := hr
    rw [← e1] at e2 ⊢
    simp only [branch_ok, bind_tc_ok]
    rcases o with _ | p
    · exact (spec_ok _).2 (.inl ⟨rfl, rfl⟩)
    · exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, by rintro _ ⟨⟩; exact ⟨by show i.val < _; omega, e2 p rfl⟩⟩)
  · intro it it' e g
    simp only [Coordinator.first_pick_loop.body, e, bind_tc_ok]
    rw [g, List.drop_of_length_le (by simp [l2])]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simp⟩
end

theorem scored_from_did {steer} (hp : Picks co.group.val steer) {s y} (hs : IsAsked K s y) (x : Slice (alloc.vec.Vec U8)) (start : Usize) :
    Coordinator.scored_from co s x start ⦃ Did (fun (a : Option (Usize × alloc.vec.Vec U8)) b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) (IsAsked K)
      (K.scored (owned x.val) D steer start.val) y ⦄ := by
  have mx := hw.max
  have f := h.group.1.facts
  have row := h.group.1.row.1
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.layout
  show Coordinator.scored_from co s x start ⦃ r => Res (fun (a : Option (Usize × alloc.vec.Vec U8)) b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) r.1
    (out (K.scored (owned x.val) D steer start.val) y).1 ∧ IsAsked K r.2 (out (K.scored (owned x.val) D steer start.val) y).2 ⦄
  unfold Coordinator.scored_from Signer.scored
  rw [out_bind, out_get]
  dsimp only
  step with owns_spec h hs.1 as ⟨r, hr⟩
  subst hr
  by_cases k : K.Owns D y.block
  swap
  · rw [must_neg k]
    simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos k]
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step as ⟨n, hn⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [hn, row.1.active, l2] at hr
  subst hr
  by_cases c : Counted (owned x.val) Γ.row.active (2 * K.size)
  swap
  · rw [must_neg c]
    simp only [c, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos c]
  simp only [c, if_true, branch_ok, bind_tc_ok]
  have ls : s.sds.val.length = y.sds.length := by rw [← hs.2.2.2.2.1, List.length_map]
  have ea := row.1.active
  split
  · rw [must_neg (show ¬ y.sds.length = Γ.row.active by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, hs⟩
  have l : y.sds.length = Γ.row.active := by scalar_tac
  rw [must_pos l, out_bind, out_lift]
  have eb := hs.1.2.1
  step with parties_spec h as ⟨v, hv⟩
  rw [eb] at hv
  step with cells_spec h hw hs l v hv as ⟨r, hr⟩
  rcases e : K.cellsOf D y with a | cl <;> rw [e] at hr <;> rcases r with cells | _ <;> first | exact hr.elim | skip
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  obtain ⟨o1, o2⟩ := Sr.opened_ok e
  rw [hs.1.2.2.2.2.2, Nat.mul_div_cancel _ (by norm_num)] at o1
  simp only [branch_ok, bind_tc_ok, out_bind, out_lift]
  step with first_pick_spec hw h full hp c s.block.b (eb ▸ k.2) s.mu cells.deref (by rw [deref_val]; exact hr) o1 o2 y eb.symm hs.2.2.1.symm start as ⟨r, hr⟩
  rcases e : K.firstPick (owned x.val) D steer y cl ((range K.size).drop start.val) with a | o <;> rw [e] at hr <;> rcases r with o' | _ <;>
    first | exact hr.elim | skip
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  obtain ⟨rfl, g⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  rcases o' with _ | ⟨i, pick⟩
  · exact (spec_ok _).2 ⟨rfl, hs⟩
  obtain ⟨li, fp⟩ := g _ rfl
  simp only [Option.map_some, out_bind, out_set, out_pure, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨c0, hc0⟩
  step as ⟨a1, ha1⟩
  step as ⟨o0, ho0⟩
  have cut : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨names.HASH⟩ pick.c_tilde.to_slice ⦃ t => t.val = pick.c_tilde.val.take 48 ⦄ := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, names.HASH]
  step with cut as ⟨t, ht⟩
  step with extend_spec c0 t (by simp [hc0, ht]; omega) as ⟨c1, hc1⟩
  step with add_scores_spec c l4 (by omega) i li hw c1 (by simp [hc1, hc0, ht]) as ⟨c2, hc2, lc2⟩
  step as ⟨a2, ha2⟩
  step with extend_spec o0 a2.to_slice (by simp [ho0]; omega) as ⟨o1, ho1⟩
  step with add_scores_spec c l4 (by omega) i li hw o1 (by simp [ho1, ho0]) as ⟨o2, ho2, _⟩
  have ec : bytes c2.val = two i.val ++ (bytes pick.c_tilde.val).take 48 ++ (scoreBytes (owned x.val) i.val).flatten := by
    rw [hc2, hc1, hc0, bytes_append, to_slice_val, ha, ht, bytes_take]
  obtain ⟨s1, s2, s3, s4, s5, -, s7, -⟩ := hs
  refine ⟨?_, s1, s2, s3, s4, s5, by rw [← ec]; rfl, s7, ?_⟩
  · show some (i.val, bytes o2.val) = some _
    rw [ho2, ho1, ho0, bytes_append, to_slice_val, to_slice_val, ha1, ha2, eb]
  · rintro _ ⟨⟩
    exact ⟨fp, by show List.length _ < _; rw [← ec, bytes_length]; omega⟩

end Bk

end Refine.PingoHelped
