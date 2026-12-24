import Refine.PingoHelped.Proof.Dealt.DeskBase
/-! # The call of an attempt -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}
open Signer (scoreBytes)
open Bk (out out_bind out_get out_set out_lift must_pos must_neg)

theorem opened_ok (hc : G.cell = 10 ∨ G.cell = 11) {pid b cms padded sds l} (h : G.opened pid b cms padded sds = .ok l) :
    l.length = G.size * 1536 ∧ ∀ v ∈ l, v < 2 ^ 11 := by
  unfold Group.opened at h
  rcases e : getBits G.cellWidths padded with _ | c <;> rw [e] at h
  · cases h
  have lc := (getBits_some e).2.1
  simp only [formed, Option.elim_some, Bind.bind, Except.bind] at h
  split_ifs at h
  cases h
  refine ⟨by simp [lc, Group.cellWidths, mul_comm], fun v m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 m
  rcases hc with c | c <;> rw [c] <;> omega

variable (hw : Words64) (h : IsDesk co G D)
include hw h
theorem cells_spec {s y} (hs : IsAsked G s y) (hl : y.sds.length = 25) :
    glaze_helped.dealt.names.open co.group.val co.layout co.pid s.block.b s.block.cms.deref s.block.padded.deref s.sds.deref ⦃ r =>
      Res (fun a l => a.val.flatMap (nats ·.val) = l) r (G.opened D.pid y.block.b y.block.cms y.block.padded y.sds) ⦄ := by
  obtain ⟨⟨-, e2, e3, e4, l1, -⟩, -, -, e5, -⟩ := hs
  have a2 : s.block.cms.val.length = 64 * 25 := by rw [← bytes_length, e3, l1]
  have a3 : s.sds.val.length = 25 := by rw [← hl, ← e5, List.length_map]
  have := (names' hw _ _ _ h.group.1 h.group.2).2.2.2.2.2.2.2.2.2.1 co.pid s.block.b s.block.cms.deref s.block.padded.deref s.sds.deref (by simp [a2, a3])
  simpa only [deref_val, h.names.1, e2, e3, e4, e5] using this
variable (full : D.coins.length = G.blocks * G.size)
include full
theorem passes_at {x : Slice (alloc.vec.Vec U8)} (hm : Counted (owned x.val) 25 (2 * G.size)) (b k i : Usize) (hb : b.val < G.blocks) (hk : k.val < G.size)
    (hi : i.val = b.val * G.size + k.val) (v : alloc.vec.Vec U16) (hv : nats v.val = (scoreBytes (owned x.val) k.val).map number) :
    (alloc.vec.Vec.index_usize co.coins.masked i >>= fun c => glaze_helped.dealt.names.passes co.group.val c v.deref) ⦃ r =>
      (r = true ↔ G.Passes D.coins[b.val * G.size + k.val]! ((scoreBytes (owned x.val) k.val).map number)) ⦄ := by
  have lc : co.coins.masked.val.length = G.blocks * G.size := by rw [← nats_length, h.coins.2.1, full]
  have : b.val * G.size + k.val < G.blocks * G.size := by nlinarith
  step as ⟨u, hu⟩
  have hu : u.val = D.coins[b.val * G.size + k.val]! := by
    rw [← h.coins.2.1, getElem!_pos _ _ (by rw [nats_length]; omega), hu]; simp [nats, hi]
  have l : v.deref.length = 25 := by simpa [scoreBytes, hm.1] using congrArg List.length hv
  refine spec_mono ((names' hw _ _ _ h.group.1 h.group.2).2.2.2.2.2.2.2.2.2.2 u v.deref (by omega)) fun r hr => ?_
  rw [hr, hu, deref_val, hv]

section
variable {steer} (hp : Steers co.steering steer) {x : Slice (alloc.vec.Vec U8)} (c : Counted (owned x.val) 25 (2 * G.size))
  (b : Usize) (lb : b.val < G.blocks) (mu : Digest) (cells : Slice (Std.Array U16 256#usize)) {l} (hl : cells.val.flatMap (nats ·.val) = l)
  (ll : l.length = G.size * 1536) (small : ∀ v ∈ l, v < 2 ^ 11)
include hp c lb hl ll small
theorem pick_spec (k : Usize) (hk : k.val < G.size) : Coordinator.pick co b mu cells x k ⦃ r => Res (fun a o => a = o ∧ ∀ p ∈ o, Picked (bytes mu.val) p) r
    (if ¬ Signer.Scores (owned x.val) k.val then .error .Malformed else
      .ok (if G.Passes D.coins[b.val * G.size + k.val]! ((scoreBytes (owned x.val) k.val).map number) then steer (bytes mu.val) ((l.drop (1536 * k.val)).take 1536) else none)) ⦄ := by
  have mx := hw.max
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.group.2
  have lc : cells.val.length = 6 * G.size := by have := Cm.flat_length cells.val; rw [hl, ll] at this; omega
  unfold Coordinator.pick
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with Dealt.scores_of_spec c l4 (by omega) k hk as ⟨r, hr⟩
  by_cases q : Signer.Scores (owned x.val) k.val
  swap
  · rw [if_neg q] at hr
    rcases r with _ | _ <;> cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok, q, not_false_eq_true, if_true]; rfl
  rw [if_pos q] at hr
  rcases r with v | _ <;> first | exact hr.elim | skip
  simp only [branch_ok, bind_tc_ok, q, not_true_eq_false, if_false]
  have : b.val * G.size + k.val < G.blocks * G.size := by nlinarith
  step as ⟨a, ha⟩
  rw [l2] at ha
  step as ⟨i, hi⟩
  have p := passes_at hw h full c b k i lb hk (by rw [hi, ha]) v hr
  rw [← bind_assoc]
  refine spec_bind p fun t ht => ?_
  cases t
  · rw [if_neg (show ¬ G.Passes _ _ from fun a => by simpa using ht.2 a)]
    exact (spec_ok _).2 ⟨rfl, by simp⟩
  rw [if_pos (ht.1 rfl), if_pos rfl]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨u, hu, _⟩
  have hu : u.val = (cells.val.drop (6 * k.val)).take 6 := by rw [hu, List.slice, h1, h3, h2]; simp
  have e : u.val.flatMap (nats ·.val) = (l.drop (1536 * k.val)).take 1536 := by
    rw [hu, Sr.flat_cut, hl, show 256 * (6 * k.val) = 1536 * k.val by omega]
  rw [h.t, bind_tc_ok]
  step with hp mu u (by simp [hu, lc]; omega) (fun p hp v hv => small _ (hl ▸ List.mem_flatMap.2
    ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take (hu ▸ hp)), List.mem_map_of_mem hv⟩)) as ⟨o, h4, h5⟩
  exact ⟨e ▸ h4, e ▸ h4 ▸ h5⟩
theorem first_pick_spec (s : Asked) (hb : s.block.b = b.val) (hm : s.mu = bytes mu.val) (start : Usize) : Coordinator.first_pick co b mu cells x start ⦃ r =>
    Res (fun a o => a.map (fun p => (p.1.val, p.2)) = o ∧ ∀ p ∈ o, p.1 < G.size ∧ Picked s.mu p.2) r
      (G.firstPick (owned x.val) D steer s l ((range G.size).drop start.val)) ⦄ := by
  have l2 := h.group.2.2.1
  unfold Coordinator.first_pick Coordinator.first_pick_loop
  refine span_scan stepsSize _ (fun j => G.firstPick (owned x.val) D steer s l ((range G.size).drop start.val) =
    G.firstPick (owned x.val) D steer s l ((range G.size).drop j)) _ _ _ rfl ?_ ?_
  · intro i it it' _ hi e g
    simp only [Coordinator.first_pick_loop.body, e, bind_tc_ok]
    step with pick_spec hw h full hp c b lb mu cells hl ll small i (by omega) as ⟨r, hr⟩
    rw [g, List.drop_eq_getElem_cons (by simp; omega), List.getElem_range, Group.firstPick, hb, hm]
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
    · exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, by rintro _ ⟨⟩; exact ⟨by show i.val < _; omega, hm ▸ e2 p rfl⟩⟩)
  · intro it it' e g
    simp only [Coordinator.first_pick_loop.body, e, bind_tc_ok]
    rw [g, List.drop_of_length_le (by simp [l2])]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simp⟩
end

theorem scored_did {steer} (hp : Steers co.steering steer) {s y} (hs : IsAsked G s y) (x : Slice (alloc.vec.Vec U8)) (start : Usize) :
    Coordinator.scored co s x start ⦃ Did (fun (a : Option (Usize × alloc.vec.Vec U8)) b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) (IsAsked G)
      (G.scored (owned x.val) D steer start.val) y ⦄ := by
  have mx := hw.max
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.group.2
  show Coordinator.scored co s x start ⦃ r => Res (fun (a : Option (Usize × alloc.vec.Vec U8)) b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) r.1
    (out (G.scored (owned x.val) D steer start.val) y).1 ∧ IsAsked G r.2 (out (G.scored (owned x.val) D steer start.val) y).2 ⦄
  unfold Coordinator.scored Group.scored
  rw [out_bind, out_get]
  dsimp only
  rw [owns_eq h hs.1, bind_tc_ok]
  by_cases k : G.Owns D y.block
  swap
  · rw [must_neg k]
    simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos k]
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, h.t]
  step as ⟨n, hn⟩
  step with Dealt.lengths_spec as ⟨r, hr⟩
  rw [hn, l2] at hr
  subst hr
  by_cases c : Counted (owned x.val) 25 (2 * G.size)
  swap
  · rw [must_neg c]
    simp only [c, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos c]
  simp only [c, if_true, branch_ok, bind_tc_ok]
  have ls : s.sds.val.length = y.sds.length := by rw [← hs.2.2.2.1, List.length_map]
  split
  · rw [must_neg (show ¬ y.sds.length = 25 by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, hs⟩
  have l : y.sds.length = 25 := by scalar_tac
  rw [must_pos l, out_bind, out_lift]
  have eb := hs.1.2.1
  step with cells_spec hw h hs l as ⟨r, hr⟩
  rcases e : G.opened D.pid y.block.b y.block.cms y.block.padded y.sds with a | cl <;> rw [e] at hr <;> rcases r with cells | _ <;> first | exact hr.elim | skip
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  obtain ⟨o1, o2⟩ := opened_ok (group_facts h.group.1).2.2.2.1 e
  simp only [branch_ok, bind_tc_ok, out_bind, out_lift]
  step with first_pick_spec hw h full hp c s.block.b (eb ▸ k.2) s.mu cells.deref (by rw [deref_val]; exact hr) o1 o2 y eb.symm hs.2.1.symm start as ⟨r, hr⟩
  rcases e : G.firstPick (owned x.val) D steer y cl ((range G.size).drop start.val) with a | o <;> rw [e] at hr <;> rcases r with o' | _ <;>
    first | exact hr.elim | skip
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  obtain ⟨rfl, g⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  rcases o' with _ | ⟨i, pick⟩
  · exact (spec_ok _).2 ⟨rfl, hs⟩
  obtain ⟨li, fp⟩ := g _ rfl
  simp only [Option.map_some, out_bind, out_set, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨c0, hc0⟩
  step as ⟨a1, ha1⟩
  step as ⟨o0, ho0⟩
  have cut : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨names.HASH⟩ pick.c_tilde.to_slice ⦃ t => t.val = pick.c_tilde.val.take 48 ⦄ := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, names.HASH]
  step with cut as ⟨t, ht⟩
  step with extend_spec c0 t (by simp [hc0, ht]; omega) as ⟨c1, hc1⟩
  step with Dealt.add_scores_spec c l4 (by omega) i li hw c1 (by simp [hc1, hc0, ht]) as ⟨c2, hc2, lc2⟩
  step as ⟨a2, ha2⟩
  step with extend_spec o0 a2.to_slice (by simp [ho0]; omega) as ⟨o1, ho1⟩
  step with Dealt.add_scores_spec c l4 (by omega) i li hw o1 (by simp [ho1, ho0]) as ⟨o2, ho2, _⟩
  have ec : bytes c2.val = two i.val ++ (bytes pick.c_tilde.val).take 48 ++ (scoreBytes (owned x.val) i.val).flatten := by
    rw [hc2, hc1, hc0, bytes_append, to_slice_val, ha, ht, bytes_take]
  obtain ⟨s1, s2, s3, s4, -, s7, -⟩ := hs
  refine ⟨?_, s1, s2, s3, s4, by rw [← ec]; rfl, s7, ?_⟩
  · show some (i.val, bytes o2.val) = some _
    rw [ho2, ho1, ho0, bytes_append, to_slice_val, to_slice_val, ha1, ha2, eb]
  · rintro _ ⟨⟩
    exact ⟨fp, by show List.length _ < _; rw [← ec, bytes_length]; omega⟩

end Refine.PingoHelped.Dealt
