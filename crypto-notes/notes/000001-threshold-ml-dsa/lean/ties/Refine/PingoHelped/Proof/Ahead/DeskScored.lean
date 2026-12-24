import Refine.PingoHelped.Proof.Ahead.DeskBase
import Refine.Pingo.Proof.Steps.Prove.Facts
/-! # Helpers ahead: the call of an attempt -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
open Refine.PingoHelped.Signer (scoreBytes Scores)
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

variable (hw : Words64) (h : IsDesk B co H D) (full : D.coins.length = H.Z.count)
include hw h full

section
variable {steer} (hp : Picks co.group.val steer) {x : Slice (alloc.vec.Vec U8)} (c : Counted (owned x.val) Γ.row.active (2 * H.Z.attempts))
  (b : Usize) (lb : b.val < H.key.blocks) (mu : Digest) (cells : Slice (Std.Array U16 256#usize)) {l} (hl : cells.val.flatMap (nats ·.val) = l)
  (ll : l.length = H.Z.attempts * 1536) (small : ∀ v ∈ l, v < 1024)
include hp c lb hl ll small
theorem pick_spec (k : Usize) (hk : k.val < H.Z.attempts) (v : Slice U16) (hv : nats v.val = (scoreBytes (owned x.val) k.val).map number) :
    Coordinator.pick co b mu cells v k ⦃ r => r = (if H.key.Window ⟨D.pid, D.digest, D.coins, [], []⟩ b.val k.val ((scoreBytes (owned x.val) k.val).map number) then
      steer (bytes mu.val) ((l.drop (1536 * k.val)).take 1536) else none) ∧ ∀ p ∈ r, Formed (bytes mu.val) p ⦄ := by
  have mx := hw.max
  have f := h.facts
  obtain ⟨-, -, -, l2, -, z6, fine⟩ := h.sizes.1
  have l4 := fine.2.2.1; have l6 := fine.2.2.2.2.2
  have lc : cells.val.length = 6 * H.Z.attempts := by have := Cm.flat_length cells.val; rw [hl, ll] at this; omega
  have lk : co.coins.masked.val.length = H.Z.series * H.Z.blocks * H.Z.attempts := by rw [← nats_length, h.engines.1, full]; rfl
  have lb : b.val < H.Z.series * H.Z.blocks := lb
  have : b.val * H.Z.attempts + k.val < H.Z.series * H.Z.blocks * H.Z.attempts := by nlinarith
  unfold Coordinator.pick
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨a, ha⟩
  rw [l2] at ha
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  have hu : u.val = D.coins[b.val * H.Z.attempts + k.val]! := by
    rw [← h.engines.1, getElem!_pos _ _ (by rw [nats_length]; omega), hu]; simp [nats, hi, ha]
  have lv : v.length = Γ.row.active := by
    have := congrArg List.length hv
    simpa [scoreBytes, c.1] using this
  refine spec_bind ((seats Γ H.K.j _ h.row).2.2 u v (by omega)) fun t ht => ?_
  have e : ∀ n (h : n = v.length), Coin.total (u.val : Coin.Score) Finset.univ (fun a : Fin v.length => ((v.val[a.val]!).val : Coin.Score)) =
      Coin.total (u.val : Coin.Score) Finset.univ fun a : Fin n => ((nats v.val)[a.val]! : Coin.Score) := by
    rintro _ rfl
    congr 1
    funext a
    have := a.2
    rw [getElem!_pos v.val _ a.2, getElem!_pos (nats v.val) _ (by simpa using this)]; simp [nats]
  rw [e _ lv.symm, hv, hu] at ht
  replace ht : t = true ↔ H.key.Window ⟨D.pid, D.digest, D.coins, [], []⟩ b.val k.val ((scoreBytes (owned x.val) k.val).map number) := ht
  cases t
  · exact (spec_ok _).2 ⟨(if_neg fun a => by simpa using ht.2 a).symm, by simp⟩
  rw [if_pos (ht.1 rfl), if_pos rfl]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨w, hw', _⟩
  have hw' : w.val = (cells.val.drop (6 * k.val)).take 6 := by rw [hw', List.slice, h1, h3, h2]; simp
  have e : w.val.flatMap (nats ·.val) = (l.drop (1536 * k.val)).take 1536 := by
    rw [hw', Sr.flat_cut, hl, show 256 * (6 * k.val) = 1536 * k.val by omega]
  rw [show co.z.signers = co.group.val.d.row.active from UScalar.eq_of_val_eq (z6.trans h.row.1.active.symm)]
  refine spec_mono (hp mu w (by simp [hw', lc]; omega) fun p hp v hv => small _ (hl ▸ List.mem_flatMap.2
    ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take (hw' ▸ hp)), List.mem_map_of_mem hv⟩)) fun o ⟨h4, h5⟩ => ⟨e ▸ h4, h5⟩
theorem first_pick_spec (s : Asked) (hb : s.block.b = b.val) (hm : s.mu = bytes mu.val) (start : Usize) : Coordinator.first_pick co b mu cells x start ⦃ r =>
    Res (fun a o => a.map (fun p => (p.1.val, p.2.1)) = o ∧ ∀ p ∈ a, p.1.val < H.Z.attempts ∧ Formed s.mu p.2.1 ∧ Scores (owned x.val) p.1.val ∧
        nats p.2.2.val = (scoreBytes (owned x.val) p.1.val).map number ∧ ∃ mu l, steer mu l = some p.2.1) r
      (H.firstPick (owned x.val) D steer s l ((range H.Z.attempts).drop start.val)) ⦄ := by
  have f := h.facts
  obtain ⟨-, -, -, l2, -, z6, fine⟩ := h.sizes.1
  unfold Coordinator.first_pick Coordinator.first_pick_loop
  refine span_scan stepsSize _ (fun j => H.firstPick (owned x.val) D steer s l ((range H.Z.attempts).drop start.val) =
    H.firstPick (owned x.val) D steer s l ((range H.Z.attempts).drop j)) _ _ _ rfl ?_ ?_
  · intro i it it' _ hi e g
    simp only [Coordinator.first_pick_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Bk.scores_of_spec c fine.2.2.1 (by omega) i (by omega)) fun r hr => ?_
    rw [g, List.drop_eq_getElem_cons (by simp; omega), List.getElem_range, Holder.firstPick, hb, hm]
    by_cases q : Scores (owned x.val) i.val
    swap
    · rw [if_neg q] at hr
      rcases r with _ | _ <;> cases hr
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [if_pos q]; rfl⟩
    rw [if_pos q] at hr
    rcases r with v | _ <;> first | exact hr.elim | skip
    rw [if_neg (not_not.2 q)]
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (pick_spec hw h full hp c b lb mu cells hl ll small i (by omega) v.deref (by rw [deref_val]; exact hr)) fun o ⟨e1, e2⟩ => ?_
    rw [← e1]
    rcases o with _ | p
    · exact (spec_ok _).2 (.inl ⟨rfl, rfl⟩)
    · refine (spec_ok _).2 (.inr ⟨_, rfl, rfl, ?_⟩)
      rintro _ ⟨⟩
      refine ⟨by show i.val < _; omega, e2 p rfl, q, hr, ?_⟩
      split at e1
      exacts [⟨_, _, e1.symm⟩, nomatch e1]
  · intro it it' e g
    simp only [Coordinator.first_pick_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [g, List.drop_of_length_le (by simp [l2])]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simp⟩
end

theorem scored_did {steer} (hp : Picks co.group.val steer) (hq : ∀ mu l, ∀ c ∈ steer mu l, ∀ v ∈ c.c.val, |v.val| ≤ 1) {s y} (hs : IsAsked H s y)
    (x : Slice (alloc.vec.Vec U8)) (start : Usize) : Coordinator.scored co s x start ⦃
      Did (fun a b => a.map (fun c => (c.1.val, bytes c.2.val)) = b) (IsAsked H) (H.scored (owned x.val) D steer start.val) y ⦄ := by
  have f := h.facts; have big := hw.max
  obtain ⟨-, -, -, l2, -, z6, fine⟩ := h.sizes.1
  have l4 := fine.2.2.1
  have ow := owns_eq h hs.1
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := id hs
  unfold Holder.scored
  refine opens_did h hs x _ _ _ (fun e => by simp only [Coordinator.scored, ow, if_neg e, branch_err, bind_tc_ok, residual_err]) (fun e c => ?_) fun e c => ?_
  all_goals
    unfold Coordinator.scored
    simp only [ow, if_pos e, branch_ok, bind_tc_ok]
    step as ⟨i, hi⟩
    step with lengths_spec as ⟨r, hr⟩
    rw [z6, hi, l2] at hr
    subst hr
  · simp only [show (2#usize).val = 2 from rfl, if_neg c, branch_err, bind_tc_ok, residual_err, spec_ok]
  simp only [show (2#usize).val = 2 from rfl, if_pos c, branch_ok, bind_tc_ok]
  unfold Did
  have ls : s.sds.val.length = y.sds.length := by rw [← a3, List.length_map]
  rw [Q.must_bind]
  split
  · rw [if_neg (show ¬ y.sds.length = Γ.row.active by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, hs⟩
  have l : y.sds.length = Γ.row.active := by scalar_tac
  rw [if_pos l, Q.lift_bind]
  have lo := h.order
  step as ⟨v, hv, lv⟩
  have ev : nats v.val = H.K.active := by rw [h.active, hv, z6]; simp [nats, List.slice]
  have lv : v.val.length = Γ.row.active := by simp [hv, List.slice]; omega
  have p1 : s.block.padded.val.length = H.Z.attempts * 1920 := by rw [← bytes_length, b4, b7]
  have p2 : s.block.cms.val.length = 64 * Γ.row.active := by rw [← bytes_length, b3, b6]
  refine spec_bind (open_spec (laws hw) hw co.pid s.block.b v s.block.cms.deref s.block.padded.deref s.sds.deref (by simp [p1]; omega) (by simp [lv, ls, l])
    (by simp [lv, p2])) fun r hr => ?_
  simp only [deref_val, h.names.1, b2, b3, b4, a3, ev] at hr
  rcases eo : opened D.pid y.block.b H.K.active y.block.cms y.block.padded y.sds with a | cl <;> rw [eo] at hr <;> rcases r with cells | _ <;>
    first | exact hr.elim | skip
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨hr, hs⟩
  obtain ⟨o1, o2⟩ := Sr.opened_ok eo
  rw [b7, Nat.mul_div_cancel _ (by norm_num)] at o1
  simp only [branch_ok, bind_tc_ok, Q.lift_bind]
  step with first_pick_spec hw h full hp c s.block.b (b2 ▸ b5) s.mu cells.deref (by rw [deref_val]; exact hr) o1 o2 y b2.symm a1.symm start as ⟨r, hr⟩
  generalize H.firstPick (owned x.val) D steer y cl _ = w at hr ⊢
  rcases w with a | o <;> rcases r with o' | _ <;> first | exact hr.elim | skip
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨hr, hs⟩
  obtain ⟨rfl, g⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  rcases o' with _ | ⟨k, pick, sc⟩
  · exact (spec_ok _).2 ⟨rfl, hs⟩
  obtain ⟨g1, g2, g3, g4, m', l', g5⟩ := g _ rfl
  dsimp only at g1 g2 g3 g4 g5
  simp only [Option.map_some, lift, bind_tc_ok, uncurry_apply_pair]
  step with reader_new_spec as ⟨r, _, l0⟩
  refine spec_bind (array_spec l0 48#usize) ?_
  rintro ⟨q, r'⟩ ⟨-, hq'⟩
  rw [if_pos (by simp)] at hq'
  rcases q with ct | _ <;> try exact hq'.1.elim
  have ec : bytes ct.val = (bytes pick.c_tilde.val).take 48 := by have := hq'.1; rw [to_slice_val] at this; exact this
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with after_spec hw k ct.to_slice (by simp) as ⟨n1, n2, n3⟩
  step as ⟨a, ha⟩
  step with after_spec hw s.block.b a.to_slice (by simp) as ⟨o, q2, q3⟩
  step with Bk.add_scores_spec c l4 (by omega) k g1 hw n1 (by simp at n3; omega) as ⟨n', m1, m2⟩
  step with Bk.add_scores_spec c l4 (by omega) k g1 hw o (by simp at q3; omega) as ⟨o', m3, _⟩
  rw [n2, to_slice_val, ec] at m1
  rw [q2, to_slice_val, ha, b2] at m3
  refine ⟨congrArg (fun b => some (k.val, b)) m3, hs.1, a1, a2, a3, .some ⟨rfl, ⟨b2, rfl, a2, ec, Pv.ints_self pick.c rfl, g4, fun i => ?_,
    by simp [scoreBytes, c.1, (counted_iff ..).1 c], fun o m => ?_⟩, m1, g2, rfl, g1, by rw [← m1, bytes_length]; omega⟩, a5, a6, a7, a8, a9, a10⟩
  · have : i.val < pick.c.val.length := by simp
    dsimp only; rw [getElem!_pos pick.c.val i.val this]; exact hq m' l' pick g5 _ (List.getElem_mem _)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
    exact g3 z hz

end Refine.PingoHelped.Ahead
