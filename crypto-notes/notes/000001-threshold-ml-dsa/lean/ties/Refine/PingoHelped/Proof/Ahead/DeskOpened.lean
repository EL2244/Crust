import Refine.PingoHelped.Proof.Ahead.DeskAdd
/-! # Helpers ahead: the coordinator forms both sums -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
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
variable {Γ : Family}

variable {H : Holder Γ} {co : Coordinator} {D : Desk H.τ}
variable [glaze_helped.Ext]
theorem twists_spec (O : Outside) (tr : Digest) (c : glaze_helped.ahead.Call) (l : Slice Usize) (w : List latent.Twist) (lw : w.length = l.val.length)
    (h : ∀ a (ha : a < l.val.length), latent.twist tr c.b c.k l.val[a] = .ok (w[a]'(lw ▸ ha)) ∧ latent.Twist.matrix (w[a]'(lw ▸ ha)) ⦃ m => MatrixIs O m.val (w[a]'(lw ▸ ha)) ⦄)
    (hl : l.val.length ≤ 17) : coordinator.twists tr c l ⦃ r => List.Forall₂ (TwistIs O) r.val w ⦄ := by
  have := @usize_big
  unfold coordinator.twists coordinator.twists_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (U64 × alloc.vec.Vec I32)) => List.Forall₂ (TwistIs O) o.val (w.take k)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < l.val.length := by simpa using hi
    have lo : o.val.length = i.val := by rw [ho.length_eq, List.length_take]; omega
    simp only [coordinator.twists_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    rw [ha, (h _ hi).1, bind_tc_ok]
    step with (h _ hi).2 as ⟨m, hm⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [ho', List.take_succ_eq_append_getElem (lw ▸ hi)]; exact List.rel_append ho (.cons ⟨rfl, hm⟩ .nil)⟩
  · intro it it' o e ho
    simp only [coordinator.twists_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lw])] at ho⟩
set_option maxHeartbeats 600000 in
theorem opened_did (hw : Words64) (h : IsDesk IsBasis co H D) {s y} (hs : IsAsked H s y) (x : Slice (alloc.vec.Vec U8)) (hp : D.prime ≠ []) (O w)
    (ht : Turned H O D y w) : Coordinator.opened co s x ⦃ Did Same (IsAsked H) (H.summed (owned x.val) D O w) y ⦄ := by
  have := hw.max; have f := h.facts; have hz := h.sizes.1; have hd := h.row
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := id hz
  obtain ⟨-, -, -, os, -⟩ := sizes_spec hw hd hz
  obtain ⟨f1, f2, f3, f4⟩ := h.kept.2.2.2 hp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := id hs
  unfold Holder.summed
  refine opens_did h hs x 64 _ _ (fun n => ?_) (fun p n => ?_) fun p n => ?_ <;> unfold Coordinator.opened <;> rw [owns_eq h a1]
  · simp only [if_neg n, bind_tc_ok, branch_err, residual_err]
  · simp only [if_pos p, bind_tc_ok, branch_ok]
    step with lengths_spec as ⟨r, hr⟩
    rw [hr, z6, if_neg n]
    simp only [bind_tc_ok, branch_err, residual_err, spec_ok]
  simp only [if_pos p, bind_tc_ok, branch_ok]
  step with lengths_spec as ⟨r, hr⟩
  rw [hr, z6, if_pos n]
  simp only [bind_tc_ok, branch_ok]
  unfold Did
  rw [Q.orFail_bind]
  rcases e1 : s.call with _ | ⟨pk, call, nm⟩ <;> rcases e2 : y.call with _ | c <;> rw [e1, e2] at a5 <;> cases a5
  · exact (spec_ok _).2 ⟨rfl, hs⟩
  rename_i a5
  obtain ⟨-, k1, -, -, k2, k3, -⟩ := a5
  dsimp only at k1
  obtain ⟨t1, t2⟩ := ht c e2
  have l1 := a6.length_eq; have l2 := a9.length_eq; have l3 := a11.length
  simp only [Option.elim]
  rw [Q.must_bind]
  obtain ⟨sec, es, vs⟩ : ∃ sec : Usize, (if co.z.coin = true then ok (true, co.z.signers) else ok (false, 0#usize)) = ok (co.z.coin, sec) ∧
      sec.val = if H.Z.coin then Γ.row.active else 0 := by
    rw [← z1]; cases co.z.coin
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, z6⟩]
  rw [es]
  simp only [bind_tc_ok, uncurry_apply_pair]
  by_cases c1 : y.proofs.length = Γ.row.active
  swap
  · rw [if_neg (c := _ ∧ _) fun q => c1 q.1, if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, hs⟩
  rw [if_neg (c := (_ != _) = true) (by scalar_tac)]
  by_cases c2 : Γ.row.active ≤ y.weights.length
  swap
  · rw [if_neg (c := _ ∧ _) fun q => c2 q.2.1, if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, hs⟩
  rw [if_neg (c := _ < _) (by scalar_tac)]
  by_cases c3 : y.second.length = if H.Z.coin then Γ.row.active else 0
  swap
  · rw [if_neg (c := _ ∧ _) fun q => c3 q.2.2, if_pos (by rw [← vs] at c3; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, hs⟩
  rw [if_neg (c := (_ != _) = true) (by rw [← vs] at c3; scalar_tac), if_pos (c := _ ∧ _) ⟨c1, c2, c3⟩, Q.lift_bind]
  have hb : c.2.1.b < H.Z.series * H.Z.blocks := k2 ▸ a1.2.2.2.2.1
  have b0 : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun e => by simp [e] at hb
  have sl : c.2.1.b / H.Z.blocks < H.Z.series := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ob : H.Z.ofSeries Γ ≤ 17 * 344 := by
    unfold Form.ofSeries Form.places; exact Nat.mul_le_mul (by omega) (by split <;> omega)
  have m1 : (c.2.1.b / H.Z.blocks + 1) * H.Z.ofSeries Γ ≤ H.Z.series * H.Z.ofSeries Γ := Nat.mul_le_mul_right _ sl
  have m2 : (c.2.1.b / H.Z.blocks + 1) * (1 + Γ.row.active) ≤ H.Z.series * (1 + Γ.row.active) := Nat.mul_le_mul_right _ sl
  have m3 : H.Z.series * H.Z.ofSeries Γ ≤ 2 ^ 16 * (17 * 344) := Nat.mul_le_mul z7.1.le ob
  have m4 : H.Z.series * (1 + Γ.row.active) ≤ 2 ^ 16 * 18 := Nat.mul_le_mul z7.1.le (by omega)
  have m5 : (c.2.1.b + 1) * H.Z.attempts ≤ H.Z.count := Nat.mul_le_mul_right _ hb
  have cnt : H.Z.count ≤ 2 ^ 16 := z7.2.2.2.2.2
  rw [Nat.succ_mul] at m1 m2 m5
  have lo := h.order
  have kb := k1.1; have kk := k1.2.1
  step as ⟨ser, er⟩
  rw [kb, z3] at er
  step as ⟨s1, q1, _⟩
  have q1 : nats s1.val = H.K.active := by rw [q1, h.active, z6]; simp [nats, List.slice]
  have ls : s1.val.length = Γ.row.active := by scalar_tac
  step with twists_spec O co.tr call s1 w (by omega) (fun a ha => t2 a (by omega) _ (List.getElem?_eq_getElem _) co.tr call.b call.k _ h.names.2.2.1 kb kk
    (by rw [← q1]; simp [nats, ha])) (by omega) as ⟨tw, htw⟩
  rw [show ({ co.z with coin := co.z.coin } : Sizes) = co.z from rfl]
  step with os as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step with os as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [er, e3] at e4
  rw [e5, er, e6, Nat.succ_mul] at e7
  have lp := h.sums.2.2.2.1.length
  step as ⟨vals, ev, _⟩
  have hv : Holds vals.val ((D.prime.drop (c.2.1.b / H.Z.blocks * H.Z.ofSeries Γ)).take (H.Z.ofSeries Γ)) := by
    have := holds_slice h.sums.2.2.2.1 i4.val i7.val
    rwa [← ev, List.slice, e7, e4, Nat.add_sub_cancel_left] at this
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (apply_spec hw hd hz O _ (x := c.2.1) (proofs := y.proofs) (twists := w) (w := y.weights) (second := (y.first, y.z, y.second)) co.basis h.sizes.2
    k1 er H.K.active (by simp [h.active]) (by simp; omega) (by simpa using a6) c1 (by simpa using htw) t1 (by simpa using a11) c2
    (fun k => ⟨a7, a8, by simpa [k] using c3, by simpa using a9⟩) vals _ hv (by simp; omega) (by simpa using h.sums.2.2.1) f2 co.one h.sums.2.1) fun e he => ?_
  dsimp only at he
  rw [h.names.1] at he
  have lb := h.sums.2.2.2.2.length
  have at' (i : ℕ) (hi : i < co.binary.val.length) : bigVal H.τ co.binary.val[i] = D.binary.getD i 0 := (eachL_of h.sums.2.2.2.2).2 i hi
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  rw [z6] at e8
  rw [z2, e8] at e9
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  rw [kb, z4] at e11
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  step as ⟨y0, hy0⟩
  step with all_chi_spec hw H.τ s.proofs.deref (by simpa using a6) (by omega) as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step with times_spec H.τ as ⟨fx, hfx⟩
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  rw [z6] at e14
  rw [er, e14] at e15
  step as ⟨i16, e16⟩
  step as ⟨b3, hb3⟩
  step with plus_spec H.τ as ⟨b4, hb4⟩
  step with plus_spec H.τ as ⟨b5, hb5⟩
  rw [hb4, hfx, hb1, hy0, hb2, hb3, at', at', at', show i13.val = 1 + H.Z.series * (1 + Γ.row.active) + c.2.1.b * H.Z.attempts + c.2.1.k by omega,
    show i16.val = 1 + c.2.1.b / H.Z.blocks * (1 + Γ.row.active) by omega, show D.binary.getD 0 0 = D.binary.headD 0 by cases D.binary <;> rfl] at hb5
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (add_each_spec hw H.τ x _ _ (A := [_]) (C := [_]) ⟨by simpa using he.1, by simpa using he.2⟩ (congrArg (· :: []) hb5) (by simp) (by simp)) ?_
  rintro ⟨r2, u, v⟩ g
  simp only [List.length_singleton] at g
  generalize List.mapM (front · (pair H.τ 1 1)) _ = q at g ⊢
  rcases r2 with _ | er <;> rcases q with ez | q <;> try exact g.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨g, hs⟩
  obtain ⟨g1, g2⟩ := g
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have lu : u.val.length = 1 := g1.length
  have lv : v.val.length = 1 := g2.length
  step as ⟨f1, hf1⟩
  have i1 := g1.get 0 (by omega)
  rw [show u.val[0] = f1 by simp [hf1, Array.from_slice, lu]] at i1
  step with encode_is i1 as ⟨a, ha⟩
  step as ⟨n1, hn1⟩
  step as ⟨b6, hb6⟩
  have i2 := (eachL_of g2).2 0 (by omega)
  rw [show v.val[0] = b6 by simp [hb6, Array.from_slice, lv]] at i2
  step with encode_spec H.τ as ⟨a', ha'⟩
  rw [show bigVal H.τ b6 = _ from i2] at ha'
  step with extend_spec n1 a'.to_slice (by simp [hn1]; omega) as ⟨n2, hn2⟩
  have l64 : n2.val.length = 64 := by simp [hn2, hn1]
  step with last_view_spec hw s.view n2.deref (by simpa using l64) as ⟨vw, hvw⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step with after_spec hw call.b n2.deref (by simp [l64]) as ⟨o, ho, _⟩
  have s1 (a : F) : (plus [a] (sums 1 (q.map (·.1))))[0]! = a + (q.map (·.1[0]!)).sum := by
    simp only [plus, sums, List.mapIdx_cons, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, List.getElem!_cons_zero, List.map_map]
    congr 3; funext v; simp; rfl
  have s2 (a : H.τ.E) : (plus [a] (sums 1 (q.map (·.2)))).getD 0 0 = a + (q.map (·.2.headD 0)).sum := by
    simp only [plus, sums, List.mapIdx_cons, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, List.map_map]
    congr 3; funext v; rcases v with ⟨_, _ | _⟩ <;> rfl
  rw [s1] at ha
  dsimp only at ha'
  rw [s2] at ha'
  have e2' := congrArg bytes hn2
  rw [bytes_append, hn1, to_slice_val, to_slice_val, ha, ha'] at e2'
  rw [deref_val, e2'] at ho hvw
  rw [Q.set_bind]
  exact ⟨ho.trans (by rw [kb, ← List.append_assoc]), a1, a2, a3, a4, by rw [← e1, ← e2]; exact hs.2.2.2.2.1, a6, a7, a8, a9, a10 ▸ hvw, ⟨by simp, rfl⟩⟩

end Refine.PingoHelped.Ahead
