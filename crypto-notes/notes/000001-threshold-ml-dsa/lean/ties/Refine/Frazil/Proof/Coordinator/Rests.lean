import Refine.Frazil.Proof.Coordinator.Cut
import Refine.Frazil.Proof.Coordinator.Steps
/-! # Respond, and the rests that answer it -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

omit X in
theorem behind_spec (m : Messages) (len : Usize) (h : ∀ v ∈ m.val, len.val + v.val.length ≤ Usize.max) :
    coordinator.levers.behind m len ⦃ r => owned r.val = (owned m.val).map (List.replicate len.val 0 ++ ·) ⦄ := by
  unfold coordinator.levers.behind coordinator.levers.behind_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = ((owned m.val).take k).map (List.replicate len.val 0 ++ ·))
    _ _ _ _ (by simp) (by simp [owned, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro j it it' o hj e ho
    have hj : j.val < m.val.length := by simpa using hj
    have lo : o.val.length ≤ j.val := by have := congrArg List.length ho; simp [owned] at this; omega
    have := m.property
    simp only [coordinator.levers.behind_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨w, hw⟩
    step as ⟨v, hv⟩
    step with extend_spec w v.deref (by have := h v (hv ▸ List.getElem_mem _); simp [deref_val, hw]; omega) as ⟨u, hu⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [owned] using hj), List.map_append, ← ho, ho']
    simp [owned, hu, hw, hv, deref_val, bytes]; exact .inr rfl
  · intro it it' o e ho
    simp only [coordinator.levers.behind_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [owned])]⟩
omit X in
theorem cutAt_drop {m : List Bytes} {i len : ℕ} (h : ∀ x ∈ m, x.length ≤ i + len) : cutAt m i len = m.map (·.drop i) :=
  List.map_congr_left fun x hx => List.take_of_length_le (by have := h x hx; simp; omega)
omit X in
theorem lengths_of {a b : List (alloc.vec.Vec U8)} {n : ℕ} (e : a.map (·.val.length) = b.map (·.val.length)) (h : ∀ v ∈ b, v.val.length = n) :
    a.length = b.length ∧ ∀ v ∈ a, v.val.length = n := by
  refine ⟨by simpa using congrArg List.length e, fun v hv => ?_⟩
  obtain ⟨u, hu, eu⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := fun a : alloc.vec.Vec U8 => a.val.length) hv)
  rw [← eu, h u hu]

theorem open_rests_spec (W : Words64) {c b r f} (h : At c b) (S : U32) (hS : Signers c.group.profile S.val) (μ : Digest) (hr : IsLive r f)
    (he : Ends c.group.profile r f) (hf : FitDue c.group.profile f) (m : Messages) (sz : Sizes (owned m.val) c.group.profile.t.val (restBytes c.group.profile)) :
    coordinator.levers.Coordinator.open_rests c r S μ m ⦃ o =>
      Matches (fun a y => ∃ s, a = .Rest s ∧ s.map sent = y) o (b.readsRests c.group S.val (bytes μ.val) f (owned m.val)) ⦄ := by
  have hp := h.fixed.1.row
  have := hp.bundles_le; have := bodyBytes_le hp; have := he.order; have z8 := he.form.2; have hpk := hf.picks
  have ho : 0 < f.opened ∧ f.opened ≤ f.named + f.asked := by have := hf.order; split at this <;> omega
  obtain ⟨-, f2, -, f4, -, f6, -, -, f9⟩ := hr.fields
  have lp : r.positions.val.length = f.positions.length := by rw [← f2]; simp [pairs]
  have lc : r.chains.val.length = c.group.profile.t.val := by rw [← hf.chains, ← f6]; simp
  have lm : m.val.length = c.group.profile.t.val := by rw [← sz.1]; simp [owned]
  have ld : r.due.val.length = c.group.profile.t.val := by rw [← hf.due.1, ← he.due]; simp [owned]
  unfold coordinator.levers.Coordinator.open_rests Board.readsRests
  step as ⟨i, hi⟩
  have ei : i.val = f.opened - 1 := by omega
  step as ⟨nm, kit, hname⟩
  have en : ident nm = f.positions[f.opened - 1]!.1 := by
    rw [← f2, ← ei, getElem!_pos _ _ (by simp [pairs]; omega)]; simp only [pairs, List.getElem_map, ← hname]
  rw [← en, ← ei]
  step with held_at_spec h nm as ⟨o, hk⟩
  rcases ek : b.kept (ident nm) with _ | y <;> rw [ek] at hk <;> cases hk
  · exact (spec_ok _).2 rfl
  rename_i k hk
  step with head_bytes_on W hp 0#usize (by simp) as ⟨terms, hterms⟩
  have et : terms.val = termsBytes c.group.profile := hterms
  step with bundles_served hp as ⟨n, hn⟩
  step with wide_bytes_spec n 23#usize (by have := usize_big; show n.val * 23 + 7 ≤ _; omega) as ⟨len, hlen⟩
  have el : len.val = restBytes c.group.profile := by rw [hlen, hn]; rfl
  have l2 : len.val ≤ 2000 := by rw [hlen]; show (n.val * 23 + 7) / 8 ≤ _; omega
  have lv : ∀ v ∈ m.val, v.val.length = len.val := fun v hv => by rw [el, ← sz.2 _ (List.mem_map_of_mem hv)]; simp [bytes]
  step as ⟨i2, hi2⟩
  have e2 : i2.val = headBytes c.group.profile := by rw [hi2, et, z8]; rfl
  step with behind_spec m i2 (fun v hv => by have := usize_big; rw [lv v hv]; omega) as ⟨whole, hw⟩
  have lw : whole.val.length = c.group.profile.t.val ∧ ∀ v ∈ whole.val, v.val.length = i2.val + len.val := by
    refine ⟨by simpa [owned, lm] using congrArg List.length hw, fun v hv => ?_⟩
    have hv : bytes v.val ∈ owned whole.val := List.mem_map_of_mem hv
    obtain ⟨_, hu, eu⟩ := List.mem_map.1 (hw ▸ hv)
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
    simpa [bytes, lv u hu'] using (congrArg List.length eu).symm
  obtain ⟨-, -, -, -, _, eR⟩ := rule_ok
  simp only [eR, holds_eq, bind_tc_ok, if_true, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair, bind_assoc_eq]
  step with unwrap_spec r i whole.slice (lw.1.trans lc.symm) as ⟨s, hs, hs'⟩
  change owned s.val = List.zipWith _ (chs r) (owned whole.val) at hs
  simp only [chs, f4, f6, hw, e2] at hs
  obtain ⟨ls, ls'⟩ := lengths_of hs' lw.2
  step as ⟨i4, hi4⟩
  step with cut_spec (alloc.vec.Vec.deref ⟨s⟩) terms i4 (fun v hv => by rw [deref_val] at hv; rw [ls' v hv]; omega) as ⟨u, hu, hu1, hu2⟩
  rw [deref_val] at hu hu1
  change owned u.val = cutAt (owned s.val) _ _ at hu
  rw [cutAt_drop fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; rw [bytes_length, ls' w hw]; omega] at hu
  have lu : u.val.length = c.group.profile.t.val := hu1.trans (ls.trans lw.1)
  step as ⟨all, ha⟩
  have la : all.val.length = c.group.profile.t.val := by rw [← hS.length, ← ha]; simp [nats]
  step with unlock_spec W he f4 i (by omega) all.deref r.due.deref u.slice (by rw [deref_val, la]; exact lu) (by rw [deref_val, ld]; exact lu)
    (fun v hv => by
      have hv : bytes v.val ∈ owned r.due.val := List.mem_map_of_mem (deref_val _ ▸ hv)
      have := hf.due.2 _ (he.due ▸ hv); have := key_le c.group.profile
      rw [bytes_length] at *; omega) as ⟨pts, hpts, lpts⟩
  obtain ⟨lq, lq'⟩ := lengths_of lpts hu2
  step with cut_spec (alloc.vec.Vec.deref ⟨pts⟩) r.zeros len (fun v hv => by rw [deref_val] at hv; rw [lq' v hv]; omega) as ⟨z, hz, hz1, _⟩
  rw [deref_val] at hz hz1
  change owned z.val = cutAt (owned pts.val) _ _ at hz
  rw [cutAt_drop fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; rw [bytes_length, lq' w hw]; omega, hpts, deref_val, deref_val, ha, he.due,
    show owned u.slice.val = _ from hu, List.zip_map_right, List.zip_map_right, List.map_map, List.map_map, hs, z8, et] at hz
  step with response_spec W hp S z.deref k.e.deref y.e (by rw [deref_val, hS.length]; exact (hz1.trans (lq.trans lu)).ge)
    (by rw [deref_val]; exact hk.1) as ⟨o2, h2⟩
  rw [deref_val, hz] at h2
  generalize er : response c.group.profile S.val _ y.e = Z at h2
  have ex : ∀ k : Held → Except Abort (Option Bytes), (orElse Abort.Used (some y) >>= k) = k y := fun _ => rfl
  rw [ex]
  erw [er]
  cases h2
  · rename_i w Z hw
    have lk := hr.1.length_eq
    step as ⟨pk, hpk'⟩
    have lt : i.val < f.picks.length := by omega
    have hc' : IsChosen pk f.picks[i.val] := by
      have := List.forall₂_iff_get.1 hr.1 |>.2 i.val (by omega) lt
      rw [hpk']; simpa only [List.get_eq_getElem] using this
    step with finish_spec h μ pk _ hc' w.deref Z (by rw [deref_val]; exact hw) as ⟨sig, hsig⟩
    exact ⟨_, rfl, by rw [List.getElem?_eq_getElem lt]; exact hsig⟩
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩

theorem ask_rests_spec (W : Words64) {c b r f} (h : At c b) (hn : Room (2 ^ 33) b) (S : U32) {μ} (ht : b.task = some (S.val, μ)) (hr : IsLive r f)
    (fm : Formed c.group.profile r) (hi : f.index → Pulls c.group.profile 4) (keys : alloc.vec.Vec (alloc.vec.Vec U8))
    (hf : FitDue c.group.profile { f with due := owned keys.val }) :
    coordinator.levers.Coordinator.ask_rests c r S keys ⦃ t c' => Gave next c (b.asksRests c.group S.val f (owned keys.val)) (.Ok t, c') ⦄ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hr.fields
  have hS := h.fit.task _ ht
  have pos : 0 < f.opened := hf.order.1
  have lk : keys.val.length = c.group.profile.t.val := by simpa [owned] using hf.due.1
  have hk : ∀ k ∈ owned keys.val, k.length ≤ 64 := fun k hk => (hf.due.2 k hk).trans_le (key_le _)
  let F (i : ℕ) := entry 6 f.coin (le 1 (f.opened - 1) ++ (owned keys.val)[i]!)
  have hF : ∀ i, (F i).length ≤ 128 := fun i => by simpa [F, showEntry, entry] using showEntry_len f _ hk i
  unfold coordinator.levers.Coordinator.ask_rests
  step as ⟨all, ha⟩
  have hall : nats all.val = b.task.elim [] (rising ·.1) := by rw [ha, ht]; rfl
  have la : all.val.length = c.group.profile.t.val := by rw [← hS.2, ← ha]; simp [nats]
  have hal : all.val.length ≤ 32 := by have := h.fixed.1.row.sizes; omega
  have hlt := task_signers h
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hnd : (nats all.val).Nodup := by rw [ha]; exact rising_nodup _
  let G (i j : ℕ) := paid c.group.profile b.owed[j]! ++ F i
  refine spec_bind (Pₘ := fun r => Paid c b (nats all.val) r.1 ∧ owned r.2.val = (nats all.val).mapIdx G) ?_ ?_
  · unfold coordinator.levers.Coordinator.ask_rests_loop
    refine index_loop _ (fun i (st : Coordinator × alloc.vec.Vec (alloc.vec.Vec U8)) => Paid c b ((nats all.val).take i) st.1 ∧
      owned st.2.val = ((nats all.val).take i).mapIdx G) _ _ _ _ (by simp) ⟨Paid.start h, by simp [owned]⟩ ?_ ?_
    · rintro i it it' ⟨c', out⟩ hi en ⟨hc, ho⟩
      simp only at hc ho
      unfold coordinator.levers.Coordinator.ask_rests_loop.body
      simp only [en, bind_tc_ok]
      have hi' : i.val < all.val.length := by scalar_tac
      have hi3 : i.val < (nats all.val).length := by simp [nats]; exact hi'
      step as ⟨j, hj⟩
      have hjv : j.val = (nats all.val)[i.val] := by rw [hj]; simp [nats]
      have hjb : j.val < b.owed.length := by rw [hjv]; exact hlt _ (hall ▸ List.getElem_mem _)
      refine spec_bind (pay_next hc j hjb (hjv ▸ not_mem_take hnd _)) ?_
      rintro ⟨v, c''⟩ ⟨hv, k⟩
      simp only [uncurry_apply_pair]
      step as ⟨s, hs⟩
      step as ⟨kv, hkv⟩
      step as ⟨s2, hs2⟩
      have hkl : kv.val.length ≤ 64 := by simpa [bytes] using hk (bytes kv.val) (List.mem_map_of_mem (hkv ▸ List.getElem_mem _))
      step with entry_spec W view.RESPOND r.coin s2 (by rw [hs2, hs]; simp [joined, parts, deref_val]; omega) as ⟨x, hx⟩
      have hxb : bytes x.val = F i.val := by
        show sent x = _
        have hik : i.val < keys.val.length := by omega
        rw [hx, hs2, hs, f1]
        simp [F, joined, parts, deref_val, view.RESPOND, owned, hkv, hik, hi2, bytes]
        have hb : byte (UScalar.cast UScalarTy.U8 i1) = Fin.ofNat 256 (f.opened - 1) := by
          apply Fin.ext
          simp [byte, Fin.ofNat, UScalar.cast_val_eq, hi1, f9]
        rw [hb]; simp [le]
      have hvl : v.val.length < 2 ^ 33 := by
        have := hn.2.2.2 _ (List.getElem_mem hjb)
        have l1 := paid_le c.group.profile b.owed[j.val]!
        rw [← hv, getElem!_pos b.owed j.val hjb] at l1
        simp [bytes] at l1; omega
      have hxl : x.val.length ≤ 128 := by have := congrArg List.length hxb; have := hF i.val; simp [bytes] at *; omega
      have hol : out.val.length ≤ i.val := by have := congrArg List.length ho; simp [owned] at this; omega
      step as ⟨w, hw⟩
      · rw [deref_val, umax W]; omega
      step as ⟨out1, hout1⟩
      refine ⟨_, rfl, by rwa [List.take_add_one, List.getElem?_eq_getElem hi3, Option.toList_some, ← hjv], ?_⟩
      simp only [hout1, owned, List.map_append, List.map_cons, List.map_nil]
      rw [show out.val.map (fun s => bytes s.val) = _ from ho, List.take_add_one, List.getElem?_eq_getElem hi3, Option.toList_some, List.mapIdx_concat,
        List.length_take_of_le hi3.le, hw, deref_val, show bytes (v.val ++ x.val) = bytes v.val ++ bytes x.val from List.map_append .., hv, hxb, hjv]
    · rintro it it' ⟨c', out⟩ en ⟨hc, ho⟩
      unfold coordinator.levers.Coordinator.ask_rests_loop.body
      simp only [en, bind_tc_ok, spec_ok]
      rw [List.take_of_length_le (by simp [nats])] at hc ho
      exact ⟨_, rfl, hc, ho⟩
  rintro ⟨c1, out⟩ ⟨hc1, ho⟩
  rw [ha] at hc1 ho
  have m1 := hc1.signers h
  simp only [uncurry_apply_pair, spec_ok]
  refine ⟨by simp only [Board.asksRests, Matches, next, ho]; rfl, ⟨m1.1.fixed, m1.1.plain, ⟨m1.1.form.1, by rintro _ ⟨⟩; exact m1.2.1 ▸ fm⟩, m1.1.batches,
    .some ⟨hr.1, ?_⟩, { m1.1.fit with run := ?_, index := ⟨m1.1.fit.index.1, by rintro _ ⟨⟩; exact m1.2.1 ▸ hi⟩ }⟩, m1.2⟩
  · simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, hr.cut.1]
  · rintro _ ⟨⟩
    have := h.fixed.1.row.late_eq
    have full : owned keys.val ≠ [] := fun z => by have := congrArg List.length z; simp [owned, lk] at this; omega
    rw [m1.2.1, if_neg full]
    exact ⟨by simp [Board.asksRests, ht], hf⟩

theorem responded_spec (W : Words64) {c b r f} (h : At c b) (hn : Room (2 ^ 33) b) (hb : b.run = none) (hr : IsLive r f)
    (he : Ends c.group.profile r f) (ho : f.opened ≤ f.positions.length) (s : Option (alloc.vec.Vec U8)) :
    coordinator.levers.Coordinator.responded c r s ⦃ Gave next c ((s.map sent).elim ((b.ends c.group f f.opened).resume c.group) fun sig =>
      (.ok (.signed sig), { b.ends c.group f f.opened with task := none })) ⦄ := by
  have f9 := hr.fields.2.2.2.2.2.2.2.2
  unfold coordinator.levers.Coordinator.responded
  step with end_spec W h hn (by norm_num) he r.opened (by omega) as ⟨c1, m1⟩
  rw [f9] at m1
  cases s with
  | none =>
    refine spec_mono (resume_spec W m1.1 (room_ends c.group hn f _ he.order.2) (by norm_num)) fun _ k => Gave.after m1 ?_
    rwa [m1.2.1] at k
  | some sig => exact (spec_ok _).2 ⟨rfl, m1.trans (m1.1.done ((ends_stays ..).2.trans hb))⟩

end Refine.Frazil.Desk.Proof
