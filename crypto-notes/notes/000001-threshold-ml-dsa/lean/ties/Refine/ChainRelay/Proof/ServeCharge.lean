import Refine.ChainRelay.Proof.ServeParts
/-! The price of an answer and the asker's credit. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem nodup_le {l : List ℕ} {n : ℕ} (h : l.Nodup) (hn : ∀ p ∈ l, p < n) : l.length ≤ n := by
  have := (List.subperm_of_subset h (l₂ := List.range n) fun p hp => List.mem_range.2 (hn p hp)).length_le
  simpa using this
theorem set_set {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x y : T) : ((v.set i x).set i y).val = v.val.set i.val y := by
  simp

theorem charge_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (k : Usize) (hk : k.val < r.kept.val.length) (p : U32)
    (hp : p.val < s.peers.length) (count : Usize) (hc : count.val ≤ r.kept.val[k.val].digests.val.length) (toss : U64) :
    core.Relay.charge LI HI r k p count toss ⦃ x =>
      x.1 = Spec.sends C s (toKept r.kept.val[k.val]) p.val count.val toss.val ∧
      Rep LI HI C x.2 (Spec.charge C s (toKept r.kept.val[k.val]) p.val count.val) ⦄ := by
  have mx := h.max
  have f := h.fixed.fits
  have hn := h.n
  have ⟨n1, n2⟩ := f.n
  obtain ⟨k1, k2, k3, k4, -, -, k7, k8⟩ := ok.kept (toKept r.kept.val[k.val]) (by rw [h.kept]; simp; exact ⟨_, List.getElem_mem hk, rfl⟩)
  have hh := nodup_le k7 k8
  have hp' : p.val < r.peers.val.length := by rwa [← h.peers_len]
  have hq : (place p).val < r.peers.val.length := by simpa using hp'
  have ep := h.peer hp'
  have hm : (s.peer p.val).mark ≤ s.earned :=
    ok.marks _ (by simp [Spec.State.peer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp])
  generalize eK : toKept r.kept.val[k.val] = K at *
  have e1 : K.part = r.kept.val[k.val].part.val := by rw [← eK]; rfl
  have e2 : K.heard = nats r.kept.val[k.val].heard.val := by rw [← eK]; rfl
  have e3 : K.digests.length = r.kept.val[k.val].digests.val.length := by rw [← eK]; simp [toKept]
  have e4 : K.repeated = r.kept.val[k.val].repeated := by rw [← eK]; rfl
  have e5 : K.heard.length = r.kept.val[k.val].heard.val.length := by simp [e2, nats]
  have hb : count.val * K.part ≤ 2 ^ 40 := (Nat.mul_le_mul_right _ (by omega)).trans (k1 ▸ k3)
  have hl : K.length ≤ 2 ^ 40 := by unfold Spec.Kept.length; omega
  have hf : C.faults ≤ C.n - 1 := Nat.div_le_self ..
  unfold core.Relay.charge
  simp only [idx_eq _ _ hk, lift_eq, bind_tc_ok, contains_peer, deref_val, ← e2, idx_eq _ _ hq, idx_mut_eq _ _ hq,
    Std.uncurry_apply_pair]
  step as ⟨b, eb⟩
  rw [← e1] at eb
  have e6 : (core.convert.num.FromUsizeBool.from (decide (p.val ∈ K.heard))).val = if p.val ∈ K.heard then 1 else 0 := by
    by_cases c : p.val ∈ K.heard <;> simp [core.convert.num.FromUsizeBool.from, c]
  step as ⟨others, eo⟩
  · rw [e6]; split
    · next c => have := List.length_pos_of_mem c; simp; omega
    · omega
  refine spec_bind (faults_spec h) fun fa efa => ?_
  refine spec_bind (length_spec _) fun len el => ?_
  rw [eK] at el
  step as ⟨n', en⟩
  refine spec_bind (faults_spec h) fun fb efb => ?_
  step as ⟨w, ew⟩
  have ew' : (UScalar.cast .U64 w).val = C.n - 1 - C.faults := by rw [usize_cast_u64]; omega
  have hcap : K.length * (C.n - 1 - C.faults) ≤ 2 ^ 40 * 2 ^ 16 := Nat.mul_le_mul hl (by omega)
  step as ⟨cap, ec⟩
  have em : (s.peer p.val).mark = r.peers.val[(place p).val].mark.val := by rw [ep]; simp [toPeer]
  have ecr : (s.peer p.val).credit = r.peers.val[(place p).val].credit.val := by rw [ep]; simp [toPeer]
  have ee := h.earned
  step as ⟨d, ed⟩
  refine spec_bind (min_u64 _ _) fun cr hcr => ?_
  have ecr' : cr.val = Spec.credit C s K p.val := by
    rw [hcr, sat_u64, ed, ec, el, ew', Spec.credit, ecr, em, ee]
  have epr : (UScalar.cast .U64 (core.num.Usize.saturating_sub others fa)).val = Spec.price C K p.val := by
    rw [usize_cast_u64, sub_usize, eo, e6, efa, Spec.price, e5]; simp
  generalize UScalar.cast .U64 (core.num.Usize.saturating_sub others fa) = pr at *
  have hpr : pr.val ≤ 2 ^ 16 := by rw [epr, Spec.price]; omega
  have hq1 : ∀ x, (place p).val < (r.peers.set (place p) x).val.length := fun x => by simpa using hp'
  have hq2 : ∀ x y, (place p).val < ((r.peers.set (place p) x).set (place p) y).val.length := fun x y => by simpa using hp'
  simp only [uidx_mut_eq _ _ (hq1 _), bind_tc_ok, Std.uncurry_apply_pair]
  have wrote : ∀ (c : U64) (v : alloc.vec.Vec core.PeerState) (cost : ℕ), c.val = Spec.credit C s K p.val - cost →
      v.val = r.peers.val.set p.val { r.peers.val[p.val] with credit := c, mark := r.earned } →
      Rep LI HI C { r with peers := v } (s.onPeer p.val fun x =>
        { x with credit := Spec.credit C s K p.val - cost, mark := s.earned }) := fun c v cost e hv =>
    h.onPeer hp' hv _ (by rw [ep, ← e, ee]; rfl)
  have h1 := wrote cr ((r.peers.set (place p) { r.peers.val[(place p).val] with credit := cr }).set (place p)
    { (r.peers.set (place p) { r.peers.val[(place p).val] with credit := cr }).val[(place p).val]'(hq1 _) with
      mark := r.earned }) 0 ecr' (by simp)
  refine spec_bind (share_spec h1) fun o ho => ?_
  cases o with
  | none =>
    have : C.share = none := ho.symm
    exact (spec_ok _).2 ⟨by simp [Spec.sends, this], h1.to (by simp [Spec.charge, this])⟩
  | some share =>
    have es : C.share = some share.val := ho.symm
    have hbp : count.val * K.part * pr.val ≤ 2 ^ 40 * 2 ^ 16 := Nat.mul_le_mul hb hpr
    have eb' : (UScalar.cast .U64 b).val = count.val * K.part := by rw [usize_cast_u64, eb]
    have hmul : (UScalar.cast .U64 b).val * pr.val ≤ U64.max := eb' ▸ hbp.trans (by scalar_tac)
    dsimp only
    step as ⟨amt, ea⟩
    rw [eb', epr] at ea
    have hs := U64.checked_sub_bv_spec cr amt
    cases hx : U64.checked_sub cr amt with
    | none =>
      rw [hx] at hs
      have np : Spec.pays C s K p.val count.val = false := by simp [Spec.pays, ← ea, ← ecr']; exact hs
      have hrep := h1.to (t := Spec.charge C s K p.val count.val) (by simp [Spec.charge, np])
      dsimp only
      split
      next c =>
        have : pr.val ≠ 0 := fun z => by rw [← epr, z] at ea; dsimp only at hs; omega
        step as ⟨m, em'⟩
        exact ⟨by simp [Spec.sends, es, np, e4, c, ← epr, ← em'], hrep⟩
      next c => exact (spec_ok _).2 ⟨by simp [Spec.sends, es, np, e4, c], hrep⟩
    | some rest =>
      rw [hx] at hs
      have yp : Spec.pays C s K p.val count.val = true := by simp [Spec.pays, ← ea, ← ecr']; exact hs.1
      simp only [uidx_mut_eq _ _ (hq2 _ _), bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨by simp [Spec.sends, es, yp], (wrote rest _ amt.val (by rw [← ecr']; exact hs.2.1) (by simp)).to ?_⟩
      simp [Spec.charge, es, yp, ea]

end Refine.ChainRelay
