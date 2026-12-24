import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.MovedBase
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Rust.MoulinMajorityFull.Funs.Resharing
open MoulinMajority
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

theorem reshare_gap_loop_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (old new : Slice F)
    (gap : alloc.vec.Vec F) (b : Usize) (hb : b.val ≤ old.val.length ∧ b.val ≤ new.val.length) (hg : gap.val.length = 0)
    (go : ∀ a ∈ old.val, L.good a) (gn : ∀ a ∈ new.val, L.good a) :
    gap_loop I ⟨0#usize, b⟩ old new gap ⦃ r => r.val.length = b.val ∧ (∀ a ∈ r.val, L.good a) ∧
      ∀ i < b.val, valAt L.val r.val i = valAt L.val old.val i - valAt L.val new.val i ⦄ := by
  unfold gap_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec F) => s.val.length = k ∧ (∀ a ∈ s.val, L.good a) ∧
    ∀ i < k, valAt L.val s.val i = valAt L.val old.val i - valAt L.val new.val i) _ _ _ _
    (by simp) ⟨by simpa using hg, fun a ha => by simp [List.length_eq_zero_iff.1 hg] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold gap_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists (L.sub x y (hx ▸ go _ (List.getElem_mem _)) (hy ▸ gn _ (List.getElem_mem _)))
    simp only [et, bind_tc_ok]
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with h | h
      · exact h2 a h
      · rw [List.mem_singleton.1 h]; exact ht1
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, ht2, hx, hy, valAt_getElem _ _ (by omega), valAt_getElem _ new.val (by omega)]
  · intro it it' s e h
    unfold gap_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem reshare_plus_loop_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (masks sums : Slice F)
    (hg0 : alloc.vec.Vec F) (b : Usize) (hb : b.val ≤ masks.val.length ∧ b.val ≤ sums.val.length) (hg : hg0.val.length = 0)
    (gm : ∀ a ∈ masks.val, L.good a) (gs : ∀ a ∈ sums.val, L.good a) :
    plus_loop I ⟨0#usize, b⟩ masks sums hg0 ⦃ r => r.val.length = b.val ∧ (∀ a ∈ r.val, L.good a) ∧
      ∀ i < b.val, valAt L.val r.val i = valAt L.val masks.val i + valAt L.val sums.val i ⦄ := by
  unfold plus_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec F) => s.val.length = k ∧ (∀ a ∈ s.val, L.good a) ∧
    ∀ i < k, valAt L.val s.val i = valAt L.val masks.val i + valAt L.val sums.val i) _ _ _ _
    (by simp) ⟨by simpa using hg, fun a ha => by simp [List.length_eq_zero_iff.1 hg] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold plus_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists (L.add x y (hx ▸ gm _ (List.getElem_mem _)) (hy ▸ gs _ (List.getElem_mem _)))
    simp only [et, bind_tc_ok]
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with h | h
      · exact h2 a h
      · rw [List.mem_singleton.1 h]; exact ht1
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, ht2]
        rw [hx, hy, valAt_getElem _ _ (by omega), valAt_getElem _ sums.val (by omega)]
  · intro it it' s e h
    unfold plus_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem reshare_given_loop_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (held parts : Slice F) (weight : F)
    (hg0 : alloc.vec.Vec F) (b : Usize) (hb : b.val ≤ held.val.length ∧ b.val ≤ parts.val.length) (hg : hg0.val.length = 0)
    (gw : L.good weight) (gh : ∀ a ∈ held.val, L.good a) (gp : ∀ a ∈ parts.val, L.good a) :
    given_loop I ⟨0#usize, b⟩ held parts weight hg0 ⦃ r => r.val.length = b.val ∧ (∀ a ∈ r.val, L.good a) ∧
      ∀ i < b.val, valAt L.val r.val i = L.val weight * valAt L.val held.val i - valAt L.val parts.val i ⦄ := by
  unfold given_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec F) => s.val.length = k ∧ (∀ a ∈ s.val, L.good a) ∧
    ∀ i < k, valAt L.val s.val i = L.val weight * valAt L.val held.val i - valAt L.val parts.val i) _ _ _ _
    (by simp) ⟨by simpa using hg, fun a ha => by simp [List.length_eq_zero_iff.1 hg] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold given_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain ⟨u, eu, hu1, hu2⟩ := spec_imp_exists (L.mul weight x gw (hx ▸ gh _ (List.getElem_mem _)))
    simp only [eu, bind_tc_ok]
    step as ⟨y, hy⟩
    obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists (L.sub u y hu1 (hy ▸ gp _ (List.getElem_mem _)))
    simp only [et, bind_tc_ok]
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with h | h
      · exact h2 a h
      · rw [List.mem_singleton.1 h]; exact ht1
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, ht2]
        rw [hu2, hx, hy, valAt_getElem _ _ (by omega), valAt_getElem _ parts.val (by omega)]
  · intro it it' s e h
    unfold given_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem reshare_extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem reshare_secret_extend {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (reshare_extend_spec _ hc v s h) fun _ e => by simpa using e) fun _ e => e

@[step] theorem reshare_gap_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (old new : Slice F)
    (go : ∀ a ∈ old.val, L.good a) (gn : ∀ a ∈ new.val, L.good a) :
    resharing.gap I old new ⦃ r => r.val.length = min old.val.length new.val.length ∧ (∀ a ∈ r.val, L.good a) ∧
      ∀ i < min old.val.length new.val.length, valAt L.val r.val i = valAt L.val old.val i - valAt L.val new.val i ⦄ := by
  unfold resharing.gap
  step as ⟨c, hc⟩
  have e : c.val = min old.val.length new.val.length := by
    rw [hc]; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> scalar_tac
  step with reshare_gap_loop_spec L old new (alloc.vec.Vec.with_capacity F c) c ⟨by omega, by omega⟩
    (by simp [alloc.vec.Vec.with_capacity]) go gn as ⟨r, r1, r2, r3⟩
  exact ⟨r1.trans e, r2, fun i hi => r3 i (by omega)⟩

@[step] theorem reshare_plus_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (masks sums : Slice F)
    (gm : ∀ a ∈ masks.val, L.good a) (gs : ∀ a ∈ sums.val, L.good a) :
    plus I masks sums ⦃ r => r.val.length = min masks.val.length sums.val.length ∧ (∀ a ∈ r.val, L.good a) ∧
      ∀ i < min masks.val.length sums.val.length, valAt L.val r.val i = valAt L.val masks.val i + valAt L.val sums.val i ⦄ := by
  unfold plus
  step as ⟨c, hc⟩
  have e : c.val = min masks.val.length sums.val.length := by
    rw [hc]; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> scalar_tac
  simp only [secret.Secret.new, bind_tc_ok]
  step with reshare_plus_loop_spec L masks sums (alloc.vec.Vec.with_capacity F c) c ⟨by omega, by omega⟩
    (by simp [alloc.vec.Vec.with_capacity]) gm gs as ⟨r, r1, r2, r3⟩
  exact ⟨r1.trans e, r2, fun i hi => r3 i (by omega)⟩

@[step] theorem reshare_shifted_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (D : Usize)
    (masks sums : Slice F) (hm : D.val ≤ masks.val.length)
    (gm : ∀ a ∈ masks.val, L.good a) (gs : ∀ a ∈ sums.val, L.good a) :
    shifted I masks sums D ⦃ r => r.val.length = min (masks.val.length - D.val) sums.val.length ∧
      (∀ a ∈ r.val, L.good a) ∧ ∀ i < min (masks.val.length - D.val) sums.val.length,
        valAt L.val r.val i = valAt L.val masks.val i + valAt L.val sums.val i ⦄ := by
  unfold shifted
  step as ⟨n, hn⟩
  step as ⟨s, hs⟩
  have ls : s.val.length = masks.val.length - D.val := by
    rw [hs]
    simp at hn ⊢
    omega
  step with reshare_plus_spec L s sums (fun a ha => gm a (by rw [hs] at ha; exact List.mem_of_mem_take ha)) gs as ⟨r, r1, r2, r3⟩
  refine ⟨by rw [r1, ls], r2, fun i hi => ?_⟩
  rw [r3 i (by rw [ls]; exact hi), valAt_getElem _ _ (by omega), valAt_getElem _ masks.val (by omega)]
  simp [hs]

@[step] theorem reshare_blinded_spec {F : Type} {I : field.Scalar F} (D : Usize)
    (hc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x)
    (share plain : Slice F) (hp : D.val ≤ plain.val.length) (hl : share.val.length + plain.val.length ≤ Usize.max) :
    blinded I share plain D ⦃ r => (show alloc.vec.Vec F from r).val = share.val ++ plain.val.drop D.val ⦄ := by
  unfold blinded
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step with reshare_secret_extend _ hc (alloc.vec.Vec.with_capacity F n) share (by simp [alloc.vec.Vec.with_capacity]) as ⟨v1, hv1⟩
  step with reshare_secret_extend _ hc v1 b (by rw [hv1, hb]; simp [alloc.vec.Vec.with_capacity]; omega) as ⟨v2, hv2⟩
  rw [hv2, hv1, hb]
  try simp [alloc.vec.Vec.with_capacity]

@[step] theorem reshare_given_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {G : Setup} {t : MoulinMajority.Task G} (ok : G.Ok)
    (hn : NewPoints t) (hs : Small t) (link1 : link.Link) (hc : QuorumIs link1.quorum.val t)
    (hp : link1.place.val < (allParties t).length) (held parts : Slice F) (gh : ∀ a ∈ held.val, L.good a)
    (gp : ∀ a ∈ parts.val, L.good a) :
    given I link1 held parts ⦃ r => r.val.length = min held.val.length parts.val.length ∧
      (∀ a ∈ r.val, L.good a) ∧ ∀ i < min held.val.length parts.val.length,
        valAt L.val r.val i = weightOf m t .Old link1.place.val * valAt L.val held.val i - valAt L.val parts.val i ⦄ := by
  unfold given
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_weight_spec L ok hn hc hs .Old link1.place hp as ⟨w, w1, w2⟩
  step as ⟨c, hc'⟩
  have e : c.val = min held.val.length parts.val.length := by
    rw [hc']; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> scalar_tac
  simp only [secret.Secret.new, bind_tc_ok]
  step with reshare_given_loop_spec L held parts w (alloc.vec.Vec.with_capacity F c) c ⟨by omega, by omega⟩
    (by simp [alloc.vec.Vec.with_capacity]) w1 gh gp as ⟨r, r1, r2, r3⟩
  refine ⟨r1.trans e, r2, fun i hi => ?_⟩
  rw [r3 i (by omega), w2]

end Refine.MoulinMajorityFull
