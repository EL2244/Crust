import Refine.Nilas.Proof.Coordinator
import Refine.Nilas.Proof.Open
import Refine.Nilas.Proof.Offer
/-! # The coordinator's tests of single replies -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

theorem arrivals (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Arrivals O set P L := by
  intro X grp j v hX hG
  have big := usize_big
  have hsmall := hG.small
  refine ⟨fun x o ho => ?_, fun x k hk => ⟨fun y s hs => ?_, ?_, fun y a hA => ?_⟩⟩
  · have same := ho.same hG
    obtain ⟨oT, -, od, -, oS, -, -, -, hd, -⟩ := ho
    have lS : x.signers.val.length = P.T := by rw [← nats_length, oS, oT]
    have ld := hd.1
    unfold coordinator.Opening.accepts
    rw [same, bind_tc_ok, if_neg Bool.false_ne_true]
    dsimp only
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hj : j.val < P.T := by scalar_tac
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hop : v.val.length = 48 := by scalar_tac
    step as ⟨s, hs⟩
    apply spec_bind (index_signer _ j (by omega))
    intro p hp
    apply spec_bind (pad_mod_q_spec hX s grp.list.hash p v (by omega))
    rintro ⟨d, w⟩ ⟨hd', -⟩
    step as ⟨i, hi⟩
    refine spec_mono (digest_at_spec _ i d (by rw [deref_val]; omega)) fun b hb => ?_
    rw [hb, deref_val, hi, hd.at (by omega), hd', hs, to_slice_val, share_label, hp, oS, hG.hash, ← ofFn_fixed 48 v.val hop,
      ← ans_share O set P.b]
    simp [hj, hop]
  · have same := hk.same hG
    obtain ⟨kT, -, -, kS, -, -, kk, -⟩ := hk
    obtain ⟨sT, -, -, hd, -⟩ := hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, gb, -, ⟨w1, w2, -⟩, -⟩ := hG
    have lS : x.signers.val.length = P.T := by rw [← nats_length, kS, kT]
    have ld := hd.1
    unfold coordinator.Session.accepts
    by_cases c : y.kid = x.kid
    swap
    · simp [array_ne, c]
    simp only [same, array_ne, c, ne_eq, not_true, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, true_and]
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hj : j.val < P.T := by scalar_tac
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hop : v.val.length = 48 := by scalar_tac
    step as ⟨l, hl⟩
    apply spec_bind (index_signer _ j (by omega))
    intro p hp
    apply spec_bind (pad_bits_spec vectors hX l x.kid p v _ (by omega) w1 (by omega))
    rintro ⟨d, w⟩ ⟨hd', -⟩
    step as ⟨i, hi⟩
    refine spec_mono (digest_at_spec _ i d (by rw [deref_val]; omega)) fun b hb => ?_
    rw [hb, deref_val, hi, hd.at (by omega), hd', hl, to_slice_val, nonce_label, hp, kS, ← ofFn_array 64 x.kid rfl, kk,
      ← ofFn_fixed 48 v.val hop]
    simp [hj, hop, ans]
  · have hh := hG.hash
    have hL := hG.listHolds
    have same := hk.same hG
    obtain ⟨kT, kR, -, kS, kτ, kn, -, -, -, -, kpk, -⟩ := hk
    have hS : x.signers.val.length = P.T := by rw [← nats_length, kS, kT]
    have lpk : x.pk.val.length = 1952 := by rw [← bytes_length, kpk, encode_length]
    have hnote : x.terms.note.val.length ≤ 255 := by rw [← kτ] at kn; simpa [terms] using kn
    unfold coordinator.Key.accepts_vouch
    rw [same, bind_tc_ok, if_neg Bool.false_ne_true]
    dsimp only
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hj : j.val < P.T := by scalar_tac
    apply spec_bind (statement_spec grp.list _ _ x.terms (by simp only [deref_val]; omega))
    intro st hv
    have ev : bytes st.val = (⟨ans O set P.b (.list L), k.S, PK.of (aOf O) k.t, k.terms⟩ : Nilas.Vouch).bytes := by
      rw [hv, deref_val, deref_val, hh, kpk, kτ, ← byteList_of_nats, ← nats_length x.signers.val, kS]
      rfl
    simp only [lift, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨one, h1, l1⟩
    apply spec_bind (false_vouch_spec hX _ grp.list _ _ _ hL)
    intro r hr
    have l1' : one.val.length = 1 := by simpa [hi] using l1
    have e1 : (nats one.val)[0]! = k.S[j.val]! := by
      rw [h1, hi, ← kS]; simp [nats, List.slice, show j.val < x.signers.val.length by omega]
    obtain ⟨r1, r2⟩ := kR.2 _ (List.getElem_mem (show j.val < k.S.length by omega))
    rw [← getElem!_pos k.S j.val (by omega)] at r1 r2
    simp only [deref_val, to_slice_val, l1', mul_one] at hr
    refine (spec_ok _).2 ?_
    show r.isNone = true ↔ _ ∧ v.val.length = sigLen set ∧ _
    by_cases c : v.val.length = sigLen set
    · have t : ((bytes v.val).drop (sigLen set * 0)).take (sigLen set) = bytes v.val := by simp [← c]
      have f : vouchFails O set L suite.VOUCH.val one.val st.val v.val 0 = !O.verify set (L.keys.getD (k.S[j.val]! - 1) [])
          (Nilas.formatted Nilas.vouchContext (bytes st.val)) (bytes v.val) := by
        rw [vouchFails, e1, if_pos ⟨r1, r2⟩, vouch_label, t]; simp
      rw [if_neg (by omega), List.range_one, List.find?_singleton, f] at hr
      rw [← ev, and_iff_right hj, and_iff_right c]
      generalize O.verify set _ _ (bytes v.val) = ok' at hr ⊢
      cases r <;> cases ok' <;> simp at hr ⊢
    · rw [if_pos (.inr c)] at hr
      cases r <;> simp_all
  · have same := hk.same hG
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, gb, -, ⟨w1, w2, z1, z2, -⟩, -, gm, -⟩ := hG
    obtain ⟨kT, -, ks, kS, -, -, -, kl, kv, -⟩ := hk
    obtain ⟨aT, sT, ac, ol, ov, sv, -, -, -, -, cw, cv⟩ := hA
    have sg : signs y.challenge.c = a.c := by rw [ac] at cv ⊢; exact signs_ball cv
    have light : ∑ i, (signs y.challenge.c i).natAbs ≤ 49 := by rw [sg, ac]; exact Ladder.sum_natAbs_sampleInBall _
    have nS : x.signers.val.length = P.T := by rw [← nats_length, kS, kT]
    unfold coordinator.Key.accepts_response
    by_cases c : y.kid = x.kid
    swap
    · simp [array_ne, c]
    simp only [same, array_ne, c, ne_eq, not_true, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, true_and]
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hj : j.val < P.T := by scalar_tac
    apply spec_bind (vectors.2.2.2.2.2.2.2.1 suite.L _ z1 (by rw [L_val]; simp; omega))
    intro n hn
    rw [L_val] at hn
    split
    · exact (spec_ok _).2 ⟨by simp, fun h => by scalar_tac⟩
    have hl : v.val.length = 160 * grp.row.z_bits.val := by scalar_tac
    step with summed_response_spec v _ z1 z2 hl.ge as ⟨z, zs1, zs2⟩
    step as ⟨o, eo⟩
    have ho := ov j.val (by omega)
    rw [getElem!_pos y.opened.val _ (by omega), ← eo] at ho
    step with dec_vector_spec o _ w2 (gb ▸ ho.1) as ⟨w, hw1, hw2⟩
    step as ⟨g, eg⟩
    have hg := sv j.val (by omega)
    rw [getElem!_pos y.spins.val _ (by omega), ← eg] at hg
    step as ⟨t, et⟩
    have ht := kv j.val (by omega)
    rw [getElem!_pos x.shares.val _ (by omega), ← et] at ht
    step with gap_spec _ _ w t g _ a.c z gm hw1 ht.1 hg.1 cw (cast_ball cv) (zs1.wider (by decide)) as ⟨d, ed⟩
    have small : Small (2 ^ 22) 6 d.val := fun i hi => by
      have := congrFun ed ⟨i, hi⟩
      rw [intVec, Nilas.gap, centred] at this
      rw [this]
      exact (ZMod.natAbs_valMinAbs_le _).trans_lt (by decide)
    refine spec_mono (plausible_spec grp.row _ z d light (zs1.wider (by decide)) small) fun b hok => ?_
    have e2 : ShortLived.dec ((a.opened[j.val]?).getD 0) = modQ 6 w.val := by
      rw [hw2, List.getElem?_eq_getElem (by omega), Option.getD_some, ← getElem!_pos a.opened _ (by omega), ← ho.2,
        dec_cast gb]
    have e3 : (k.shares[j.val]?).getD 0 = modQ 6 t.val := by
      rw [ht.2, List.getElem?_eq_getElem (by omega), Option.getD_some, getElem!_pos k.shares _ (by omega)]
    rw [hok, sg, ← zs2, e2, e3, ← hg.2, ed, and_iff_right hj, and_iff_right hl]

theorem names (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Names O set P L := by
  refine ⟨fun x r o h e => ?_, fun x r o h e => ?_, fun x o h => ?_, fun x y h => ?_⟩
  · obtain ⟨o', e', -, ⟨-, -, -, -, -, -, -, hk, -⟩, -⟩ := h
    cases e.symm.trans e'
    unfold party.Opened.kid; rw [spec_ok]; exact hk
  · obtain ⟨o', t, e', -, ⟨-, -, -, -, -, -, -, hk, -⟩, -⟩ := h
    cases e.symm.trans e'
    unfold party.Signer.kid; rw [spec_ok]; exact hk
  · obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := h
    unfold coordinator.Opening.impl.kid; rw [spec_ok]; exact hk
  · obtain ⟨-, -, -, -, -, -, hk, -⟩ := h
    unfold coordinator.Key.impl.kid; rw [spec_ok]; exact hk
end Refine.Nilas
