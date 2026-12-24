import Refine.Mqom.Proof.Hash
import Refine.Mqom.Proof.Tree
import Refine.Mqom.Proof.Opened
/-! The public part of a presignature -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem public_new_spec {k : keys.PublicKey} (h : Set P k.params) {pub : Pub P} {leaves : Slice U8}
    {aux : alloc.vec.Vec K} {com₁ : Slice Digest} {answers : Slice K} {salt : K} (hk : pub.pk = pkOf P k) (hs : pub.salt = salt)
    (hl : bits leaves.val = pub.coms.toList.flatMap (·.toList.flatMap pairBits)) (ha : aux.val = pub.aux.toList)
    (hc : com₁.val.map dig = pub.com₁.toList) (hα : answers.val = pub.alphas.toList.flatMap fun a => [a.1, a.2]) :
    presignature.Public.new k salt leaves aux com₁ answers ⦃ s => PublicOf s pub ⦄ := by
  have hz := h.sizes
  have hτ := h.tau
  have := usize_big
  have hp : 2 ^ P.ell ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have hk' : ∀ t ∈ pub.coms.toList, (t.toList.flatMap pairBits).length = 8 * (32 * 2 ^ P.ell) := fun t _ => by
    rw [length_pairBits, length_toList]; omega
  have hlen : leaves.val.length = 32 * 2 ^ P.ell * P.tau := by
    have := congrArg List.length hl
    rw [length_flatMap' _ _ hk', length_bits, Vector.length_toList, Nat.mul_assoc] at this; omega
  have hal : answers.val.length = 2 * pub.alphas.toList.length := hα ▸ length_unpair _
  unfold presignature.Public.new presignature.Public.new_loop0 presignature.Public.new_loop1
  step with leaves_spec h as ⟨count, hcount⟩
  refine spec_bind (index_loop _ (fun n (r : alloc.vec.Vec (Std.Array K 2#usize)) => r.val.map pair =
    (pub.coms.toList.take n).map fun t => ((t.map (·.1)).sum, (t.map (·.2)).sum)) (fun r => r.val.map pair =
    pub.coms.toList.map fun t => ((t.map (·.1)).sum, (t.map (·.2)).sum)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro e it it' r he hn hr
    have he' : e.val < pub.coms.toList.length := by simp; omega
    have hrl : r.val.length = e.val := by simpa [Nat.min_eq_left (show e.val ≤ P.tau by omega)] using congrArg List.length hr
    have b1 : 32 * 2 ^ P.ell * (e.val + 1) ≤ 32 * 2 ^ P.ell * P.tau := Nat.mul_le_mul_left _ (by omega)
    have b2 : 32 * 2 ^ P.ell * P.tau ≤ 32 * 2 ^ 11 * 17 := Nat.mul_le_mul (by omega) (by omega)
    have b3 : 32 * 2 ^ P.ell * (e.val + 1) = 32 * 2 ^ P.ell * e.val + 32 * 2 ^ P.ell := Nat.mul_succ ..
    simp only [presignature.Public.new_loop0.body, hn, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [hcount] at hi
    step as ⟨i1, hi1⟩
    · rw [hi]; omega
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    · rw [hi, hi2]; omega
    rw [hi] at hi1; rw [hi, hi2] at hi3
    step as ⟨s, hs1, hs2⟩
    have hb : bits s.val = (unpair pub.coms.toList[e.val].toList).flatMap (toBits ·.val) ++ [] := by
      rw [hs1, List.slice, bits_take, bits_drop, hl, hi1, hi3, b3, Nat.add_sub_cancel_left, ← Nat.mul_assoc 8 _ e.val,
        flatMap_slice _ _ hk' he', bits_unpair, List.append_nil]
    have hsl : s.val.length / 16 = (unpair pub.coms.toList[e.val].toList).length := by
      rw [length_unpair, length_toList]; scalar_tac
    step with parse_blocks_spec as ⟨t, ht⟩
    rw [hsl, hb, tab_blockAt] at ht
    step with pairs_spec as ⟨v, hv⟩
    · rw [deref_val, ht, length_unpair, length_toList]; omega
    rw [deref_val, ht, hcount, ← length_toList pub.coms.toList[e.val], ← List.append_nil (unpair _), tab_unpair] at hv
    step with sum_spec as ⟨a, ha⟩
    step as ⟨r1, hr1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr1, List.take_succ_eq_append_getElem he', List.map_append, List.map_append, hr, List.map_singleton, ha,
      deref_val, hv, List.map_singleton, ← sum_toList, ← sum_toList, toList_map, toList_map]
  · intro it it' r hn hr
    simp only [presignature.Public.new_loop0.body, hn, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hr, List.take_of_length_le (by simp; omega)]⟩
  intro sums hsums
  step as ⟨n, hn⟩
  have hn' : n.val = pub.alphas.toList.length := by scalar_tac
  refine spec_bind (index_loop _ (fun j (r : alloc.vec.Vec K) => r.val = tab j fun e => answers.val.getD (2 * e + 1) 0)
    (fun r => r.val = pub.alphas.toList.map (·.2)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro e it it' r he hn hr
    have hrl : r.val.length = e.val := by simp [hr]
    simp only [presignature.Public.new_loop1.body, hn, bind_tc_ok]
    step*
    exact ⟨_, rfl, by simp [alpha11_post, hr, g_post, i1_post, i_post, tab_succ, show 2 * e.val + 1 < answers.val.length by omega]⟩
  · intro it it' r hn hr
    simp only [presignature.Public.new_loop1.body, hn, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    conv => rhs; rw [← tab_unpair pub.alphas.toList []]
    rw [hr, hn', hα]; simp [tab, unpair]
  intro α hα'
  step with prefix_new_spec h hk hc hα as ⟨pre, hpre⟩
  exact ⟨h, hs.symm, hsums, ha, hα', hpre⟩

theorem public_bytes_spec {s : presignature.Public} {pub : Pub P} (h : PublicOf s pub) :
    s.to_bytes ⦃ b => presignature.Public.from_bytes s.params b.deref = ok (some s) ⦄ := by
  have hz := h.params.sizes
  have hτ := h.params.tau
  have := usize_big
  have l1 : s.commitment_sums.val.length = P.tau := by simpa using congrArg List.length h.sums
  have l2 : s.corrections.val.length = P.tau := by simp [h.corrections]
  have l3 : s.alpha1.val.length = P.tau - 2 := by simp [h.alpha1]
  have size : presignature.Public.bytes s.params ⦃ n => n.val = 16 * (4 * P.tau - 1) + 400 ⦄ := by
    unfold presignature.Public.bytes
    simp only [hidden_eq, hash.Prefix.BYTES]
    step*
  unfold presignature.Public.to_bytes
  step with size as ⟨n, hn⟩
  step as ⟨a, ha⟩
  step as ⟨s0, hs0⟩
  step with extend_spec as ⟨b1, hb1⟩
  · simp [hs0, alloc.vec.Vec.with_capacity]; omega
  have k1 : b1.val.length = 16 := by simp [hb1, hs0, alloc.vec.Vec.with_capacity]
  step with append_pairs_spec as ⟨b2, hb2, k2⟩
  · rw [deref_val]; omega
  step with append_spec as ⟨b3, hb3, k3⟩
  · rw [deref_val] at *; omega
  step with append_spec as ⟨b4, hb4, k4⟩
  · rw [deref_val] at *; omega
  step with prefix_bytes_spec h.params h.prefix as ⟨v, hv, hv'⟩
  simp only [deref_val] at *
  refine spec_mono (extend_spec _ _ _ (fun _ _ => rfl) (by rw [deref_val]; omega)) fun b hb => ?_
  rw [deref_val] at hb
  generalize hU : unpair (s.commitment_sums.val.map pair) = U
  have lU : U.length = 2 * P.tau := by rw [← hU, length_unpair, List.length_map, l1]
  have hM : bits b4.val = (s.salt :: (U ++ s.corrections.val ++ s.alpha1.val)).flatMap (toBits ·.val) ++ [] := by
    simp [hb4, hb3, hb2, hb1, hs0, ha, bits_unpair, hU, alloc.vec.Vec.with_capacity]
  have k5 : b4.val.length = 16 * (4 * P.tau - 1) := by omega
  suffices presignature.Public.from_bytes s.params b.deref ⦃ o => o = some s ⦄ by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
  have hbl : b.deref.val.length = 16 * (4 * P.tau - 1) + 400 := by simp [hb]; omega
  unfold presignature.Public.from_bytes
  step with size as ⟨n, hn⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  simp only [hash.Prefix.BYTES]
  step as ⟨len, hlen⟩
  have hlen : len.val = b4.val.length := by scalar_tac
  step as ⟨s1, hs1⟩
  step with parse_blocks_spec as ⟨body, hbody⟩
  rw [show s1.val = b4.val by simp [hs1, hlen, hb, List.slice], hM,
    show b4.val.length / 16 = (s.salt :: (U ++ s.corrections.val ++ s.alpha1.val)).length by simp; omega,
    tab_blockAt] at hbody
  have lb : body.val.length = 4 * P.tau - 1 := by simp [hbody]; omega
  step as ⟨g, hg⟩
  step as ⟨s2, hs2⟩
  step with pairs_spec as ⟨pr, hpr⟩
  · simp [hs2, lb]; omega
  rw [show s2.val = U ++ (s.corrections.val ++ s.alpha1.val) by simp [hs2, hbody], ← hU, hτ, ← l1,
    ← List.length_map pair, tab_unpair] at hpr
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨s3, hs3⟩
  step as ⟨v1, hv1⟩
  · exact fun _ _ => rfl
  step as ⟨i7, h7⟩
  step as ⟨s4, hs4⟩
  step as ⟨v2, hv2⟩
  · exact fun _ _ => rfl
  step with array_spec as ⟨pa, hpa⟩
  rw [hv' pa (by simp [hpa, hlen, hb, hv])]
  have vec {T : Type} {u v : alloc.vec.Vec T} (h : u.val = v.val) : u = v := alloc.vec.Vec.ext _ _ h
  have e1 : pr = s.commitment_sums := vec (List.map_injective_iff.2 (fun _ _ => pair_injective) hpr)
  have e2 : v1 = s.corrections := vec <| by
    show v1.slice.val = _
    rw [← hv1, hs3, hbody, List.slice, show i4.val = U.length + 1 by omega, show i6.val - (U.length + 1) = s.corrections.val.length by omega]
    simp
  have e3 : v2 = s.alpha1 := vec <| by
    show v2.slice.val = _
    rw [← hv2, hs4, hbody, show i7.val = (U ++ s.corrections.val).length + 1 by simp; omega]
    simp
  simp [e1, e2, e3, hg, hbody]

set_option maxHeartbeats 800000 in
/-- `H` says that the commitments of the open leaves are those in `pub`. -/
theorem encode_spec {s : presignature.Public} {pub : Pub P} (h : PublicOf s pub) {a : Vector K 4}
    {hidden : Std.Array K 4#usize} (ha : hidden.val = a.toList) {id c nonce} {i : Indices P}
    (hc : ChallengeOf id (some c) (some (nonce, i) : Option (scheme P).Ch)) {y : Slice K} (hy : y.val.length = P.tau * P.ell)
    (H : ∀ e : Fin P.tau, pub.coms[e] = (ev (fns P D) (leavesWith pub.salt e i[e].toNat
      (ev (fns P D) (openedNodes pub.salt i y.val))[e] ⟨0, pub.coms[e].get i[e].toNat, 0, 0⟩)).map (·.com)) :
    s.encode hidden c y ⦃ b => bits b.val = Signature.bits ⟨dig id, pub.salt, nonce,
      ev (fns P D) (openedNodes pub.salt i y.val), .ofFn fun e => pub.coms[e].get i[e].toNat, pub.aux, slopes pub a⟩ ⦄ := by
  have hz := h.params.sizes
  have hτ := h.params.tau
  have hd := h.params.depth
  have := usize_big
  have hp : 2 ^ P.ell ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have b0 : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨rfl, rfl, hi⟩ := hc
  have l1 : s.commitment_sums.val.length = P.tau := by simpa using congrArg List.length h.sums
  have l2 : s.corrections.val.length = P.tau := by simp [h.corrections]
  have l3 : s.alpha1.val.length = P.tau - 2 := by simp [h.alpha1]
  have l4 : c.hidden.val.length = P.tau := by simpa using congrArg List.length hi
  unfold presignature.Public.encode presignature.Public.encode_loop
  rw [hidden_eq]
  step as ⟨n, hn⟩
  rw [hτ, hd] at hn
  step
  step with signature_bytes_spec h.params as ⟨m, hm⟩
  step as ⟨s0, hs0⟩
  step with extend_spec as ⟨b1, hb1⟩
  · simp [hs0, alloc.vec.Vec.with_capacity]; omega
  step as ⟨a1, ha1⟩
  step as ⟨s1, hs1⟩
  simp only [hs0, alloc.vec.Vec.with_capacity] at hb1
  step with extend_spec as ⟨b2, hb2⟩
  · simp [hb1, hs1]; omega
  step as ⟨a2, ha2⟩
  step as ⟨s2, hs2⟩
  step with extend_spec as ⟨b3, hb3⟩
  · simp [hb1, hb2, hs1, hs2]; omega
  step as ⟨pb, hpb⟩
  generalize hz' : ev (fns P D) (openedNodes pub.salt i y.val) = z at H ⊢
  refine index_loop _ (fun k (b : alloc.vec.Vec U8) => b.val.length ≤ 52 + 240 * k ∧ bits b.val =
    toBits (dig c.id) ++ toBits pub.salt.val ++ toBits c.nonce.bv ++ ((List.finRange P.tau).take k).flatMap fun e =>
      (z[e].toList ++ [(pub.coms[e].get i[e].toNat).1, (pub.coms[e].get i[e].toNat).2, pub.aux[e], (slopes pub a)[e]]).flatMap
        fun u => toBits u.val) _ _ _ _ (by simp) ?_ ?_ ?_
  · have : bits a2.val = toBits c.nonce.bv := by rw [← u32_to_le, ha2]; simp [core.num.U32.to_le_bytes]
    simp [hb3, hb2, hb1, hs1, hs2, ha1, this, toBits_dig, h.salt]
  · rintro e it it' b he hn ⟨hbl, hb⟩
    have he' : e.val < P.tau := by omega
    have b1 : (e.val + 1) * P.ell ≤ P.tau * P.ell := Nat.mul_le_mul_right _ he'
    have b2 : (e.val + 1) * P.ell = e.val * P.ell + P.ell := Nat.succ_mul ..
    simp only [presignature.Public.encode_loop.body, hn, bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [hd] at h2; rw [hd, h3] at h4
    step as ⟨t, ht, htl⟩
    step as ⟨path, hpath⟩
    · exact fun _ _ => rfl
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    subst hpath
    step as ⟨lf, hlf⟩
    have hlf : lf.val = i[e.val].toNat := by
      have := congrArg (·[e.val]?) hi
      simpa [hlf, he', show e.val < c.hidden.val.length by omega] using this
    have hlt : lf.val < 2 ^ P.ell := hlf ▸ BitVec.isLt _
    have hpl : path.slice.val.length = P.ell := by scalar_tac
    step with expand_except_spec (D := D) h.params s.salt he' hlt as ⟨seeds, s4, hs4, hseeds⟩
    · simpa [core.slice.Slice.reverse] using hpl
    have hz (j : Nat) (hj : j < P.ell) : recovered (fns P D) (nodeKey P s.salt e.val) lf.val P.ell
        ((core.slice.Slice.reverse path.slice).val.getD · 0) j = z[e.val].getD j 0 := by
      rw [← hz', ev_openedNodes, h.salt, hlf, recovered_congr (y' := fun h => y.val.getD (e.val * P.ell + (P.ell - 1 - h)) 0)]
      · simp [Vector.getD, hj]
      · intro j hj
        have : (core.slice.Slice.reverse path.slice).val = ((y.val.drop (e.val * P.ell)).take P.ell).reverse := by
          simp [core.slice.Slice.reverse, ht, List.slice, h2, h4, Nat.succ_mul]
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_reverse (by simp; omega)]
        simp [Nat.min_eq_left (show P.ell ≤ y.val.length - e.val * P.ell by omega), List.getElem?_take,
          show P.ell - 1 - j < P.ell by omega, show e.val * P.ell + (P.ell - 1 - j) < y.val.length by omega]
    simp only [ite_true] at hs4 hseeds
    rw [opened_congr _ _ _ hz] at hseeds
    replace hs4 : s4.val = z[e.val].toList := by
      rw [hs4, toList_eq_tab _ 0]; exact List.map_congr_left fun j hj => hz j (List.mem_range.1 hj)
    step with commit_spec (P := P) (D := D) as ⟨cm, hcm⟩
    have hcl : cm.val.length = 2 ^ P.ell := by simpa [hseeds, length_toList] using congrArg List.length hcm
    step as ⟨sm, hsm⟩
    step as ⟨_, back, _, hback⟩
    have hH := congrArg Tree.toList (H ⟨e.val, he'⟩)
    simp only [Fin.getElem_fin] at hH
    rw [map_leavesWith, ← hlf, ← h.salt, toList_opened _ _ _ hlt, ← hseeds, ← deref_val seeds, ← hcm] at hH
    have hsum : pair sm = ((pub.coms[e.val].map (·.1)).sum, (pub.coms[e.val].map (·.2)).sum) := by
      have := congrArg (·[e.val]?) h.sums
      simpa [hsm, he', show e.val < s.commitment_sums.val.length by omega] using this
    refine spec_bind (Pₘ := fun r => r = (⟨s4⟩, back sm, (slopes pub a)[e.val])) ?_ ?_
    · split
      · step as ⟨α, hα⟩
        have : e.val + 2 < P.tau := by scalar_tac
        simp [hα, h.alpha1, slopes, this, Vector.getD, show e.val < P.tau - 2 by omega]
      · have : ¬e.val + 2 < P.tau := by scalar_tac
        step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step as ⟨α, hα⟩
        by_cases hc : e.val + 2 = P.tau
        · simp [hα, ha, slopes, this, hc, show i7.val = 1 by omega]
        · simp [hα, ha, slopes, this, hc, show i7.val = 3 by omega]
    rintro _ rfl
    simp only [uncurry_apply_pair]
    have hl4 : s4.val.length = P.ell := by simp [hs4]
    step with append_spec as ⟨c1, hc1, k1⟩
    · rw [deref_val]; show _ + 16 * s4.val.length ≤ _; omega
    rw [deref_val] at hc1 k1
    change _ = _ ++ s4.val.flatMap _ at hc1
    change _ = _ + 16 * s4.val.length at k1
    step with sum_spec as ⟨a1, hsm1⟩
    step with append_spec as ⟨c2, hc2, k2⟩
    · simp; omega
    step as ⟨g, hg⟩
    step with append_spec as ⟨c3, hc3, k3⟩
    refine ⟨_, rfl, by simp at k2 k3; omega, ?_⟩
    have hpair : pair a1 = pub.coms[e.val].get lf.val := by
      rw [hsm1, deref_val, hback, alloc.vec.Vec.set_val_eq, List.map_set, List.map_set, List.map_set, hsum,
        ← sum_toList, ← sum_toList, toList_map, toList_map, hH, List.map_set, List.map_set,
        sum_set _ (by simp; omega), sum_set _ (by simp; omega)]
    have ha1 : a1.val = [(pair a1).1, (pair a1).2] := by
      rw [pair_eq]; exact List.ext_getElem (by simp) fun j _ hj => by
        match j, hj with
        | 0, _ => rfl
        | 1, _ => rfl
    rw [List.take_succ_eq_append_getElem (by simpa using he'), hc3, hc2, hc1, hb]
    simp [ha1, hpair, hs4, hlf, hg, h.corrections, Array.make]
  · rintro it it' b hn ⟨-, hb⟩
    simp only [presignature.Public.encode_loop.body, hn, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hb, List.take_of_length_le (by simp; omega)]
    simp [Signature.bits]

end Refine.Mqom
