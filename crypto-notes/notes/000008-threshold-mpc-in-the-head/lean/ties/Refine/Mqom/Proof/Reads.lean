import Refine.Mqom.Proof.Public
/-! Stored bytes of any content -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params}

namespace Sponge

theorem holds (a : State) : Holds a fun n => a.val[n / 64]!.bv.getLsbD (n % 64) := fun j _ i hi => by
  simp only [show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega]

theorem add_ok (s : hash.Sponge) (k : Usize) (hk : k.val < 200) (b : U8) : s.add k b ⦃ r => r.position = s.position ⦄ :=
  spec_mono (add_spec s (holds _) k hk b) fun _ h => h.1

theorem absorb_ok {s : hash.Sponge} (h : s.position.val < 168) (d : Slice U8) :
    s.absorb d ⦃ r => r.position.val < 168 ⦄ := by
  unfold hash.Sponge.absorb hash.Sponge.absorb_loop
  refine index_loop _ (fun _ (s : hash.Sponge) => s.position.val < 168) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' s hi e h
    simp only [hash.Sponge.absorb_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step with add_ok as ⟨t, ht⟩
    step as ⟨q, hq⟩
    split <;> rename_i c <;> rw [UScalar.eq_equiv, hq, ht, show hash.RATE.val = 168 by simp [hash.RATE]] at c
    · step with keccak_spec (holds _) as ⟨a, _⟩
      exact ⟨_, rfl, by simp⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [hq, ht]; omega⟩
  · intro it it' s e h
    simp only [hash.Sponge.absorb_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem finish_ok {s : hash.Sponge} (h : s.position.val < 168) (d : Slice U8) : s.finish d ⦃ _ => True ⦄ := by
  unfold hash.Sponge.finish hash.Sponge.Insts.CoreCloneClone.clone
  have : hash.RATE.val = 168 := by simp [hash.RATE]
  simp only [Std.lift, bind_tc_ok, bind_assoc_eq]
  step as ⟨a, ha⟩
  subst ha
  step with absorb_ok h as ⟨s1, h1⟩
  step with add_ok as ⟨s2, _⟩
  step as ⟨c, hc⟩
  step with add_ok as ⟨s3, _⟩
  step with keccak_spec (holds _) as ⟨a, _⟩
  step with to_bytes_spec as ⟨v, hv, _⟩
  exact spec_mono (array_spec _ _ _ (by simp [deref_val, hv])) fun _ _ => trivial

end Sponge

theorem signature_id_ok {s : hash.Prefix} (h1 : s.answers.position.val < 168) (h2 : s.identifier.position.val < 168)
    (hidden μ) : s.signature_id hidden μ ⦃ _ => True ⦄ := by
  have := usize_big
  unfold hash.Prefix.signature_id
  rw [hidden_eq]
  simp only [Std.lift, bind_tc_ok, xof_eq]
  step
  step with append_spec as ⟨b, hb, _⟩
  · simp [alloc.vec.Vec.with_capacity]; omega
  step with Sponge.finish_ok h1
  step with Sponge.finish_ok h2
  simp [tf_core.shake.Shake.absorb, tf_core.shake.Shake.finish, tf_core.shake.Xof.bytes]

theorem prefix_from_bytes_ok (h : Set P p) (a : Std.Array U8 400#usize) :
    hash.Prefix.from_bytes p a ⦃ s => ∀ hidden μ, ∃ id, s.signature_id hidden μ = ok id ⦄ := by
  have := h.sizes
  have := h.tau
  have := usize_big
  unfold hash.Prefix.from_bytes
  rw [hidden_eq, show keys.PublicKey.BYTES = 64#usize by simp [keys.PublicKey.BYTES]]
  step as ⟨x, hx, _⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step with Sponge.from_bytes_spec as ⟨s1, a1, _⟩
  step as ⟨y, hy, _⟩
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  step with Sponge.from_bytes_spec as ⟨s2, b1, _⟩
  intro hidden μ
  exact (spec_imp_exists (signature_id_ok (s := ⟨s1, s2⟩) (show s1.position.val < _ by omega)
    (show s2.position.val < _ by omega) hidden μ)).imp fun _ h => h.1

theorem encode_ok {s : presignature.Public} (h : Set P s.params) (l1 : s.commitment_sums.val.length = P.tau)
    (l2 : s.corrections.val.length = P.tau) (l3 : s.alpha1.val.length = P.tau - 2) (hidden : Std.Array K 4#usize)
    {c : challenge.Challenge} {i : Indices P} (hi : c.hidden.val.map (·.val) = i.toList.map (·.toNat))
    {y : Slice K} (hy : y.val.length = P.tau * P.ell) : s.encode hidden c y ⦃ _ => True ⦄ := by
  have hz := h.sizes
  have hτ := h.tau
  have hd := h.depth
  have := usize_big
  have b0 : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  have l4 : c.hidden.val.length = P.tau := by simpa using congrArg List.length hi
  unfold presignature.Public.encode presignature.Public.encode_loop
  rw [hidden_eq]
  step as ⟨n, hn⟩
  rw [hτ, hd] at hn
  step
  step with signature_bytes_spec h as ⟨m, hm⟩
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
  refine index_loop _ (fun k (b : alloc.vec.Vec U8) => b.val.length ≤ 52 + 240 * k) _ _ _ _ (by simp)
    (by simp [hb3, hb2, hb1, hs1, hs2]) ?_ ?_
  · intro e it it' b he hn hbl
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
    step with expand_except_spec (D := fun _ c => c) h s.salt he' hlt as ⟨seeds, s4, hs4, hseeds⟩
    · simpa [core.slice.Slice.reverse] using hpl
    step with commit_spec (P := P) (D := fun _ c => c) as ⟨cm, hcm⟩
    have hcl : cm.val.length = 2 ^ P.ell := by simpa [hseeds, length_toList] using congrArg List.length hcm
    have hl4 : s4.val.length = P.ell := by simp [hs4]
    clear hs4 hseeds hcm
    step as ⟨sm, hsm⟩
    step as ⟨_, back, _, hback⟩
    refine spec_bind (Pₘ := fun r => ∃ α, r = (⟨s4⟩, back sm, α)) ?_ ?_
    · split
      · step
      · have : ¬e.val + 2 < P.tau := by scalar_tac
        step*
    rintro _ ⟨α, rfl⟩
    simp only [uncurry_apply_pair]
    step with append_spec as ⟨c1, _, k1⟩
    · rw [deref_val]; show _ + 16 * s4.val.length ≤ _; omega
    rw [deref_val] at k1
    change _ = _ + 16 * s4.val.length at k1
    step with sum_spec as ⟨a1, _⟩
    step with append_spec as ⟨c2, _, k2⟩
    · simp; omega
    step as ⟨g, hg⟩
    step with append_spec as ⟨c3, _, k3⟩
    exact ⟨_, rfl, by simp at k2 k3; omega⟩
  · intro it it' b hn _
    simp [presignature.Public.encode_loop.body, hn]

theorem readsPublic' : ReadsPublic := by
  intro P p b h
  refine spec_imp_exists ?_
  have hz := h.sizes
  have hτ := h.tau
  have := usize_big
  have size : presignature.Public.bytes p ⦃ n => n.val = 16 * (4 * P.tau - 1) + 400 ⦄ := by
    unfold presignature.Public.bytes
    simp only [hidden_eq, hash.Prefix.BYTES]
    step*
  unfold presignature.Public.from_bytes
  step with size as ⟨n, hn⟩
  by_cases hb : b.val.length = 16 * (4 * P.tau - 1) + 400
  case neg => rw [ite_eq_left (by simp; scalar_tac)]; simp [hb]
  rw [ite_eq_right (by simp; scalar_tac)]
  simp only [hash.Prefix.BYTES]
  step as ⟨len, hlen⟩
  step as ⟨s1, _, hs1⟩
  step with parse_blocks_spec as ⟨body, hbody⟩
  have lb : body.val.length = 4 * P.tau - 1 := by simp [hbody]; scalar_tac
  step as ⟨g, _⟩
  step as ⟨s2, hs2⟩
  step with pairs_spec as ⟨pr, hpr⟩
  · simp [hs2, lb]; omega
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨s3, _, hs3⟩
  step as ⟨v1, hv1⟩
  · exact fun _ _ => rfl
  step as ⟨i7, h7⟩
  step as ⟨s4, _, hs4⟩
  step as ⟨v2, hv2⟩
  · exact fun _ _ => rfl
  step with array_spec as ⟨pa, _⟩
  step with prefix_from_bytes_ok h as ⟨q, hq⟩
  subst hv1 hv2
  refine ⟨by simp [hb], ?_⟩
  rintro _ ⟨rfl⟩
  refine ⟨hq, fun hidden id c ch y hc hy => (spec_imp_exists (encode_ok (P := P) h ?_ ?_ ?_ hidden hc.2.2 hy)).imp fun _ h => h.1⟩
  · simpa [hτ] using congrArg List.length hpr
  · show v1.slice.length = _; omega
  · exact hs4.trans (show body.val.length - _ = _ by omega)

theorem readsPrefix' : ReadsPrefix := fun _ _ b h => spec_imp_exists (prefix_from_bytes_ok h b)

end Refine.Mqom
