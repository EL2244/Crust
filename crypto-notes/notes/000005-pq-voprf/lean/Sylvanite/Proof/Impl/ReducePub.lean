import Sylvanite.Proof.Impl.ReducePubBlocks
import Sylvanite.Proof.Impl.ReducePubTry
import Sylvanite.Proof.Impl.ReduceSimLink
/-! publish.rs: a public key with a simulated proof. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Reduce
open Cost Hash Nizk Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {cx : params_ctx.Ctx} {wf : Ctx.WF cx C} {h : C.Fits}
  {f : ProofFits c k}

omit [Hashing 𝒪] in
/-- The key id does not depend on the entries that are set. -/
theorem val_kid_setAll (pk π) (Lg : Log (C.full c k).pk.Q (C.full c k).pk.R) (ρ r) :
    ((C.seeded c k).lift (Suite.hash (.kid pk π))).val (Hs h (proofBytes h f)
      (setAll (bridge h (proofBytes h f)) (Lg.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++
        [⟨.inl (.expA ρ), r⟩]) 𝒪)) =
    ((C.seeded c k).lift (Suite.hash (.kid pk π))).val (Hs h (proofBytes h f) 𝒪) := by
  set β := bridge h (proofBytes h f)
  set O := setAll β (Lg.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++ [⟨.inl (.expA ρ), r⟩]) 𝒪
  have e : ∀ x, Hs h (proofBytes h f) O (.inr x) = Hs h (proofBytes h f) 𝒪 (.inr x) := fun x => by
    unfold Hs Bridge.typedFn
    congr 2; funext i
    exact setAll_ne β _ fun e _ j hj => by cases β.enc_inj hj
  rw [Seeding.val_lift, Seeding.val_lift]
  refine congrArg some ?_
  show Hs h (proofBytes h f) O (.inr (.kid0 (Hs h (proofBytes h f) O (.inr (.kid1 pk)))
    (Hs h (proofBytes h f) O (.inr (.kid2 π))))) = _
  rw [e, e, e]; rfl

omit [Hashing 𝒪] in
theorem val_two {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) {α β} (ρ) (p : Comp S.pk.Q S.pk.R α)
    (g : S.H.RA → α → β) {r} (hr : p.val (fun q => H (.inl (.inr (.inr q)))) = some r) :
    (Z.lift (do
      let raw ← Suite.hash (S := S) (.expA ρ)
      let r ← Suite.liftPk p
      pure (g raw r))).val H = some (g (H (.inl (.inl (.expA ρ)))) r) := by
  rw [Seeding.val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some, Comp.val_bind,
    Suite.val_liftPk]
  exact congrArg (Option.bind · _) hr

theorem publishOk (L : Link wf h f) (ha : PkAgrees cx.s suites.COS_T k) (ok : PkLinkOk C k) :
    PublishOk L := by
  have hs : SimulateOk wf h f := simulateOk wf h f ha ok
  intro st k₀ k₁ M mat cs b c0 c1 c2 c3 c4 hst b1 b2 lc hl
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨l0, l1, l2, l3, l4⟩ := hl
  have eJ := ha.pk.2.2.2.2.2.2.2.1
  have um := usize_max_ge
  obtain ⟨p, ep, hp, -⟩ := WP.spec_imp_exists (params_pk_spec wf.rg.zq ha)
  set pk : PubKey C.hashes := ⟨digestOf (wordsV c0.val) 0, mat⟩ with hpk
  obtain ⟨z, hz⟩ : ∃ z, z = onList (gaussZ P.q (k.J + 0) (cs.val.map (·.val)) b.val) (wordsV c1.val) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = onList (modS P.q k.nCoins) (wordsV c2.val) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = fun ij : Fin P.n × Fin P.n =>
    replStrm C (M ij.1 ij.2) (C.strm 𝒪 0x10 pk.seed (ij.1 * P.n + ij.2)) := ⟨_, rfl⟩
  have val : ∀ r, (C.simProg c k pk M z (k.coinsOf v) (digestOf (wordsV c3.val))
      (digestOf (wordsV c4.val))).val ((proofBytes h f).pk.typedFn hashFn) = some r →
      ((C.seeded c k).lift (C.publish c k (gaussZ P.q (k.J + 0) (cs.val.map (·.val)) b.val) M mat
        [wordsV c0.val, wordsV c1.val, wordsV c2.val, wordsV c3.val, wordsV c4.val])).val L.env.H =
      some (r.1.map fun π => (pk, π, r.2.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++
        [⟨.inl (.expA pk.seed), R⟩])) := fun r hr => by
    rw [publish_eq]
    subst hz hv hR
    exact val_two (Z := C.seeded c k) L.env.H _ _ _ hr
  suffices publish.publish cx st cs b c0 c1 c2 c3 c4 ⦃ o => ∃ r,
      (C.simProg c k pk M z (k.coinsOf v) (digestOf (wordsV c3.val))
        (digestOf (wordsV c4.val))).val ((proofBytes h f).pk.typedFn hashFn) = some r ∧
      match o, r.1 with
      | none, none => True
      | some x, some π => Published L M mat x (pk, π,
          r.2.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++ [⟨.inl (.expA pk.seed), R⟩])
      | _, _ => False ⦄ by
    obtain ⟨o, eo, ⟨r1, r2⟩, hr, ho⟩ := WP.spec_imp_exists this
    refine ⟨_, val _ hr, ?_⟩
    rw [eo, WP.spec_ok]
    cases o <;> cases r1 <;> exact ho
  clear val
  unfold publish.publish
  simp only [bind_tc_ok, ep]
  step with digest_at_of c0 l0.ge as ⟨rho, hrho⟩
  step with key_clone_spec as ⟨vb, evb⟩
  step with key_clone_spec as ⟨vu, evu⟩
  step with key_clone_spec as ⟨vv, evv⟩
  obtain rfl : vb = st.b := evb
  obtain rfl : vu = st.u := evu
  obtain rfl : vv = st.v := evv
  have hb : L.env.BodyRep ⟨rho, st.b, st.u, st.v⟩ pk := ⟨hrho, hst.b, hst.u, hst.v⟩
  have pb : wire.put_body cx _ ⦃ o => wordsV o.val = C.bodyWords pk ⦄ := put_body_spec L.env _ hb
  step with pb as ⟨w, hw⟩
  refine key_h0_spec wf w.deref _ _ pk (by rw [deref_val]; exact hw) fun h0 e0 => ?_
  step with gauss_spec cs c1 b cx.s.pk.jg b1 b2 lc (by rw [eJ, l1]) as ⟨g, g1, g2, g3⟩
  step with vfrom_i64_spec wf.rg.zq as ⟨y, y1, y2, y3⟩
  simp only [Slice.length, deref_val, alloc.vec.Vec.length] at y1 y3
  have hy : IsVec P.q k.J y.deref.val (ext0 z) := by
    rw [deref_val]
    refine ⟨by omega, y2, fun i hi => ?_⟩
    rw [y3 i (by omega), ext0, dif_pos (show i < k.J + 0 from hi), hz, onList, gaussZ, Sampler.run_bind]
    show _ = (((List.getD _ i 0 : ℤ)) : ZMod P.q)
    rw [Nat.add_zero, ← eJ, ← g1]
    simp [show i < g.val.length by omega]
  step with z_shift_spec wf.rg.zq p.guard.zb y.deref hp.guard.zb.1 hp.guard.zb.2 hy as ⟨u, hu⟩
  rw [hp.lay.guard.2.2.1] at hu
  step with coins_b_spec hp as ⟨n, hn, _⟩
  have eq := wf.rg.zq.q_eq
  have q0 : 0 < cx.rg.zq.q.val := by have := wf.rg.zq.gt; omega
  step with uniform_spec cx.rg.zq.q n c2 0#usize q0 (by rw [hn, l2]; simp) as ⟨co, c1', c2', c3'⟩
  have hco : IsVec P.q k.nCoins co.deref.val (ext0 v) := by
    rw [deref_val]
    rw [eq, hn] at *
    refine ⟨c1', c2', fun i hi => ?_⟩
    rw [c3' i hi, ext0, dif_pos hi, hv, onList, run_modS]
    exact congrArg (modAt P.q · i)
      (show tape c2.val 0 = fun i => (wordsV c2.val).getD i 0 from funext fun n => by simp [tape])
  step with leaves_spec hp as ⟨i5, h5, _⟩
  clear hz hv g1
  step with key_umul 2#usize i5 (2 * i5.val) rfl (by omega) as ⟨i6, h6⟩
  step with digests_spec i6 c3 (by rw [h6, h5]; exact l3.ge) as ⟨tr, htr⟩
  have hR' : ∀ ij : Fin P.n × Fin P.n, replStrm C (M ij.1 ij.2)
      (C.strm 𝒪 0x10 (digestV rho) (ij.1 * P.n + ij.2)) = R ij := fun ij => by rw [hrho, hR]
  clear hR
  step with resample_spec wf rho st.a.deref (by rw [deref_val]; exact hst.a) R
    hR' as ⟨en, n1, n2, n3, n4⟩
  step with cut_key_spec wf st.a.deref ⟨rho, st.b, st.u, st.v⟩ (K := ⟨mat, M⟩)
    (by rw [deref_val]; exact hst.a) hst.b hst.u hst.v as ⟨ps, hps⟩
  step with digests_spec 4#usize c4 l4.ge as ⟨ch, hch⟩
  obtain ⟨r, hr, hsim⟩ := hs p ps pk M h0 u.deref co.deref tr.deref ch.deref en z v _ _ ep hps e0
    (by rw [deref_val]; exact hu) hco (by rw [deref_val, ← h5, ← h6]; exact htr)
    (by rw [deref_val]; exact hch) (by omega)
  step with hsim as ⟨o, en1, s1, s2, s3⟩
  cases o with
  | none =>
    refine (WP.spec_ok _).2 ⟨r, hr, ?_⟩
    rw [show r.1 = none from Option.map_eq_none_iff.1 s1.symm]; trivial
  | some pf =>
    obtain ⟨π, eπ, hπ⟩ := Option.map_eq_some_iff.1 s1.symm
    obtain ⟨es, t1, t2, t3, t4⟩ := s3 rfl
    have lp := s2 pf rfl
    have hbl := bodyLen_le wf
    have lw : w.val.length = bodyLen C := by rw [← length_wordsV, hw]; exact length_bodyWords _
    step with header_spec wf as ⟨hd, hh⟩
    have lh : hd.val.length = 2 := by rw [← length_bytesV, hh]; rfl
    have lw' : w.deref.length = bodyLen C := by rw [Slice.length, deref_val, lw]
    have lp' : pf.deref.length ≤ 2 ^ 20 := by rw [Slice.length, deref_val]; exact lp
    step with words_to_bytes_spec' as ⟨p1, hp1⟩
    have lp1 : p1.val.length = 2 + 8 * bodyLen C := by
      rw [← length_bytesV, hp1, List.length_append, key_length_bytes, length_wordsV, deref_val, lw,
        length_bytesV, lh]
    step with words_to_bytes_spec' as ⟨p2, hp2⟩
    have lp2 : p2.val.length = 2 + 8 * bodyLen C + 8 * pf.val.length := by
      rw [← length_bytesV, hp2, List.length_append, key_length_bytes, length_wordsV, deref_val,
        length_bytesV, lp1]
    step with proof_digest_spec wf as ⟨dp, hdp⟩
    step with key_id_spec wf as ⟨kid, hk⟩
    step with key_clone_spec as ⟨va, eva⟩
    obtain rfl : va = st.a := eva
    have xk : keygen.expand_key cx kid st.a _ ⦃ r => L.env.KeyRep r ⟨digestV kid, ⟨mat, M⟩⟩ ⦄ :=
      expand_key_spec L.env kid st.a _ hst.a hb
    step with xk as ⟨key, hkey⟩
    rw [deref_val] at hp1 hp2 hdp hk
    rw [hw] at hp1 hk
    have hπ' : wordsV pf.val = (C.pkCodec k).words π := hπ.symm
    rw [hπ'] at hp2 hdp
    refine ⟨r, hr, ?_⟩
    rw [eπ]
    have ek : digestV key.kid = digestV kid := hkey.kid
    refine ⟨rfl, ?_, ?_, ?_, ek ▸ hkey, ?_, ?_, ?_⟩
    · rw [hp2, hp1, hh]; simp [Consts.encPk, bytes, hpk]
    · show putAll (en1.val.map entV) 𝒪 = _
      rw [hrho] at n3 n4
      rw [t1, List.map_append, putAll_append, putAll_expA h f (O := 𝒪) (es := en.val.map entV) (ρ := pk.seed) (r := R) n3 n4,
       
        setAll, List.foldr_append]
      refine setAll_pk h f (O₁ := setFn (bridge h (proofBytes h f)) ⟨.inl (.expA pk.seed), R⟩ 𝒪)
        (fun b hb => setFn_ne _ _ _ fun i e => ?_) t4
      have := kindOf_hEnc (w := (proofBytes h f).w) (proofs C.hashes c k) h ⟨.expA pk.seed, i⟩
      rw [show C.hEnc (proofs C.hashes c k) (proofBytes h f).w ⟨.expA pk.seed, i⟩ = b from e] at this
      simp at this; omega
    · refine (val_kid_setAll ..).trans ?_
      rw [Seeding.val_lift, ek, hk, hdp]
      refine congrArg some ((L.env.kid_eq pk π).trans ?_)
      have : L.env.nz.encPk π = (C.pkCodec k).words π := congrFun L.encPk π
      rw [← this]; rfl
    · show en1.val.length ≤ _
      rw [t1, List.length_append]; omega
    · intro e he
      exact (List.mem_append.1 (t1 ▸ he)).elim (n2 e) (t3 e)
    · show p2.val.length ≤ _
      have : pf.val.length ≤ 2 ^ 20 := lp
      omega

end Sylvanite.Impl.Reduce
