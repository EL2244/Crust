import Sylvanite.Proof.Impl.ReduceExtWit
/-! Extraction from an accepted request. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Consts Client

theorem decProof_head {St Msg Leaf Part : Type} (c : Codec St Msg Leaf Part) (hn : 0 < c.n) {ws π}
    (e : c.decProof ws = some π) (hw : ws = c.encProof π) :
    num(digestWords) ≤ ws.length ∧ rootOf ws = π.rt ∧ (c.decMsg 0 (ws.drop num(digestWords))).map (·.1) = π.msgs[0]? := by
  refine ⟨by rw [hw]; simp [Codec.encProof], ?_, ?_⟩
  · funext i; rw [hw, rootOf, Codec.encProof, List.getD_append _ _ _ _ (by simp)]; fin_cases i <;> rfl
  · unfold Codec.decProof at e
    split_ifs at e
    obtain ⟨⟨ms, r⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have hm : π.msgs = ms := by
      rcases r with _ | ⟨nw, r⟩
      · cases e
      dsimp only at e
      split_ifs at e
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      split_ifs at e
      cases e; rfl
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hn, Codec.decMsgs] at e1
    obtain ⟨o, e2, e3⟩ := Option.bind_eq_some_iff.1 e1
    obtain ⟨o', -, e4⟩ := Option.map_eq_some_iff.1 e3
    rw [e2, hm, ← (Prod.mk.inj e4).1]; rfl

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {β : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] [Fintype (Kx e β)]
  {c : ClientCfg P (Kx e β)} {k : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c k}

theorem witness_core (hg : GatherSpec) (hb : BasisSpec) (wf : Ctx.WF cx C) (ha : ClAgrees cx.s c)
    (s : serve.State) (K : P.FullKey) (Λ : (C.full c k).cl.L) (info req : Slice U8) (u v : Slice U64)
    (tw : phash.Tweak) (st : ClSt C.hashes) (π) {x} (hk : digestV s.key.kid = st.kid)
    (hm : KeyMat C.logN wf.rg.root cx.pa.shape s.key.mx.val (keyM K)) (hix : Ix C c k s.index Λ)
    (hi : bytesV info.val = st.tag.1.1)
    (hr' : bytesV req.val = Params.Ct.enc (P := P) st.ct ++ bytes ((C.clCodec c).words π))
    (htw : bytesV tw.enc.val = Params.encFs st.h) (hx : Vals wf.rg tw.hh.val fun _ : Fin 1 => x)
    (hu : Coefs2 P.q P.N u.val st.ct.u) (hv' : Coefs2 P.q P.N v.val st.ct.v)
    (acc : ((proofs C.hashes c k).cl.verify st K π).val ((proofBytes h f).cl.typedFn hashFn) = some true)
    {w₀ : P.ClWit} (hw₀ : ((C.extractor c k).run Λ st K π).val ((proofBytes h f).cl.typedFn hashFn) = some w₀) :
    serve.witness cx s info tw req u v ⦃ r => ∃ sl, r = some sl ∧
      Fps P.p sl.mu.val w₀.mu ∧ Fps P.p sl.gamma.val (w₀.gamma K st.ct) ⦄ := by
  obtain rfl := Option.some.inj hw₀
  have hz := wf.rg.zq
  obtain ⟨pw, hp, pc⟩ := params_a_of_eq ha hz wf.pa
  have hbits := ha.bits hz
  have hinit := Hs_init_cl h f hashFn st
  have lc : (Params.Ct.enc (P := P) st.ct).length = 8 * ctLen P := (length_bytes _).trans (by rw [length_ctWords])
  have ll := congrArg List.length hr'
  rw [length_bytesV, List.length_append, lc, length_bytes] at ll
  have um : req.val.length ≤ Usize.max := req.property
  have hl : ((C.clCodec c).words π).length < 2 ^ 64 := by
    have : Usize.max < 2 ^ 64 := by rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
    omega
  have ver := (cl_verify_iff h f hashFn st K hl).2 ⟨_, rfl, acc⟩
  have dec : (C.clCodec c).decProof ((C.clCodec c).words π) = some π := by
    have ok := clCodec_ok h f
    rw [Codec.verify] at ver
    split at ver
    · cases ver
    · rename_i π' e; exact e.trans (congrArg some (cl_words_inj h f (ok.words_of_dec e)))
  obtain ⟨h6, hrt, hC⟩ := decProof_head _ (Nat.succ_pos _) dec (((clCodec_ok h f).decProof _ _).1 dec).2
  have hdom := dom_eq wf.num pc.suite pc.sys
  obtain ⟨rfl, rfl⟩ := ha.field_eq pc
  obtain ⟨bits, B, fits, rfl⟩ : ∃ bits B fits, c = cfgOf cx.pa P bits B fits := ⟨_, _, ha.cfg_eq pc⟩
  obtain rfl : cx.rg.zq.bits.val = bits := hbits
  generalize hws : (C.clCodec _).words π = ws at *
  have q2 : P.q % 2 = 1 := by have := hz.ok; unfold QOk at this; omega
  rw [← iop_eq hp K, clCodec, ← hdom] at ver
  have nd := (verifyA_needs pw hz.bits_hi.le q2 rfl rfl ver).2.2.2.2.2.2.2.2.1
  obtain ⟨Γ, hΓ⟩ := Option.isSome_iff_exists.1 nd
  have b1 := pw.decs.rows
  have b2 : cx.pa.decs.d1.val ≤ 2 ^ 14 := by
    have := pw.decs.d1.2; have := pw.decs.lc.2; have := pw.decs.logn
    exact le_trans ‹_ ≤ 2 ^ _› (Nat.pow_le_pow_right (by omega) (by omega))
  have b3 : cx.pa.decs.eta.val * cx.pa.decs.d1.val ≤ 2 ^ 8 * 2 ^ 14 := Nat.mul_le_mul b1.2.2 b2
  have := usize_max_ge
  unfold serve.witness params.HW
  step with ct_words_spec wf as ⟨nw, hnw⟩
  step as ⟨i, hi'⟩
  step as ⟨s1, hs1, ls1⟩
  have e1 : bytesV s1.val = bytes ws := by
    rw [hs1, List.slice, List.take_of_length_le (by simp), bytesV, List.map_drop, ← bytesV, hr', hi', hnw]
    exact List.drop_left' lc
  step with bytes_to_words_spec' as ⟨o, ho0, ho⟩
  obtain ⟨pf, rfl, hpf⟩ := ho _ e1
  have lp : pf.val.length = ws.length := by rw [← hpf, length_wordsV]
  dsimp only
  step as ⟨s2, hs2, ls2⟩
  have e2 : bytesV s2.val = Params.Ct.enc (P := P) st.ct := by
    rw [hs2, bytesV_prefix, hr', hi', hnw]; exact List.take_left' lc
  step with statement_spec wf as ⟨h0, hh0⟩
  step with absorb_root_spec pw.decs h0 pf.deref (by rw [Slice.length, deref_val]; omega) as ⟨a, ha'⟩
  have e3 : digestV a = hRoot (Decs.dom cx.pa.decs) (C.h0Cl hashFn st) (rootOf ws) := by
    rw [ha', hh0, deref_val, hpf, hk, hi, htw, e2]; rfl
  have e4 : (rawChal (Decs.dom cx.pa.decs) B 0 (digestV a)).mat P.q cx.rg.zq.bits.val cx.pa.decs.eta.val
      (TailA.rowIx cx.pa.m.val cx.pa.e.val) = some Γ := by
    have hi2 : C.h0Cl hashFn st = ((codecA (q := P.q) cx.pa C.stCl cx.rg.zq.bits.val).oracle B hashFn).hash
        (.init st) := by rw [codecA, hdom]; exact hinit.symm
    rw [e3, hi2]; exact hΓ
  step with gamma_rows_spec hz pw.decs (TailA.rowIx cx.pa.m.val cx.pa.e.val) pw.nr rfl a as ⟨o1, ho1⟩
  rw [e4] at ho1
  cases ho1 with | some hgm =>
  rename_i gm
  dsimp only
  step as ⟨i2, hi2⟩
  step with unpackM_spec hz i2 pf.deref num(digestWords)#usize (a := cx.pa.decs.eta.val) (b := cx.pa.k.val + cx.pa.decs.ell.val + 1)
    (by rw [hi2, pw.d1]) (by rw [← pw.d1]; omega) (by rw [Slice.length, deref_val]; simpa [lp] using h6) as ⟨o2, ho2⟩
  rw [deref_val, hpf] at ho2
  obtain ⟨⟨Cm, rest⟩, hCm⟩ := Option.isSome_iff_exists.1 (verifyA_needs pw hz.bits_hi.le q2 rfl rfl ver).2.2.2.2.2.2.2.1
  have eC : TailA.getC π.msgs = Cm := by
    have : π.msgs[0]? = some (.c Cm) := by
      rw [← hC]
      simp only [clCodec, TailA.codec, TailA.decMsg, if_true, hCm]; rfl
    rw [TailA.getC, this]
  rw [hCm] at ho2
  cases ho2 with | some hc =>
  rename_i cv
  dsimp only
  step with digest_at_spec pf.deref (by rw [Slice.length, deref_val]; omega) as ⟨rt, hrt'⟩
  have e5 : digestV rt = π.rt := by
    rw [← hrt]; funext j
    have := congrArg (·.getD j 0) hrt'
    rw [deref_val, hpf] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.2, List.getElem?_ofFn, j.2, dif_pos] at this
    exact this.trans List.getD_eq_getElem?_getD.symm
  step with cut_mat cv cx.pa.decs.eta cx.pa.decs.d1 (M := ext2 Cm) (by rw [pw.d1]; exact hc) as ⟨cm, hcm⟩
  rw [pw.d1] at hcm
  step with extract_spec hg hb s.index Λ rt gm.deref cm.deref Γ Cm hz pw rfl rfl rfl pw.d1 (hdom ▸ hix)
    hgm.drf hcm.drf as ⟨w, hw⟩
  have lw := hw.len
  have := pw.fits
  step as ⟨w', hw', lw'⟩
  have hw2 := hw.slice (lo := 0) (hi := cx.pa.nw.val) (by omega)
  simp only [Nat.zero_add, Nat.sub_zero] at hw2
  rw [← show w'.val = _ from hw'] at hw2
  step with slots_of_spec wf hp s.key tw u v w' hm hx hu hv' hw2 as ⟨sl, h1, h2⟩
  refine ⟨sl, rfl, ?_⟩
  rw [read_eq]
  have eΓ : ((cfgOf cx.pa P cx.rg.zq.bits.val B fits).tail C.hashes).chalΓ
      [rawChal (Decs.dom cx.pa.decs) B 0 (digestV a)] = Γ := congrArg (·.getD 0) e4
  have ex : (proofBytes h f).cl.typedFn hashFn (.inr (.chal 0 ((proofBytes h f).cl.typedFn hashFn
      (.inl (.root ((proofBytes h f).cl.typedFn hashFn (.inl (.init st))) π.rt))))) =
      rawChal (Decs.dom cx.pa.decs) B 0 (digestV a) := by
    rw [e3, ← hinit, hrt, hdom]
    exact oracle_chal (C.clCodec _).toWire _ (by norm_num) pw.decs.blocks.2.2
  rw [e5, ← eΓ, ← eC, ← ex] at h1 h2
  exact ⟨h1, h2⟩

theorem witness_spec (hg : GatherSpec) (hb : BasisSpec) (ha : ClAgrees cx.s c) (L : Link wf h f)
    (hM : L.MxOk) : WitnessSpec L := by
  intro s ck Λ info req u v tw tag rq hv hk hix hi hr htw hu hv' acc
  obtain ⟨x, hx, -⟩ := htw.hh
  refine ⟨_, rfl, witness_core hg hb wf ha s ck.K Λ info req u v tw ⟨ck.kid, tag, hv, rq.ct⟩ rq.π hk.kid
    (hM _ _ hk.mx) hix hi ?_ htw.enc hx hu hv' acc rfl⟩
  rw [hr, Env.reqBytes_eq, bytes_append, ← L.encCl]; rfl

end Sylvanite.Impl
