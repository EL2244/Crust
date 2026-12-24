import Sylvanite.Proof.Impl.ProtoDraw
import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! keygen.rs: expanding, parsing and validating public keys. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem key_clone_spec (v : alloc.vec.Vec U64) :
    alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s, e, hs⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
  simp [e, ← hs]

theorem key_umul (a b : Usize) (x : ℕ) (e : a.val * b.val = x) (h : x ≤ 2 ^ 31) :
    (a * b : Result Usize) ⦃ r => r.val = x ⦄ := by
  have : a.val * b.val ≤ Usize.max := by rw [e]; scalar_tac
  step as ⟨r, hr⟩
  omega

theorem key_slice_val {α} {n : Usize} (a : Array α n) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

theorem cut_mat_spec (h : Ctx.WF cx C) (x : Slice U64) (n len : Usize) {a b : ℕ}
    {M : Matrix (Fin a) (Fin b) P.Rq} (hn : n.val = a * b) (hl : len.val = P.N)
    (hx : MatVals h.rg x.val M) : nizk_vec.cut x 0#usize n len ⦃ o => MatRows h o.val M ⦄ :=
  pcut_spec h x n len hn hl (matVals_iff.1 hx)

theorem cut_key_spec (h : Ctx.WF cx C) (a : Slice U64) (x : wire.Body) {K : P.FullKey}
    (ha : MatVals h.rg a.val K.A) (hb : MatVals h.rg x.b.val K.B)
    (hu : MatVals h.rg x.u.val (cols K.U)) (hv : MatVals h.rg x.v.val (cols K.V)) :
    keygen.cut_key cx a x ⦃ st => PkStmt.Rep h st K ⦄ := by
  have n := h.num
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := n.small
  have e1 := n.n; have e2 := n.m; have e3 := n.tau
  have t1 : (P.e + 1) * P.m ≤ 32 := by nlinarith
  have t2 : P.n * P.n ≤ 256 := by nlinarith
  have t3 : P.n * P.m ≤ 256 := by nlinarith
  have t4 : P.n * ((P.e + 1) * P.m) ≤ 512 := by nlinarith
  have t5 : P.m * ((P.e + 1) * P.m) ≤ 512 := by nlinarith
  unfold keygen.cut_key
  step with key_umul cx.s.tau cx.s.m ((P.e + 1) * P.m) (by rw [e2, e3]) (by omega) as ⟨tm, htm⟩
  step with key_umul cx.s.n cx.s.n (P.n * P.n) (by rw [e1]) (by omega) as ⟨i, hi⟩
  step with cut_mat_spec h a i cx.s.deg hi n.deg ha as ⟨v, hv0⟩
  step with key_umul cx.s.n cx.s.m (P.n * P.m) (by rw [e1, e2]) (by omega) as ⟨i1, hi1⟩
  step with cut_mat_spec h x.b.deref i1 cx.s.deg hi1 n.deg (by rwa [deref_val]) as ⟨v1, hv1⟩
  step with key_umul cx.s.n tm (P.n * ((P.e + 1) * P.m)) (by rw [e1, htm]) (by omega) as ⟨i2, hi2⟩
  step with cut_mat_spec h x.u.deref i2 cx.s.deg hi2 n.deg (by rwa [deref_val]) as ⟨v2, hv2⟩
  step with key_umul cx.s.m tm (P.m * ((P.e + 1) * P.m)) (by rw [e2, htm]) (by omega) as ⟨i3, hi3⟩
  step with cut_mat_spec h x.v.deref i3 cx.s.deg hi3 n.deg (by rwa [deref_val]) as ⟨v3, hv3⟩
  step with key_clone_spec as ⟨v4, hv4⟩
  exact ⟨hv0, hv1, hv2, hv3, hv4⟩

theorem expand_key_spec (E : Env) (kid) (a : alloc.vec.Vec U64) (x : wire.Body) {pk A}
    (ha : MatVals E.wf.rg a.val A) (hx : E.BodyRep x pk) :
    keygen.expand_key E.cx kid a x ⦃ k => E.KeyRep k ⟨digestV kid, ⟨pk.mat, A⟩⟩ ⦄ := by
  unfold keygen.expand_key
  step with cut_key_spec E.wf _ x (K := ⟨pk.mat, A⟩) (by rwa [deref_val]) hx.b hx.u hx.v as ⟨st, hst⟩
  step with E.nz.key_matrix st _ hst as ⟨mx, hmx⟩
  exact ⟨rfl, ha, hx.b, hx.u, hx.v, hmx⟩

theorem key_h0_spec (h : Ctx.WF cx C) (w : Slice U64) {β} (f : Array U64 num(digestWords)#usize → Result β)
    (Q : β → Prop) (pk : PubKey C.hashes) (hw : wordsV w.val = C.bodyWords pk)
    (hf : ∀ h0, digestV h0 = C.h0Pk hashFn pk → f h0 ⦃ r => Q r ⦄) :
    (do let i ← lift (tags.SYS_PK ||| tags.N_INIT)
        let i1 ← tags.tag cx.s.id i 0#u32
        let s ← lift (Array.to_slice cx.s.pd)
        let h0 ← xof.hash2 i1 s w
        f h0) ⦃ r => Q r ⦄ := by
  simp only [lift, bind_tc_ok]
  step with tag_spec h as ⟨t, ht⟩
  step with Xof.hash2_spec as ⟨h0, e⟩
  apply hf
  have : (tags.SYS_PK ||| tags.N_INIT).val = 0x80 := by
    unfold tags.SYS_PK tags.N_INIT; decide
  rw [e, ht, this, hw, Consts.h0Pk, ← h.num.pd, ← wordsV_digest, key_slice_val]

theorem verify_key_spec (E : Env) (a : Slice U64) (x : wire.Body) (w pf : Slice U64) {pk A}
    (ha : MatVals E.wf.rg a.val A) (hx : E.BodyRep x pk) (hw : wordsV w.val = E.C.bodyWords pk) :
    keygen.verify_key E.cx a x w pf ⦃ b => b = true ↔ ∃ π, E.nz.wfPk π ∧ wordsV pf.val = E.nz.encPk π ∧
      (E.N.pk.verify pk A π).val (fun q => E.H (.inl (.inr (.inr q)))) = some true ⦄ := by
  unfold keygen.verify_key
  step with cut_key_spec E.wf _ x (K := ⟨pk.mat, A⟩) ha hx.b hx.u hx.v as ⟨st, hst⟩
  exact key_h0_spec E.wf w _ _ pk hw fun h0 e => E.nz.verify_pk st pk A pf h0 hst e


/-- The result of parsing the bytes `b`. -/
structure Parsed (E : Env) (b : List U8) (t : alloc.vec.Vec U64 × wire.Body × alloc.vec.Vec U64)
    (pk : PubKey E.C.hashes) (A : E.P.MatA) : Prop where
  bytes : bytesV b = E.C.header ++ bytes (wordsV t.1.val)
  take : (wordsV t.1.val).take (bodyLen E.C) = E.C.bodyWords pk
  body : E.BodyRep t.2.1 pk
  exp : expandA E.C pk.seed = some A
  a : MatVals E.wf.rg t.2.2.val A

theorem parse_spec (E : Env) (b : Slice U8) :
    keygen.parse E.cx b ⦃ r => (∀ t, r = some t → ∃ pk A, Parsed E b.val t pk A) ∧
      ∀ pk ws A, bytesV b.val = E.C.encPk pk ws → expandA E.C pk.seed = some A → r.isSome ⦄ := by
  unfold keygen.parse
  step with header_ok_spec E.wf as ⟨o, ho⟩
  split
  · rename_i h1
    have hh := ho.1 h1
    have l2 : 2 ≤ b.length := by
      have := congrArg List.length hh
      simp [Consts.header, bytesV] at this; omega
    step as ⟨s, hs, hs'⟩
    have es : bytesV s.val = (bytesV b.val).drop 2 := by
      rw [hs]; simp [bytesV, List.slice, List.take_of_length_le]
    have eb : bytesV b.val = E.C.header ++ bytesV s.val := by
      rw [es, ← hh, List.take_append_drop]
    have ec : ∀ pk ws, bytesV b.val = E.C.encPk pk ws →
        bytesV s.val = bytes (E.C.bodyWords pk ++ ws) := fun pk ws e =>
      List.append_cancel_left (eb.symm.trans e)
    step with bytes_to_words_spec' as ⟨ow, w1, w2⟩
    cases ow with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨by simp, fun pk ws A e _ => ?_⟩
      obtain ⟨w, hw, -⟩ := w2 _ (ec pk ws e); cases hw
    | some w =>
      have ew := w1 w rfl
      have et : ∀ pk ws, bytesV b.val = E.C.encPk pk ws →
          (wordsV w.val).take (bodyLen E.C) = E.C.bodyWords pk := fun pk ws e => by
        rw [bytes_inj (ew.trans (ec pk ws e)), ← length_bodyWords pk, List.take_left]
      step with get_body_spec E as ⟨ob, b1, b2⟩
      rw [deref_val] at b1 b2
      cases ob with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨by simp, fun pk ws A e _ => ?_⟩
        obtain ⟨x, hx, -⟩ := b2 _ (et pk ws e); cases hx
      | some x =>
        obtain ⟨pk, hx, ht⟩ := b1 x rfl
        step with expand_a_spec E.wf as ⟨oa, ha⟩
        rw [hx.rho] at ha
        cases oa with
        | none =>
          simp only [WP.spec_ok]
          refine ⟨by simp, fun pk' ws A e eA => ?_⟩
          obtain rfl := bodyWords_inj E.wf (ht.symm.trans (et pk' ws e))
          rw [eA] at ha
          obtain ⟨_, h, -⟩ := ha; cases h
        | some a =>
          simp only [WP.spec_ok]
          refine ⟨?_, by simp⟩
          rintro t ⟨⟩
          cases eA : expandA E.C pk.seed with
          | none => rw [eA] at ha; cases ha
          | some A =>
            rw [eA] at ha
            obtain ⟨_, ⟨⟩, h⟩ := ha
            exact ⟨pk, A, by rw [eb, ew], ht, hx, eA, h⟩
  · rename_i h1
    simp only [WP.spec_ok]
    refine ⟨by simp, fun pk ws A e _ => absurd (ho.2 ?_) h1⟩
    rw [e]; simp [Consts.encPk, Consts.header]

end Sylvanite.Impl
