import Sylvanite.Proof.Impl.NizkLinkCodec
import Sylvanite.Proof.Impl.NizkClientAlg
import Sylvanite.Proof.Impl.NizkClientParams
import Sylvanite.Proof.Impl.NizkClientRep
import Sylvanite.Proof.Impl.NizkDecsBase
import Sylvanite.Proof.Impl.NizkProveA
import Sylvanite.Proof.Impl.NizkVerifyA
/-! `client_prove` and `client_verify` compute the specification's client proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Consts Client
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem dom_eq {s : params.Suite} {d : nizk_decs.Decs} {sys : ℕ} (h : Agrees s C) (h1 : d.suite = s.id)
    (h2 : d.sys.val = sys) : Decs.dom d = C.dom sys := by
  rw [Decs.dom, Consts.dom, h1, h2, h.id]; norm_num

theorem spec_bind' {α β} {x : Result α} {f : α → Result β} {p : α → Prop} {r : β → Prop} (h : x ⦃ p ⦄)
    (hf : ∀ a, p a → f a ⦃ r ⦄) : (x >>= f) ⦃ r ⦄ := WP.spec_bind h hf

/-- The tag entries and the offsets, which prover and verifier compute first. -/
theorem client_head (h : Ctx.WF cx C) (hp : PaShape cx.pa P) (hh u v : Slice U64) {x} {ct : P.Ct}
    (hx : Vals h.rg hh.val fun _ : Fin 1 => x) (hu : Coefs2 P.q P.N u.val ct.u) (hv : Coefs2 P.q P.N v.val ct.v)
    {α} (k : VecU → VecU → VecU → Result α) (post : α → Prop)
    (hk : ∀ x0 x1 c, HatV C.logN h.rg.root x0.val (x * P.tinv) → HatV C.logN h.rg.root x1.val (-P.tinv) →
      IsVec P.q cx.pa.ne.val c.val (coefF (ctRing ct)) → k x0 x1 c ⦃ post ⦄) :
    (do let x0 ← nizk.pointwise cx.rg.zq hh cx.tinv.deref
        let i ← cx.rg.zq.q - 1#u64
        let x1 ← nizk_vec.vscale cx.rg.zq cx.tinv.deref i
        let c ← nizk.offsets cx.rg.zq cx.rg.ntt cx.pa cx.th.deref u v
        k x0 x1 c) ⦃ post ⦄ := by
  have hz := h.rg.zq
  have q0 := hz.pos
  have q1 := hz.lt48
  have hq := hz.q_eq
  have ht : HatV C.logN h.rg.root cx.tinv.deref.val P.tinv := by rw [val_deref]; exact h.tinv.hatV
  refine spec_bind' (pointwise_spec hz hh _ hx.hatV ht) fun x0 h0 => ?_
  step as ⟨i, hi⟩
  refine spec_bind' (nvscale_spec hz _ i ht (by omega)) fun x1 h1 => ?_
  refine spec_bind' (offsets_spec h.rg.nttOk hp _ u v (by rw [val_deref]; exact h.th.hatV) hu hv) fun c hc => ?_
  refine hk x0 x1 c (h0.congr fun j _ => (map_mul ..).symm) (h1.congr fun j _ => ?_) hc
  rw [hi, hq, map_neg, Nat.cast_sub q0, ZMod.natCast_self]; simp

theorem modList_get {q : ℕ} {y : List U64} {z : List ℤ} (h : ModList q y z) :
    IsVec q z.length y fun i => (z.getD i 0 : ℤ) := by
  have h2 : y.map (fun x => (x.val : ZMod q)) = z.map (Int.cast : ℤ → ZMod q) := by
    rw [h.2]; simp [Bind.bind, Pure.pure, List.map_eq_flatMap, List.flatMap_assoc]
  have hl : y.length = z.length := by simpa using congrArg List.length h2
  refine ⟨hl, h.1, fun i hi => ?_⟩
  have := congrArg (·[i]?) h2
  have hy : i < y.length := hl ▸ hi
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hy] at this
  rw [← vw_get q hy, List.getD_eq_getElem _ _ hi]
  exact Option.some.inj this

theorem coinsRep {K : Type} [Field K] [Algebra (ZMod P.q) K] (c : ClientCfg P K) (v : Fin c.nCoins → ZMod P.q) :
    CoinsRep c.basis (ext0 v) (c.coinsOf v) := by
  have e : ∀ (i : Fin c.nCoins) n, i.val = n → v i = ext0 v n := by
    rintro i _ rfl; simp [ext0]
  refine ⟨fun i j => e _ _ ?_, fun j t => ?_, fun j t => ?_, fun i j => e _ _ ?_⟩
  · simp; ring
  · simp only [ClientCfg.coinsOf, Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self]
    exact e _ _ (by simp; ring)
  · simp only [ClientCfg.coinsOf, Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self]
    exact e _ _ (by simp; ring)
  · simp; ring

theorem normSq_cast {q a b : ℕ} (h : a = b) {f : ℕ → ZMod q} {g : Fin b → ZMod q} (e : ∀ j : Fin b, f j = g j) :
    Math.Projection.normSq (fun j : Fin a => f j) = Math.Projection.normSq g := by
  subst h; exact congrArg _ (funext e)

variable {e : ℕ} [NeZero e] {β : ZMod P.q} [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))]
  [Fintype (Kx e β)] {c : ClientCfg P (Kx e β)} {k : KeyCfg P}

open Classical in
theorem client_verify_spec (h : Ctx.WF cx C) (ha : ClAgrees cx.s c) (hF : C.Fits) (f : ProofFits c k)
    (mx : Slice _) (K : P.FullKey) (st : ClSt C.hashes) (hh u v pf : Slice U64) (h0 x)
    (hm : KeyMat C.logN h.rg.root cx.pa.shape mx.val (keyM K)) (hx : Vals h.rg hh.val fun _ : Fin 1 => x)
    (hx' : ∀ b, x = P.red (P.incl (P.short (st.h b)))) (hd : digestV h0 = C.h0Cl hashFn st)
    (hu : Coefs2 P.q P.N u.val st.ct.u) (hv : Coefs2 P.q P.N v.val st.ct.v) :
    nizk.client_verify cx.rg.zq cx.rg.ntt cx.pa mx cx.th.deref cx.tinv.deref hh h0 u v pf ⦃ b =>
      b = true ↔ ∃ π, wordsV pf.val = (C.clCodec c).words π ∧ ((proofs C.hashes c k).cl.verify st K π).val
        ((proofBytes hF f).cl.typedFn hashFn) = some true ⦄ := by
  have hz := h.rg.zq
  obtain ⟨wf, hp, pc⟩ := params_a_of_eq ha hz h.pa
  have hb := ha.bits hz
  have hi := Hs_init_cl hF f hashFn st
  have hl : (wordsV pf.val).length < 2 ^ 64 := by
    have := pf.property
    have : Usize.max < 2 ^ 64 := by rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
    simp only [wordsV, List.length_map]; omega
  have hv' := cl_verify_iff hF f hashFn st K hl
  obtain ⟨rfl, rfl⟩ := ha.field_eq pc
  obtain ⟨bits, B, fits, rfl⟩ : ∃ bits B fits, c = cfgOf cx.pa P bits B fits := ⟨_, _, ha.cfg_eq pc⟩
  obtain rfl : cx.rg.zq.bits.val = bits := hb
  unfold nizk.client_verify
  refine client_head h hp hh u v hx hu hv _ _ fun x0 x1 c h0' h1 hc => ?_
  have hs := stmtRep (bits := cx.rg.zq.bits.val) (B := B) (fits := fits) h.rg.nttOk hp mx ⟨x0, x1, c⟩ st K x hx' hm h0' h1 hc
  have := verify_a_spec hz wf hs C.stCl h0 (by rw [codecA, dom_eq h.num pc.suite pc.sys, hd]; exact hi.symm) pf
  rw [codecA, dom_eq h.num pc.suite pc.sys, iop_eq hp K] at this
  exact WP.spec_mono this fun b e => e ▸ hv'

open Classical in
theorem client_prove_spec (h : Ctx.WF cx C) (ha : ClAgrees cx.s c) (hF : C.Fits) (f : ProofFits c k)
    (hW : clWords c ≤ 2 ^ 20) (hC : c.nCoins * 256 ≤ 17 * C.B)
    (mx : Slice _) (K : P.FullKey) (st : ClSt C.hashes) (hh u v w y : Slice U64) (h0 x σ)
    (wit : P.ClWit) (wr wb y0 y1 : List U64) (z0 z1 : List ℤ)
    (hm : KeyMat C.logN h.rg.root cx.pa.shape mx.val (keyM K)) (hx : Vals h.rg hh.val fun _ : Fin 1 => x)
    (hx' : ∀ b, x = P.red (P.incl (P.short (st.h b)))) (hd : digestV h0 = C.h0Cl hashFn st)
    (hu : Coefs2 P.q P.N u.val st.ct.u) (hv : Coefs2 P.q P.N v.val st.ct.v)
    (ew : w.val = wr ++ wb) (hr : Coefs2 P.q P.N wr wit.r) (hβ : Coefs2 P.q P.N wb (cols wit.β))
    (ey : y.val = y0 ++ y1) (m0 : ModList P.q y0 z0) (m1 : ModList P.q y1 z1) (l0 : z0.length = C.J0)
    (l1 : z1.length = C.J1) :
    nizk.client_prove cx.rg.zq cx.rg.ntt cx.pa mx cx.th.deref cx.tinv.deref hh h0 u v w y
        cx.s.b_sq cx.s.w_sq σ ⦃ r =>
      (∀ pf ∈ r, pf.length ≤ 2 ^ 20) ∧
      r.map (fun pf => wordsV pf.val) =
        if wit.Short K st.h st.ct then
          (((proofs C.hashes c k).coinsCl.run (C.strm hashFn 0x47 (digestV σ) 0).word).1.bind fun r =>
            (((proofs C.hashes c k).proveCl st K wit ((proofs C.hashes c k).clMask z0 z1) r).val
              ((proofBytes hF f).cl.typedFn hashFn)).join).map (C.clCodec c).words
        else none ⦄ := by
  have hz := h.rg.zq
  obtain ⟨wf, hp, pc⟩ := params_a_of_eq ha hz h.pa
  have hb := ha.bits hz
  have hi := Hs_init_cl hF f hashFn st
  have hpe := cl_prove_eq hF f hashFn st K wit (c.maskOf z0 z1)
  have hlen := fun r ws => cl_length (C := C) (c := c) ha.ok.bits_le (by have := ha.num; unfold ClNum at this; omega)
    (by have := ha.num; unfold ClNum at this; omega) (O := hashFn) (st := st) (key := K)
    (W := c.tab wit (c.maskOf z0 z1)) (r := r) (ws := ws)
  have j0 : z0.length = cx.pa.p1.rows.val := by rw [l0, pc.J₀, ← h.num.j1]; exact ha.num.2.2.1.1
  have j1 : z1.length = cx.pa.p2.rows.val := by rw [l1, pc.J₁, ← h.num.j2]; exact ha.num.2.2.1.2.1
  have hco : ((proofs C.hashes c k).coinsCl.run (C.strm hashFn 0x47 (digestV σ) 0).word).1 =
      ((Sampler.vec P.q c.bits c.nCoins).run (stream hashFn (tg C.id 0x47 0) (digestV σ) 0)).1.map c.coinsOf := by
    change (c.coins.run _).1 = _
    rw [ClientCfg.coins, Sampler.run_bind]
    exact congrArg (Option.map c.coinsOf) (run_strm C (Sampler.reads_vec ..) hC ..)
  rw [hco]
  obtain ⟨rfl, rfl⟩ := ha.field_eq pc
  obtain ⟨bits, B, fits, rfl⟩ : ∃ bits B fits, c = cfgOf cx.pa P bits B fits := ⟨_, _, ha.cfg_eq pc⟩
  obtain rfl : cx.rg.zq.bits.val = bits := hb
  have hdom := dom_eq h.num pc.suite pc.sys
  have hw : IsVec P.q cx.pa.nw.val w.val (coefF (witRing wit)) :=
    ew ▸ wit_isVec hp wit hr.len hr.red hr.eq hβ.len hβ.red hβ.eq
  have hy := (modList_get m0).append (modList_get m1)
  rw [← ey, j0, j1] at hy
  unfold nizk.client_prove
  refine client_head h hp hh u v hx hu hv _ _ fun x0 x1 c h0' h1 hc => ?_
  have hs := stmtRep (bits := cx.rg.zq.bits.val) (B := B) (fits := fits) h.rg.nttOk hp mx ⟨x0, x1, c⟩ st K x hx' hm h0' h1 hc
  refine spec_bind' (forward_flat h.rg.nttOk hp mx _ _ w K x hm (by rwa [val_deref]) (by rwa [val_deref]) hw)
    fun v1 hv1 => ?_
  refine spec_bind' (nvsub_spec hz c.deref v1.deref (by rwa [val_deref]) (by rwa [val_deref])) fun ev hev => ?_
  refine spec_bind' (to_vec_u64 w) fun s4 e4 => ?_
  have hsz := wf.sizes
  have hfit := wf.fits
  have hm' : cx.pa.m.val * cx.pa.k.val ≤ 2 ^ 12 * 2 ^ 10 :=
    Nat.mul_le_mul (by have := wf.decs.rows; have := wf.nr; omega) hsz.2
  refine spec_bind' (extend_u64 s4 ev.deref (by
    rw [e4, val_deref, hw.len, hev.len]; have := usize_max_ge; omega)) fun s6 e6 => ?_
  have h6 : IsVec P.q (cx.pa.nw.val + cx.pa.ne.val) s6.deref.val (glue cx.pa.nw.val (coefF (witRing wit)) fun a =>
      coefF (ctRing st.ct) a - ∑ i ∈ range cx.pa.nw.val, clM cx.pa K x a i * coefF (witRing wit) i) := by
    rw [val_deref, e6, e4, val_deref]; exact hw.append hev
  have n7 : tags.N_COINS.val = 7 := by unfold tags.N_COINS; rfl
  refine spec_bind' (dtag_spec wf.decs _ _ (by omega) (by simp)) fun i1 e1 => ?_
  refine spec_bind' (coins_a_spec wf) fun i2 e2 => ?_
  have e2' : i2.val = (cfgOf cx.pa P cx.rg.zq.bits.val B fits).nCoins := by
    rw [e2, ParamsA.nCoins, wf.d1]; simp only [ClientCfg.nCoins]; ring
  refine spec_bind' (uniform_vec_spec hz i1 σ i2) fun o ho => ?_
  rw [e1, hdom, n7, show (0#usize : Usize).val = 0 from rfl, C.tag_dom, e2'] at ho
  generalize ((Sampler.vec _ _ _).run _).1 = ov at ho ⊢
  cases ho with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨nofun, ?_⟩
    split_ifs <;> rfl
  | @some coins cv hcv =>
    dsimp only
    step as ⟨i3, e3⟩
    have e3' : i3.val = cx.pa.decs.logn.val := by rw [e3]; simp
    refine spec_bind' (roots_spec hz i3 _ (by have := wf.decs.logn; omega) wf.decs.psi_lt) fun rt hrt => ?_
    rw [e3'] at hrt
    have := prove_a_spec hz wf hs C.stCl rt.deref (by rw [val_deref]; exact ⟨hrt.1, hrt.2.1, hrt.2.2⟩) h0
      (by rw [ParamsA.codec, hdom, hd]; exact hi.symm) w ev.deref y coins.deref hw (by rwa [val_deref]) hy (by rwa [val_deref])
      (by rw [← e2, e2']) (coinsRep (cfgOf cx.pa P cx.rg.zq.bits.val B fits) cv)
    rw [ParamsA.codec, hdom, iop_eq hp K, table_eq (bits := cx.rg.zq.bits.val) (B := B) (fits := fits) hp wit z0 z1
      (fun i hi => if_pos hi) fun i _ => by simp] at this
    refine spec_bind' this fun o1 e => ?_
    have e' := e.trans (hpe _)
    simp only [Option.map_some, Option.bind_some]
    cases o1 with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨nofun, ?_⟩
      split_ifs
      exacts [e', rfl]
    | some pf =>
      dsimp only
      refine spec_bind' (gather_spec hz _ _ (val_deref _) wf.s1 h6) fun v2 h2 => ?_
      refine spec_bind' (short_spec hz v2.deref _ (by rwa [val_deref]) wf.p1.cols.2.1) fun ok1 k1 => ?_
      refine spec_bind' (gather_spec hz _ _ (val_deref _) wf.s2 h6) fun v3 h3 => ?_
      refine spec_bind' (short_spec hz v3.deref _ (by rwa [val_deref]) wf.p2.cols.2.1) fun ok2 k2 => ?_
      rw [normSq_cast hp.cols₀ (gather_vec₀ hp wit K st.h st.ct x hx'), h.num.bSq] at k1
      rw [normSq_cast hp.cols₁ (gather_vec₁ hp wit K st.ct x), h.num.wSq] at k2
      step as ⟨b, eb⟩
      have hS : b = true ↔ wit.Short K st.h st.ct := by
        rw [eb, Bool.and_eq_true, k1, k2, short_iff]; push_cast; rfl
      split
      · rename_i hb
        simp only [WP.spec_ok]
        rw [if_pos (hS.1 hb)]
        refine ⟨fun pf' hp' => ?_, e'⟩
        cases hp'
        have := (hlen _ _ e.symm).trans hW
        simpa [wordsV] using this
      · rename_i hb
        simp only [WP.spec_ok]
        rw [if_neg (mt hS.2 hb)]
        exact ⟨nofun, rfl⟩

end Sylvanite.Impl
