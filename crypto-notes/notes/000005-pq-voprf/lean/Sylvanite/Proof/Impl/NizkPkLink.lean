import Sylvanite.Proof.Impl.NizkPkTop
import Sylvanite.Proof.Impl.NizkPkParams
import Sylvanite.Proof.Impl.NizkLinkDefs
import Sylvanite.Proof.Impl.NizkLinkCodec
import Sylvanite.Proof.Impl.NizkClientAlg
import Sylvanite.Proof.Math.Nizk.WireLink
/-! The key-proof fields of `NizkLink`. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Nizk Consts Math.PkCert KeyLayout
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- The key proof uses the suite's transform, mask length and streams, and KeyGen's witnesses do not wrap. -/
structure PkLinkOk (C : Consts P) (k : KeyCfg P) : Prop where
  ψ : k.ψ = C.ψ
  logN : k.C.logN = C.logN
  J : k.J = C.Jg
  coins : k.nCoins * 256 ≤ 17 * C.B
  words : pkWords k ≤ 2 ^ 20
  wrap : ∀ w, SmallWit w → NoWrap k.toKeyLayout w

theorem hat_eq_nv {q N n n' : ℕ} [Fact q.Prime] [NeZero N] {ψ ψ' : ZMod q} (hψ : IsPrimitiveRoot ψ (2 * N))
    (e : ψ = ψ') (e' : n = n') (h' : ψ' ^ N = -1) (i : ℕ) (a) : hat hψ n i a = nv n' h' i a := by
  subst e e'; rfl

theorem Rows.hatAt {h : Ctx.WF cx C} (ok : PkLinkOk C k) {n l} {v : Fin n → P.Rq} (hr : Rows h l v) (i : Fin n)
    {u a} (hu : i.val = u) (ha : v i = a) : HatAt k.toKeyLayout l u a := by
  subst hu ha
  have hi : i.val < l.length := hr.1 ▸ i.2
  rw [HatAt, getElem!_pos l _ hi]
  exact IsVec.congr (hr.2 i hi).hatV fun j _ => (hat_eq_nv _ ok.ψ ok.logN _ _ _).symm

theorem PkStmt.Rep.key {h : Ctx.WF cx C} (ok : PkLinkOk C k) {st K'} (hs : PkStmt.Rep h st K') :
    KeyRepPk k.toKeyLayout st K' where
  len := ⟨hs.a.1, hs.b.1, hs.u.1, hs.v.1⟩
  a i j := Rows.hatAt ok hs.a (finProdFinEquiv (i, j)) (by simp; ring) (by simp)
  b i j := Rows.hatAt ok hs.b (finProdFinEquiv (i, j)) (by simp; ring) (by simp)
  u i j := Rows.hatAt ok hs.u (finProdFinEquiv (i, finProdFinEquiv j)) (by simp; ring) (by simp [Impl.cols])
  v i j := Rows.hatAt ok hs.v (finProdFinEquiv (i, finProdFinEquiv j)) (by simp; ring) (by simp [Impl.cols])
  tinv := hs.tinv ▸ IsVec.congr h.tinv.hatV fun j _ => (hat_eq_nv _ ok.ψ ok.logN _ _ _).symm

theorem witList_eq (w : P.PkWit) :
    witList w = List.ofFn fun i : Fin (ne P) => KeyLayout.elt (WitQ.ofWit w) ((eIx P).symm i) := by
  have e : ∀ {r} (M : Fin r → P.Col → P.Rz), ((List.finRange r).flatMap fun i => List.ofFn (Impl.cols M i)).map P.red =
      List.ofFn fun t => P.red (M ((matIx P r).symm t).1 ((matIx P r).symm t).2) := fun M => by
    rw [← List.flatMap_map (Impl.cols M), ← List.ofFn_eq_map, flatMap_ofFn, rowMajor, List.map_ofFn]; rfl
  unfold witList
  erw [e w.Pr, e w.Pu, e w.Pv]
  rw [List.append_assoc (_ ++ _), ← List.ofFn_fin_append, ← List.ofFn_fin_append,
    ← List.ofFn_fin_append]
  congr 1; funext i
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
    (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
  simp [eIx, KeyLayout.elt, grp₀, grp₁, WitQ.ofWit, -Fin.natAdd_eq_addNat]

theorem Rows.wit {h : Ctx.WF cx C} (ok : PkLinkOk C k) {xs} {w : P.PkWit} (hr : Rows h xs (witList w).get) :
    WitRepPk k.toKeyLayout xs (WitQ.ofWit w) := by
  have hl : (witList w).length = ne P := by rw [witList_eq, List.length_ofFn]
  exact ⟨hr.1.trans hl, fun a => hr.hatAt ok ⟨eIx P a, by rw [hl]; exact (eIx P a).2⟩ rfl (by
    simp only [List.get_eq_getElem, witList_eq, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply])⟩

theorem ModList.isVecPk {q : ℕ} {y z} (h : ModList q y z) :
    IsVec q z.length y fun i => ((z.getD i 0 : ℤ) : ZMod q) := by
  have hl : y.length = z.length := by simpa using congrArg List.length h.2
  refine ⟨hl, h.1, fun i hi => ?_⟩
  have e : y.map (fun x => (x.val : ZMod q)) = z.map Int.cast := h.2.trans (by clear h hl hi; induction z <;> simp_all)
  have := congrArg (·[i]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi),
    Option.map_some, Option.some_inj] at this
  rw [← vw_get q (hl ▸ hi), this]; simp [hi]

theorem keyCodec_eq (h : Ctx.WF cx C) {p : nizk_pk.ParamsPk}
    (hd : Decs.dom p.b.decs = 0x53 * 2 ^ 24 + 2 ^ 16 + cx.s.id.val * 2 ^ 8 + 0x80) :
    Decs.dom p.b.decs = C.dom 0x80 ∧ keyCodec p k C.stPk = C.pkCodec k := by
  have : Decs.dom p.b.decs = C.dom 0x80 := by rw [hd, h.num.id, Consts.dom]; norm_num
  exact ⟨this, by rw [keyCodec, Impl.pkCodec, this]; rfl⟩

theorem init_pk (pk : PubKey C.hashes) :
    C.h0Pk hashFn pk = ((C.pkCodec k).oracle k.B hashFn).hash (.init pk) := by
  show _ = digest (hashFn (Fips202.bytesOfLane (tag (C.dom 0x80) 0) ++ _))
  rw [show tag (C.dom 0x80) 0 = _ from C.tag_dom 0x80 0 0]; rfl

theorem keyTail_iop (A : P.MatA) :
    (keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).iop = (k.tail C.hashes).iop.comap (·, A) := rfl

theorem keyVerifyOk (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) (ha : PkAgrees cx.s suites.COS_T k)
    (ok : PkLinkOk C k) : KeyVerifyOk h hF f := by
  intro st pk A pf h0 hs hh
  step with params_pk_spec h.rg.zq ha as ⟨p, hp, hd⟩
  obtain ⟨-, ec⟩ := keyCodec_eq (k := k) h hd
  have ht : Ntt.Does cx.rg.ntt cx.rg.zq P.q k.C.logN k.ψ := ok.ψ ▸ ok.logN ▸ h.rg.ntt
  refine WP.spec_mono (verify_pk_key (key := fun pk : PubKey C.hashes => ⟨pk.mat, A⟩) (s := pk) h.rg.zq ht hp
    (hs.key ok) C.stPk h0 pf (by rw [ec, hh, init_pk])) fun b hb => ?_
  rw [hb, ec, keyTail_iop]
  refine pk_verify_iff hF f hashFn pk A ?_
  have := pf.property
  have : Usize.max < 2 ^ 64 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [Usize.max, Usize.numBits, e]
  simp only [wordsV, List.length_map]; omega

open Classical in
theorem keyProveOk (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) (ha : PkAgrees cx.s suites.COS_T k)
    (ok : PkLinkOk C k) : KeyProveOk h hF f := by
  intro st pk A w xs y h0 σ z hs hh hw hx hy hz
  step with params_pk_spec h.rg.zq ha as ⟨p, hp, hd⟩
  obtain ⟨ed, ec⟩ := keyCodec_eq (k := k) h hd
  have ht : Ntt.Does cx.rg.ntt cx.rg.zq P.q k.C.logN k.ψ := ok.ψ ▸ ok.logN ▸ h.rg.ntt
  obtain ⟨_, _, kok⟩ := ha.ok
  have hJ : z.length = k.J := hz.trans ok.J.symm
  refine WP.spec_mono (pk_prove_key (key := fun pk : PubKey C.hashes => ⟨pk.mat, A⟩) (s := pk) h.rg.zq ht hp
    kok.fits (hs.key ok) C.stPk h0 σ xs y (by rw [ec, hh, init_pk]) (ok.wrap w hw) (yf := fun i => z.getD i 0)
    (hx.wit ok) ((hy.isVecPk.cast hJ).congr fun i hi => by rw [ext0, dif_pos hi])) fun r hr => ?_
  rw [ec, keyTail_iop, ed, C.tag_dom] at hr
  have hb : k.bits ≤ 64 := by
    have := h.rg.zq.bits_lo; have := h.rg.zq.lt48; rw [← hp.bits]
    by_contra hc
    have : 2 ^ 48 ≤ 2 ^ (cx.rg.zq.bits.val - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hzb : k.zb ≤ 64 := by
    have := f.zk.2; have := h.rg.zq.lt48
    by_contra hc
    have : 2 ^ 48 ≤ 2 ^ k.zb := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨fun pf hpf => ?_, ?_⟩
  · rw [show r = some pf from hpf, Option.map_some] at hr
    split_ifs at hr
    obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.1 hr.symm
    have := (pk_length hb hzb hv).trans ok.words
    simpa [wordsV] using this
  · rw [hr]
    refine if_congr Iff.rfl ?_ rfl
    have e : ((proofs C.hashes c k).coinsPk.run (C.strm hashFn 0x87 (digestV σ) 0).word).1 =
        ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1.map k.coinsOf := by
      rw [← show _ = ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1 from
        C.run_strm (Sampler.reads_vec _ _ _) ok.coins hashFn 0x87 (digestV σ) 0]
      exact congrArg Prod.fst (Challenge.run_bind' _ _ _)
    rw [e]
    change Option.bind ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1 _ = _
    generalize ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1 = U
    cases U with
    | none => rfl
    | some v => exact pk_prove_eq hF f hashFn pk A w _ _

end Sylvanite.Impl
