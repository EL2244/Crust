import Sylvanite.Proof.Impl.ReduceDummyDefs
import Sylvanite.Proof.Impl.ReduceServe
import Sylvanite.Proof.Impl.ProtoAll
import Sylvanite.Proof.Impl.Final.Api
import Sylvanite.Proof.Math.Cost.DummyLaw
/-! dummy.rs under one hash function. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Dummy
open Final Params Hash Seeding Suite Code

section
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} (wf : Ctx.WF cx C) (N : Proofs P C.hashes)

structure KeyOf (key : keygen.Key) (ck : (C.suite N).ClientKey) : Prop where
  kid : digestV key.kid = ck.kid
  a : MatVals wf.rg key.a.val ck.K.A
  b : MatVals wf.rg key.body.b.val ck.K.B
  u : MatVals wf.rg key.body.u.val (cols ck.K.U)
  v : MatVals wf.rg key.body.v.val (cols ck.K.V)

structure TwOf (tw : phash.Tweak) (h : Fin P.e → P.F) : Prop where
  val : ∃ x, Fp.Rep P.p tw.h x ∧ ∀ b, x = h b
  enc : bytesV tw.enc.val = encFs h
  hh : ∃ x, Vals wf.rg tw.hh.val (fun _ : Fin 1 => x) ∧ ∀ b, x = P.red (P.incl (P.short (h b)))

structure DmOf (d : dummy.Dummy) (x : Final.Dummy P) : Prop where
  kid : digestV d.kid = x.1
  info : bytesV d.info.val = x.2.1.1.1
  ct : bytesV d.ct.val = x.2.2.1.enc
  z : Fps P.p d.z.val x.2.2.2

def SrcOf (P : Params) (src : alloc.vec.Vec U32) (sel : Fin P.nChk → Option (Fin P.nMain)) : Prop :=
  src.val.map (·.val) = List.range P.nMain ++ List.ofFn fun j => ((sel j).map Fin.val).getD P.nMain
end

variable (E : Env) (wc : ∀ π, E.nz.wfCl π) (wk : ∀ π, E.nz.wfPk π)

theorem KeyOf.of {key ck} (h : E.KeyRep key ck) : KeyOf E.wf E.N key ck := ⟨h.kid, h.a, h.b, h.u, h.v⟩

omit [Hashing 𝒪] in
theorem cut_val : dummy.CUT.val = 2 ^ 20 := by simp [dummy.CUT]

include wc wk in
theorem load_val (pk : Slice U8) : dummy.load E.cx pk ⦃ o => ∃ o',
    (E.Z.wValidate E.codec (Final.cut (bs pk))).val E.H = some o' ∧ Option.Rel E.KeyRep o o' ⦄ := by
  have c := cut_val
  have l : (bs pk).length = pk.length := length_bytesV _
  unfold dummy.load
  dsimp only
  split
  · rw [Final.cut, if_neg (by scalar_tac), wValidate_nil (short_codec E)]
    exact (WP.spec_ok _).2 ⟨none, rfl, .none⟩
  · rw [Final.cut, if_pos (by scalar_tac)]
    rcases cases_of ((E.refines.plays wc wk).validate pk) with ⟨e, h, v⟩ | ⟨a, b, h, v, r⟩ <;>
      rw [h, bind_tc_ok]
    exacts [(WP.spec_ok _).2 ⟨none, v, .none⟩, (WP.spec_ok _).2 ⟨_, v, .some r⟩]

theorem reference_val (kid) : dummy.reference E.cx kid ⦃ r =>
    bv r = kref E.C (digestV kid) ∧ r.length = num(digestBytes + 1) ⦄ := by
  unfold dummy.reference
  step as ⟨o, ho⟩
  step as ⟨s, hs⟩
  have := usize_max_ge
  step with words_to_bytes_spec' s o (by simp [ho, hs]; scalar_tac) as ⟨r, hr⟩
  have e : bv r = kref E.C (digestV kid) := by
    rw [bv, hr, ho, hs, Array.val_to_slice, wordsV_digest, kref, ← id_bv]; rfl
  exact ⟨e, (length_bytesV _).symm.trans ((congrArg List.length e).trans (by simp [kref]))⟩

theorem named (k : keygen.Key) {ck} (h : E.KeyRep k ck) (r : Slice U8) :
    (do let v ← dummy.reference E.cx k.kid
        let b ← trie.same v.deref r
        if b then .ok (some k) else .ok none : Result (Option keygen.Key)) ⦃ o =>
      Option.Rel E.KeyRep o ((some ck).filter fun k => bs r = kref E.C k.kid) ⦄ := by
  step with reference_val as ⟨v, hv, _⟩
  step as ⟨b, hb⟩
  have : b = true ↔ bs r = kref E.C ck.kid := by
    rw [hb, decide_eq_true_iff, ← h.kid, ← hv, deref_val]
    exact ⟨fun e => by rw [bs, ← e], fun e => bytesV_inj' e.symm⟩
  split
  · rename_i c; simpa [Option.filter, this.1 c] using h
  · rename_i c; simp [Option.filter, mt this.2 c]

include wc wk in
theorem vet_val (pk r : Slice U8) : dummy.vet E.cx pk r ⦃ o => ∃ o',
    (E.Z.wValidate E.codec (Final.cut (bs pk))).val E.H = some o' ∧
      Option.Rel E.KeyRep o (o'.filter fun k => bs r = kref E.C k.kid) ⦄ := by
  unfold dummy.vet
  step with load_val E wc wk as ⟨o, o', v, h⟩
  cases h with
  | none => exact (WP.spec_ok _).2 ⟨_, v, .none⟩
  | some h => exact WP.spec_mono (named E _ h r) fun _ x => ⟨_, v, x⟩

theorem stored_val (sh r : Slice U8) : dummy.stored E.cx sh r ⦃ o => ∃ o',
    (loadShort E.C E.N (bs sh)).val E.H = some o' ∧
      Option.Rel E.KeyRep o (o'.filter fun k => bs r = kref E.C k.kid) ⦄ := by
  obtain ⟨x, e, h1, h2⟩ := WP.spec_imp_exists (E.refines.loadShort sh)
  have inj : Injective fun k : PubKey E.C.hashes × Digest => E.C.encPk k.1 (List.ofFn k.2) :=
    fun a b h => Prod.ext (encPk_inj h).1 (List.ofFn_injective (encPk_inj h).2)
  unfold dummy.stored loadShort
  rw [e, bind_tc_ok]
  cases x with
  | Ok key =>
    obtain ⟨pk, d, A, hb, hA, hk⟩ := h1 key rfl
    refine WP.spec_mono (named E _ hk r) fun _ x => ⟨_, ?_, x⟩
    rw [show bs sh = _ from hb]
    erw [partialInv_left inj (pk, d)]
    simp only [val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some]
    erw [show E.C.toA (induced E.H (.inl (.expA pk.seed))) = some A from hA]
    simp only [kidFrom, Comp.val_bind, val_extra, Option.bind_some]
    erw [E.eqs.kid0, E.eqs.kid1]; rfl
  | Err er =>
    refine (WP.spec_ok _).2 ⟨none, ?_, .none⟩
    split
    · rfl
    rename_i pk d hp
    simp only [val_lift, Comp.val_bind, Suite.val_hash, Option.bind_some]
    split
    · rename_i A hA
      obtain ⟨_, c⟩ := h2 pk d (partialInv_some hp).symm (Option.isSome_iff_exists.2 ⟨A, hA⟩)
      cases c
    · rfl

omit [Hashing 𝒪] in
theorem short_spec (m : Slice (alloc.vec.Vec U8)) (o : Usize) (ho : o.val ≤ m.length) :
    dummy.short m o ⦃ b => b = true ↔ ∀ x ∈ m.val.drop o.val, x.val.length < 65535 ⦄ := by
  unfold dummy.short dummy.short_loop
  apply loop.spec_decr_nat (fun p : Bool × Usize => m.length - p.2.val)
    (fun p => o.val ≤ p.2.val ∧ p.2.val ≤ m.length ∧
      (p.1 = true ↔ ∀ j, o.val ≤ j → j < p.2.val → ∀ x, m.val[j]? = some x → x.val.length < 65535))
  · rintro ⟨b, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    unfold dummy.short_loop.body
    have e : params.MAX_INPUT_LEN.val = 65535 := by simp [params.MAX_INPUT_LEN]
    dsimp only
    split
    · have hi : i.val < m.val.length := by scalar_tac
      step as ⟨v, hv⟩
      have ev : m.val[i.val]? = some v := by rw [hv]; simp [hi]
      split <;> simp only [bind_tc_ok] <;> step as ⟨j, hj⟩ <;>
        refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      · exact iff_of_false (by simp) fun a => by have := a i h0 (by omega) v ev; scalar_tac
      · refine h2.trans ⟨fun a k k1 k2 x hx => ?_, fun a k k1 k2 => a k k1 (by omega)⟩
        by_cases c : k = i.val
        · subst c; cases ev.symm.trans hx; scalar_tac
        · exact a k k1 (by omega) x hx
    · have hi : i.val = m.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine h2.trans ⟨fun a x hx => ?_, fun a k k1 _ x hx => a x ?_⟩
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
        rw [List.getElem?_drop] at hk
        exact a _ (by omega) (hi ▸ (List.getElem?_eq_some_iff.1 hk).1) x hk
      · refine List.mem_of_getElem? (i := k - o.val) ?_
        rwa [List.getElem?_drop, Nat.add_sub_cancel' k1]
  · exact ⟨le_rfl, ho, by simp; omega⟩

/-- The value of the tag under a key id. -/
noncomputable abbrev tagVal (kid : Digest) (t : E.S.H.Tag) := E.S.H.toH (E.H (.inl (.inl (.ht kid t))))

theorem tweak_val {α} (kid) (info : Slice U8) (f : phash.Tweak → α) (d : α) :
    (do let r ← phash.tweak E.cx kid info
        match r with
        | .Ok tw => .ok (f tw)
        | .Err _ => .ok d : Result α) ⦃ a =>
      (a = d ∧ ∀ t : E.S.H.Tag, bs info = t.1.1 → tagVal E (digestV kid) t = none) ∨
      ∃ tw, ∃ t : E.S.H.Tag, ∃ h, a = f tw ∧ bs info = t.1.1 ∧ tagVal E (digestV kid) t = some h ∧
        TwOf E.wf tw h ⦄ := by
  step with tweak_spec E as ⟨r, r1, r2⟩
  cases r with
  | Err e =>
    refine (WP.spec_ok _).2 (.inl ⟨rfl, fun t ht => ?_⟩)
    have := r2 t ht
    split at this
    · obtain ⟨_, h, _⟩ := this; cases h
    · assumption
  | Ok tw =>
    obtain ⟨t, ht⟩ := r1 tw rfl
    have := r2 t ht
    split at this
    · obtain ⟨_, e, h⟩ := this; cases e
      exact (WP.spec_ok _).2 (.inr ⟨_, t, _, rfl, ht, ‹_›, h.val, h.enc, h.hh⟩)
    · obtain ⟨_, e⟩ := this; cases e

theorem prepare_val (key) (info : Slice U8) (m : Slice (alloc.vec.Vec U8)) (o : Usize)
    (ho : o.val ≤ m.length) : dummy.prepare E.cx key info m o ⦃ r =>
      let lens := (m.val.drop o.val).map fun x => x.val.length
      let bad := lens.length ≠ E.P.nMain ∨ ∃ n ∈ lens, 65535 ≤ n
      (r = none ∧ (bad ∨ ∀ t : E.S.H.Tag, bs info = t.1.1 → tagVal E (digestV key.kid) t = none)) ∨
      ¬ bad ∧ ∃ tw, ∃ t : E.S.H.Tag, ∃ h, r = some tw ∧ bs info = t.1.1 ∧
        tagVal E (digestV key.kid) t = some h ∧ TwOf E.wf tw h ⦄ := by
  have := E.wf.num.nMain
  unfold dummy.prepare
  step as ⟨i, hi⟩
  split
  · exact (WP.spec_ok _).2 (.inl ⟨rfl, .inl (.inl (by simp; scalar_tac))⟩)
  step with short_spec m o ho as ⟨b, hb⟩
  split
  · rename_i c1 c2
    refine WP.spec_mono (tweak_val E key.kid info some none) fun r x => x.imp (.imp_right .inr) fun x => ⟨?_, x⟩
    rintro (a | ⟨n, hn, a⟩)
    · simp at a; scalar_tac
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      have := hb.1 c2 x hx; omega
  · rename_i c2
    refine (WP.spec_ok _).2 (.inl ⟨rfl, .inl (.inr ?_)⟩)
    have := mt hb.2 c2
    push Not at this
    obtain ⟨x, hx, a⟩ := this
    exact ⟨_, List.mem_map_of_mem hx, a⟩

theorem renew_val {key ck} (h : KeyOf E.wf E.N key ck) : dummy.renew E.cx key ⦃ k => E.KeyRep k ck ⦄ := by
  unfold dummy.renew
  simp only [clone_vec_eq core.clone.CloneU64 fun _ => rfl, bind_tc_ok]
  refine WP.spec_mono (expand_key_spec E _ _ _ (pk := ⟨digestV key.body.rho, ⟨ck.K.B, ck.K.U, ck.K.V⟩⟩)
    h.a ⟨rfl, h.b, h.u, h.v⟩) fun k x => ?_
  rw [h.kid] at x; exact x

omit [Hashing 𝒪] in
theorem attempt_fst {S : Suite} {Z : Seeding S} {H : ∀ q, S.cl.R q} {ck tag xs h x t o}
    (e : (Z.blindAttempt ck tag xs h x t).val H = some o) :
    o.map Prod.fst = (withCoins Z H ck tag h (Z.enc h (S.slotX x (Z.sel t)) t) (Z.prover t)).map Prod.fst := by
  unfold Seeding.blindAttempt at e
  dsimp only at e
  rcases hc : Z.enc h (S.slotX x (Z.sel t)) t with _ | c <;> rw [hc] at e
  · cases e; rfl
  rcases hp : Z.prover t with _ | r <;> rw [hp] at e
  · cases e; rfl
  simp only [Comp.val_bind, Option.bind_eq_some_iff] at e
  obtain ⟨π, e1, e2⟩ := e
  simp only [withCoins, Option.bind_some, e1, Option.join_some]
  cases π with
  | none => cases e2; rfl
  | some π => dsimp only [Option.bind_some] at e2 ⊢; split_ifs at e2 ⊢ <;> cases e2 <;> rfl

omit [Hashing 𝒪] in
theorem onTape_slots {P : Params} {C : Consts P} {N : Proofs P C.hashes} {H ck t h tp rq z}
    (e : Setting.onTape (N := N) H ck t h tp = some (rq, z)) :
    z = P.slots fun γ => C.gaussV C.ladW P.m (tp (.inr (.inl γ))) := by
  simp only [Setting.onTape, withCoins, Option.bind_eq_some_iff] at e
  obtain ⟨c, hc, -, -, _, -, e'⟩ := e
  split_ifs at e'; cases e'
  unfold Consts.enc at hc
  dsimp only at hc
  split_ifs at hc; cases hc; rfl

theorem blind_val {key ck} (hk : KeyOf E.wf E.N key ck) (info : Slice U8) {t : E.S.H.Tag}
    (ht : bs info = t.1.1) {tw h} (htw : TwOf E.wf tw h) :
    dummy.blind E.cx key info tw ⦃ r => Option.Rel (fun a b => bv a.1 = E.codec.req b.1 ∧
      a.1.length < 2 ^ 24 ∧ DmOf a.2 (ck.kid, t, b.1.ct, b.2)) r
      (Setting.onTape (fun q => E.H (.inl (.inr (.inl q)))) ck t h
        (E.C.blindTape hashFn (digestV (Array.repeat num(digestWords)#usize 0#u64)))) ⦄ := by
  have W := E.wf
  have A := W.num
  have smp := A.samplers
  simp only [Sample.samplersOk, Bool.and_eq_true, A.n, A.m, A.deg] at smp
  have oW : Sample.gaussOk (Sample.steps E.cx.s.lad_w) (E.P.m * E.P.N) = true := by tauto
  have kW : tags.X_W.val = 0x19 := by simp [tags.X_W]
  have um := usize_max_ge
  unfold dummy.blind
  step with renew_val E hk as ⟨k, hk'⟩
  step with fp_zero_spec W.fc as ⟨f, hf⟩
  step with alloc.vec.from_elem_spec (fp.Fp.Insts.CoreCloneClone num(limbs)#usize) f _ rfl as ⟨xi, hx, _⟩
  have hx' : Fps E.P.p xi.deref.val fun i => ((0 : Fin E.P.nMain → E.P.F) i)⁻¹ := by
    rw [deref_val, hx]; exact ⟨by simp [A.nMain], fun i _ => by simpa using hf⟩
  step with Blind.attempt_spec E (kid := ck.kid) (K := ck.K) hk' info ht (fun _ => ⟨[], by simp⟩)
    ⟨htw.val, htw.enc, htw.hh⟩ _ hx' as ⟨o, o', ho, rel⟩
  have e := (attempt_fst ho).trans (congrArg (fun c => Option.map Prod.fst (withCoins _ _ _ _ _ c _))
    (Setting.enc_zero ..))
  obtain ⟨g, hg⟩ : ∃ g, Setting.onTape (fun q => E.H (.inl (.inr (.inl q)))) ck t h
    (E.C.blindTape hashFn (digestV (Array.repeat num(digestWords)#usize 0#u64))) = g := ⟨_, rfl⟩
  replace e : o.map Prod.fst = g.map Prod.fst := e.trans (congrArg (Option.map Prod.fst) hg)
  rw [hg]
  cases rel with
  | none => cases g; exacts [(WP.spec_ok _).2 .none, nomatch e]
  | @some x b rel =>
    obtain _ | ⟨rq, z⟩ := g
    · cases e
    obtain rfl : b.1 = rq := Option.some.inj e
    step with len_m_spec W as ⟨lm, hlm⟩
    step with gaussian_blocks_spec W _ _ _ _ hlm A.ladW.1 (hlm ▸ oW) as ⟨w, hw, bw⟩
    rw [A.ladW.2, kW] at hw; rw [A.ladW.2] at bw
    rw [← deref_val] at hw bw
    step with ctx_slots_spec W _ hw (fun y hy => (bw y hy).trans_lt A.wMax) as ⟨gam, hgam⟩
    rw [clone_u8, bind_tc_ok]
    have l1 : x.ct.val.length = 8 * ctLen E.P := by
      rw [← length_bytesV, rel.ct, Ct.enc, length_bytes, length_ctWords]; rfl
    have l2 := ctLen_le W
    have l3 : x.proof.val.length ≤ 2 ^ 20 := rel.len
    step with words_to_bytes_spec' x.proof.deref x.ct (by simp only [Slice.length, alloc.vec.Vec.length, deref_val]; omega)
      as ⟨req, hreq⟩
    step as ⟨v, hv⟩
    rw [deref_val, rel.proof, rel.ct] at hreq
    refine .some ⟨hreq, ?_, hk.kid, by subst hv; exact ht, rel.ct, onTape_slots hg ▸ hgam⟩
    have := congrArg List.length hreq
    rw [length_bytesV, List.length_append, ← rel.ct, ← rel.proof, length_bytes, length_bytesV] at this
    simp only [alloc.vec.Vec.length, this, wordsV, List.length_map]; omega

theorem answer_val {d x} (h : DmOf (P := E.P) d x) : dummy.answer E.cx d ⦃ r => ∃ rs,
    (E.Z.lift (E.S.respond x.1 x.2.1 x.2.2.1 x.2.2.2)).val E.H = some rs ∧ bv r = E.codec.resp rs ∧
      r.length < 2 ^ 20 ⦄ := by
  unfold dummy.answer
  refine WP.spec_mono (respond_spec E _ _ _ _ x.2.1 x.2.2.1 (by rw [deref_val]; exact h.info)
    (by rw [deref_val]; exact h.ct) (by rw [deref_val]; exact h.z)) fun r ⟨rs, a, b⟩ =>
    ⟨rs, h.kid ▸ a, b, ?_⟩
  have := E.wf.num.small
  have e : ((rs.hc.map fun d => encD d).getD []).length ≤ num(digestBytes) := by
    cases rs.hc
    · exact Nat.zero_le _
    · exact (length_encD _).le
  have l := congrArg List.length b
  rw [length_bytesV, Consts.encResponse, List.length_append, Params.length_encFs] at l
  erw [show E.S.P.nMain = E.P.nMain from rfl] at l
  simp only [alloc.vec.Vec.length]; omega

open Classical in
/-- The verdict for the selector `sel`, with `hc` for the check hash. -/
noncomputable def verdictOf {S : Suite} (hc : (Fin S.P.nMain → S.P.F) → (Fin S.P.nGrp → S.P.F) → S.H.Dig)
    (z : S.P.Slot → S.P.F) (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) (r : S.Response) : Bool :=
  decide ((∀ i, r.y i ^ S.P.l = 1) ∧ r.hc = if S.P.nChk = 0 then none else some (hc r.y
    (S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map (S.delta z r)).getD 1)))

include wc wk in
theorem accepts_val {d x} (h : DmOf (P := E.P) d x) {src sel} (hs : SrcOf E.P src sel) (resp : Slice U8) :
    dummy.accepts E.cx d src resp ⦃ b => b = (partialInv E.codec.resp (bs resp)).any (verdictOf
      (fun y v => E.H (.inl (.inl (.hc x.1 x.2.1 x.2.2.1 y v)))) x.2.2.2 sel) ⦄ := by
  unfold dummy.accepts
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) _ _ (clone_u8 _) as ⟨xs, hx, _⟩
  simp only [clone_u8, clone_fp, bind_tc_ok]
  have := (E.refines.plays wc wk).finalize ⟨d.kid, d.info, xs, src, d.z, d.ct⟩
    ⟨x.1, x.2.1, fun _ => ⟨[], by simp⟩, x.2.2.1, sel, x.2.2.2⟩ resp ⟨h.kid, h.info,
      by simp [Env.InputsRep, hx, E.wf.num.nMain, bytesV]; rfl, hs, h.z, h.ct⟩
  unfold wFinalize at this
  rcases e : partialInv E.codec.resp (bs resp) with _ | r <;> erw [e] at this <;>
    rcases cases_of this with ⟨_, a, v⟩ | ⟨_, _, a, v, -⟩ <;> rw [a, bind_tc_ok, WP.spec_ok]
  · rfl
  · cases v
  · erw [E.val_finalize] at v
    refine (decide_eq_false fun c => ?_).symm
    cases (if_pos c).symm.trans (Option.some.inj v)
  · erw [E.val_finalize] at v
    refine (decide_eq_true (by_contra fun c => ?_)).symm
    cases (if_neg c).symm.trans (Option.some.inj v)

open Classical in
include wc in
theorem verified_val {key ck} (hk : E.KeyRep key ck) (info req : Slice U8) :
    dummy.verified E.cx key info req ⦃ b => b = true ↔ ∃ t r, partialInv E.codec.tag (bs info) = some t ∧
      partialInv E.codec.req (Final.cut (bs req)) = some r ∧ E.Accepts ck t r ⦄ := by
  have c := cut_val
  have l : (bs req).length = req.length := length_bytesV _
  unfold dummy.verified
  dsimp only
  split
  · rw [Final.cut, if_neg (by scalar_tac), partialInv_none.2 fun ⟨a, e⟩ => (short_codec E).req a e]
    simp
  rw [Final.cut, if_pos (by scalar_tac)]
  step with verify_request_spec E key hk as ⟨o, h1, h2⟩
  rcases o with _ | ⟨u, v⟩ <;> simp only [WP.spec_ok]
  · exact iff_of_false (by simp) fun ⟨t, r, a, b, x⟩ =>
      h2 rfl t r (partialInv_some a).symm (wc _) (partialInv_some b).symm x
  · obtain ⟨t, r, a, -, b, x, -⟩ := h1 u v rfl
    exact iff_of_true trivial ⟨t, r,
      (congrArg _ a).trans (partialInv_left (f := E.codec.tag) (fun _ _ h => Subtype.ext (Subtype.ext h)) t),
      (congrArg _ b).trans (partialInv_left (f := E.codec.req) (fun _ _ h => E.reqBytes_inj h) r), x⟩

theorem permit_val (r info : Slice U8) (len : Usize) : dummy.permit E.cx r info len ⦃ b =>
    b = true ↔ ∃ kid, ∃ t : E.S.H.Tag, bs r = kref E.C kid ∧ bs info = t.1.1 ∧ len.val < 65535 ∧
      (tagVal E kid t).isSome ⦄ := by
  have e : params.MAX_INPUT_LEN.val = 65535 := by simp [params.MAX_INPUT_LEN]
  have l : (bs r).length = r.length := length_bytesV _
  unfold dummy.permit params.REF_LEN
  dsimp only
  rw [bind_tc_ok]
  split
  · refine (WP.spec_ok _).2 (iff_of_false (by simp) fun ⟨kid, _, a, _⟩ => ?_)
    rw [a] at l; simp [kref] at l; scalar_tac
  have l49 : r.val.length = num(digestBytes + 1) := by scalar_tac
  obtain ⟨x, rest, hr⟩ := List.exists_cons_of_length_pos (l49 ▸ Nat.succ_pos _ : 0 < r.val.length)
  have hb : bs r = x.bv :: bytesV rest := by rw [bs, hr]; rfl
  step as ⟨y, hy⟩
  obtain rfl : y = x := by simpa [hr] using hy
  split
  · rename_i c
    refine (WP.spec_ok _).2 (iff_of_false (by simp) fun ⟨kid, _, a, _⟩ => ?_)
    rw [hb, kref, ← id_bv] at a
    simp [U8.bv_eq_imp_eq _ _ (List.cons.inj a).1] at c
  rename_i c
  obtain rfl : y = E.cx.s.id := UScalar.eq_of_val_eq (by simpa using c)
  split
  · exact (WP.spec_ok _).2 (iff_of_false (by simp) fun ⟨_, _, _, _, a, _⟩ => by scalar_tac)
  step as ⟨s, hs, _⟩
  have lr : rest.length = num(digestBytes) := by simpa [hr] using l49
  replace hs : s.val = rest := by rw [hs, hr]; simp [List.slice, lr]
  step with bytes_to_words_spec' as ⟨o, h1, h2⟩
  cases o with
  | none =>
    refine (WP.spec_ok _).2 (iff_of_false (by simp) fun ⟨kid, _, a, _⟩ => ?_)
    obtain ⟨_, c, -⟩ := h2 (List.ofFn kid) (by rw [hs]; exact (List.cons.inj (hb.symm.trans a)).2)
    cases c
  | some w =>
    have hw := h1 w rfl
    have lw : w.val.length = num(digestWords) := by
      have := congrArg List.length hw
      rw [length_bytes, length_bytesV, hs, lr] at this; simp [wordsV] at this; omega
    step with digest_at_spec w.deref (by simp [deref_val, lw]) as ⟨a, ha⟩
    have ek : bs r = kref E.C (digestV a) := by
      rw [hb, kref, ← id_bv, encD, ha, deref_val, List.take_of_length_le (by simp [wordsV, lw]), hw, hs]
    refine WP.spec_mono (tweak_val E a info (fun _ => true) false) ?_
    rintro b (⟨rfl, x⟩ | ⟨_, t, h, rfl, x, y, -⟩)
    · refine iff_of_false (by simp) fun ⟨kid, t, p, q, _, v⟩ => ?_
      cases encD_injective (List.cons.inj (p.symm.trans ek)).2
      simp [x t q] at v
    · exact iff_of_true rfl ⟨_, t, ek, x, by scalar_tac, by simp [y]⟩

end Sylvanite.Impl.Dummy
