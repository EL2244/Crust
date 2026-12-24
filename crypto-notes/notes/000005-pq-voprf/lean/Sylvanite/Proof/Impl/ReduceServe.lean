import Meta.Num
import Sylvanite.Proof.Impl.ReduceServeDefs
import Sylvanite.Proof.Impl.ProtoLoop
import Sylvanite.Proof.Impl.NizkList
/-! The two halves of a blind evaluation in the reduction. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash
section
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

omit [Hashing 𝒪] in
theorem bytesV_inj' {a b : List U8} (h : bytesV a = bytesV b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => U8.bv_eq_imp_eq _ _ e) h

theorem encoded_spec (h : Ctx.WF cx C) {a} {x : P.F} (ha : Fp.Rep P.p a x) :
    serve.encoded cx a ⦃ o => bytesV o.val = encF x ⦄ := by
  unfold serve.encoded
  apply WP.spec_mono (put_fp_spec h ha _ (by simp; scalar_tac))
  intro o ho; simpa [bytesV] using ho

theorem points_spec (h : Ctx.WF cx C) (sl : serve.Slots) {p} (hs : SlotsRep (P := P) sl p) {a} {x : P.F}
    (ha : Fp.Rep P.p a x) :
    serve.points cx sl a ⦃ o =>
      o.val.map (fun v => bytesV v.val) = List.ofFn fun j => encF (p.2 j / p.1 j + x) ⦄ := by
  have l1 := hs.1.len
  have l2 := hs.2.len
  have hn := h.num.small
  unfold serve.points serve.points_loop
  apply WP.spec_mono (ppush_loop _ (P.nMain + P.nChk)
    (fun j v => ∀ hj : j < P.nMain + P.nChk, bytesV v.val = encF (p.2 ⟨j, hj⟩ / p.1 ⟨j, hj⟩ + x)) _ ?_ ?_)
  · rintro r ⟨l, e, hl⟩
    replace e : r.val = List.ofFn l := by simpa using e
    rw [e, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => hl j j.2)
  · intro out j hj ho
    unfold serve.points_loop.body
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    have r2 := hs.2.rep ⟨j.val, hj⟩ (by simpa [l2] using hj)
    have r1 := hs.1.rep ⟨j.val, hj⟩ (by simpa [l1] using hj)
    rw [← hf] at r2; rw [← hf1] at r1
    step with fp_inv_spec h.fc r1 as ⟨f2, h2⟩
    step with fp_mul_spec h.fc r2 h2 as ⟨f3, h3⟩
    step with fp_add_spec h.fc h3 ha as ⟨f4, h4⟩
    step with encoded_spec h h4 as ⟨v, hv⟩
    have : out.val.length < Usize.max := by simp at ho; scalar_tac
    step as ⟨o1, ho1⟩
    step as ⟨j1, hj1⟩
    exact ⟨_, _, v, rfl, hj1, ho1, fun _ => by rw [hv, div_eq_mul_inv]⟩
  · intro out j hj
    unfold serve.points_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem symbols_spec (h : Ctx.WF cx C) (sl : serve.Slots) {p} (hs : SlotsRep (P := P) sl p)
    (a : Slice _) {x : P.Slot → P.F} (ha : Fps P.p a.val x) :
    serve.symbols cx sl a ⦃ o =>
      Fps P.p o.val fun j => if p.1 j = 0 then P.chi (p.2 j) else P.chi (p.1 j) * x j ⦄ := by
  have l1 := hs.1.len
  have l2 := hs.2.len
  have l3 := ha.len
  have hn := h.num.small
  unfold serve.symbols serve.symbols_loop
  apply WP.spec_mono (ppush_loop _ (P.nMain + P.nChk)
    (fun j v => ∀ hj : j < P.nMain + P.nChk, Fp.Rep P.p v (if p.1 ⟨j, hj⟩ = 0 then P.chi (p.2 ⟨j, hj⟩)
      else P.chi (p.1 ⟨j, hj⟩) * x ⟨j, hj⟩)) _ ?_ ?_)
  · rintro r ⟨l, e, hl⟩
    replace e : r.val = List.ofFn l := by simpa using e
    exact ⟨by simp [e], fun i hi => by simpa [e] using hl i i.2⟩
  · intro out j hj ho
    unfold serve.symbols_loop.body
    dsimp only
    rw [if_pos (by scalar_tac)]
    have : out.val.length < Usize.max := by simp at ho; scalar_tac
    step as ⟨f, hf⟩
    have r1 := hs.1.rep ⟨j.val, hj⟩ (by simpa [l1] using hj)
    rw [← hf] at r1
    step with fp_is_zero_spec h.fc r1 as ⟨i, hi⟩
    split
    · have z : p.1 ⟨j.val, hj⟩ = 0 := by by_contra c; rw [if_neg c] at hi; scalar_tac
      simp only [bind_assoc_eq]
      step as ⟨f1, hf1⟩
      have r2 := hs.2.rep ⟨j.val, hj⟩ (by simpa [l2] using hj)
      rw [← hf1] at r2
      step with chi_spec h r2 as ⟨f2, h2⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      exact ⟨_, _, f2, rfl, hj1, ho1, fun _ => by rwa [if_pos z]⟩
    · have z : p.1 ⟨j.val, hj⟩ ≠ 0 := by intro c; rw [if_pos c] at hi; scalar_tac
      simp only [bind_assoc_eq]
      step with chi_spec h r1 as ⟨f1, h1⟩
      step as ⟨f2, hf2⟩
      have r3 := ha.rep ⟨j.val, hj⟩ (by simpa [l3] using hj)
      rw [← hf2] at r3
      step with fp_mul_spec h.fc h1 r3 as ⟨f3, h3⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      exact ⟨_, _, f3, rfl, hj1, ho1, fun _ => by rwa [if_neg z]⟩
  · intro out j hj
    unfold serve.symbols_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

omit [Hashing 𝒪] in
theorem count_spec (t : trie.Trie U128) (k : Slice U8) :
    serve.count t k ⦃ n => n.val = ((Trie.look t k.val).map (·.val)).getD 0 ⦄ := by
  unfold serve.count
  step as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

omit [Hashing 𝒪] in
theorem shift_eq {y : P.F} {hv k₁ : Fin P.e → P.F} (hy : ∀ b, y = hv b) :
    y * ∑ b, k₁ b = hv ⬝ᵥ k₁ := by
  rw [Finset.mul_sum, dotProduct]; exact Finset.sum_congr rfl fun b _ => by rw [hy b]

theorem encF_parse (h : Ctx.WF cx C) (b : Slice U8) :
    cx.fc.from_bytes b ⦃ r => ∀ x : P.F, bytesV b.val = encF x → ∃ a, r = some a ∧ Fp.Rep P.p a x ⦄ := by
  apply WP.spec_mono (from_bytes_spec h.fc b)
  intro r hr x e
  have v := bytesVal_of_encF h.p_le e
  have l : b.val.length = num(fpBytes) := by rw [← length_bytesV, e, length_encF]
  rw [if_pos ⟨by rw [h.nbytes, l], v ▸ ZMod.val_lt _⟩, v, ZMod.natCast_zmod_val] at hr
  exact hr

end

variable (E : Env)

theorem reply_spec (kid) (info ct : Slice U8) (z : Slice _) (tag : E.S.H.Tag) (c : E.P.Ct)
    {f : E.P.Slot → E.P.F} (hi : bytesV info.val = tag.1.1) (hc : bytesV ct.val = c.enc)
    (hz : Fps E.P.p z.val f) :
    serve.reply E.cx kid info ct z ⦃ r => ∃ rs,
      (E.Z.lift (E.S.respondSym (digestV kid) tag c f)).val E.H = some rs ∧
      bytesV r.val = E.C.encResponse E.N rs ⦄ := by
  have h := E.wf
  have hs := h.num.small
  have h1 := h.num.nMain
  have h2 := h.num.slots
  have hl := hz.len
  unfold serve.reply
  step as ⟨s, s1, s2⟩
  step with put_fps_spec h s (alloc.vec.Vec.new U8) (hz.mains (by rw [s1, h1])) (by omega) (by simp) as ⟨y, hy⟩
  replace hy : bytesV y.val = encFs fun i => f (E.P.main i) := by simpa [bytesV] using hy
  have l := congrArg List.length hy
  rw [length_bytesV, length_encFs] at l
  rw [Seeding.val_lift]
  unfold Suite.respondSym
  split
  · have hn : ¬ E.S.P.nChk = 0 := by show ¬ E.P.nChk = 0; scalar_tac
    rw [clone_u8, bind_tc_ok]
    step with ctx_folds_spec h z hz as ⟨u, hu⟩
    step with put_fps_spec h u.deref y (by rwa [deref_val]) (nGrp_le h) (by scalar_tac) as ⟨yz, hyz⟩
    step with check_spec h as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with words_to_bytes_spec' s y (by scalar_tac) as ⟨o, ho⟩
    refine ⟨_, (congrArg _ (if_neg hn)).trans rfl, ?_⟩
    rw [ho, hy, hs, Array.val_to_slice, wordsV_digest, ha, deref_val, hyz, hy, hi, hc]
    exact congrArg (fun d => _ ++ encD d) (E.eqs.hc ..).symm
  · have hn : E.S.P.nChk = 0 := by show E.P.nChk = 0; scalar_tac
    simp only [WP.spec_ok]
    exact ⟨_, (congrArg _ (if_pos hn)).trans rfl, hy.trans (List.append_nil _).symm⟩

theorem Env.ct_le {req : Slice U8} {rq : E.S.Request} (hr : bytesV req.val = E.reqBytes rq) :
    8 * ctLen E.P ≤ req.val.length := by
  have l := congrArg List.length hr
  rw [length_bytesV, E.reqBytes_eq, length_bytes, List.length_append] at l
  have l' := length_ctWords (P := E.P) rq.ct
  rw [l, ← l']; omega

theorem seen_key_spec (info req : Slice U8) (tag : E.S.H.Tag) (rq : E.S.Request)
    (hi : bytesV info.val = tag.1.1) (hr : bytesV req.val = E.reqBytes rq) :
    serve.seen_key E.cx info req ⦃ k => bytesV k.val = Ct.enc (P := E.P) rq.ct ++ tag.1.1 ⦄ := by
  have h := E.wf
  have l := E.ct_le hr
  have l3 := ctLen_le h
  have li : info.val.length < 65535 := by rw [← length_bytesV, hi]; exact tag.1.2
  unfold serve.seen_key
  step with ct_words_spec h as ⟨nw, hnw⟩
  step as ⟨i, hi'⟩
  step as ⟨s, hs1, ls1⟩
  have pre : bytesV s.val = Ct.enc (P := E.P) rq.ct := by
    rw [hs1, bytesV_prefix, hr, hi', hnw]
    exact E.take_reqBytes rq
  step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) s as ⟨k, hk⟩
  apply WP.spec_mono (extend8_spec k info (by rw [hk]; scalar_tac))
  intro r e
  rw [e, hk, ← pre, ← hi]; simp [bytesV]

variable {E} {X : E.S.OwnExt} {view} (I : E.ExtLink X view) {s : serve.State} {k : E.S.Pub}
  {k₁ : Fin E.P.e → E.P.F} {t : Cost.St E.S}

/-- What `open` has found out about an accepted request. -/
structure Opened (X : E.S.OwnExt) (k : E.S.Pub) (t : Cost.St E.S) (tag : E.S.H.Tag)
    (rq : E.S.Request) (h : Fin E.P.e → E.P.F) (p : (E.P.Slot → E.P.F) × (E.P.Slot → E.P.F)) : Prop where
  toH : E.S.H.toH (E.H (.inl (.inl (.ht k.kid tag)))) = some h
  ver : (E.N.cl.verify ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val (fun q => E.H (.inl (.inr (.inl q)))) =
    some true
  ext : ∃ w, (X.run t.2.2 ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val
    (fun q => E.H (.inl (.inr (.inl q)))) = some w ∧
    p = (t.2.1 tag rq.ct).getD (w.mu, w.gamma k.full rq.ct)

theorem clone_fp (v : alloc.vec.Vec (fp.Fp num(limbs)#usize)) :
    alloc.vec.CloneVec.clone (fp.Fp.Insts.CoreCloneClone num(limbs)#usize) v = .ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := (fp.Fp.Insts.CoreCloneClone num(limbs)#usize).clone) (s := v.slice) (fun _ _ => rfl))
  rw [e, bind_tc_ok]

theorem open_spec (hs : E.StRep I.Ix s k k₁ t) (info req : Slice U8) :
    serve.open E.cx s info req ⦃ o => match o with
      | none => ∀ (tag : E.S.H.Tag) (rq : E.S.Request), bytesV info.val = tag.1.1 → E.nz.wfCl rq.π →
          bytesV req.val = E.reqBytes rq → ¬ E.Accepts ⟨k.kid, k.full⟩ tag rq
      | some (sl, pts) => ∃ tag rq h p, bytesV info.val = tag.1.1 ∧ bytesV req.val = E.reqBytes rq ∧
          Opened X k t tag rq h p ∧ SlotsRep (P := E.P) sl p ∧
          pts.val.map (fun v => bytesV v.val) = List.ofFn fun j => encF (p.2 j / p.1 j + h ⬝ᵥ k₁) ⦄ := by
  have h := E.wf
  unfold serve.open params.MAX_INPUT_LEN
  simp only [bind_tc_ok]
  split
  · refine (WP.spec_ok _).2 fun tag _ e => ?_
    have := tag.1.2; rw [← e, length_bytesV] at this; scalar_tac
  step with verify_request_spec E s.key hs.key as ⟨o, h1, h2⟩
  cases o with
  | none => exact (WP.spec_ok _).2 (h2 rfl)
  | some p =>
  obtain ⟨u, v⟩ := p
  obtain ⟨tag, rq, hi, wf, hr, ⟨hv, a1, a2⟩, hu, hv'⟩ := h1 u v rfl
  dsimp only
  step with tweak_spec E as ⟨r, _, r2⟩
  have := r2 tag hi
  rw [hs.key.kid, a1] at this
  obtain ⟨tw, rfl, htw⟩ := this
  obtain ⟨y, hy, hy'⟩ := htw.val
  dsimp only
  step with fp_mul_spec h.fc hy hs.k1 as ⟨sh, hsh⟩
  rw [shift_eq hy'] at hsh
  step with seen_key_spec E info req tag rq hi hr as ⟨key, hkey⟩
  step as ⟨o1, ho1⟩
  have hrel := hs.seen tag rq.ct key.val hkey
  rw [Trie.dval] at ho1
  rw [← ho1] at hrel
  cases o1 with
  | none =>
    have hn : t.2.1 tag rq.ct = none := by cases e : t.2.1 tag rq.ct; rfl; rw [e] at hrel; cases hrel
    dsimp only
    step with I.witness s ⟨k.kid, k.full⟩ t.2.2 info req tw u.deref v.deref tag hv rq hs.key hs.index hi htw hr a2
      (by rwa [deref_val]) (by rwa [deref_val]) as ⟨sl, w, o2, e, hw, hsl⟩
    subst e
    dsimp only
    step with points_spec h sl hsl hsh as ⟨pts, hp⟩
    exact ⟨tag, rq, hv, _, hi, hr, ⟨a1, a2, w, hw, by rw [hn]; rfl⟩, hsl, hp⟩
  | some sl =>
    obtain ⟨p, e, hsl⟩ : ∃ p, t.2.1 tag rq.ct = some p ∧ SlotsRep (P := E.P) sl p := by
      cases e : t.2.1 tag rq.ct <;> rw [e] at hrel <;> cases hrel; exact ⟨_, rfl, ‹_›⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (I.det t.2.2 ⟨k.kid, tag, hv, rq.ct⟩ k.full rq.π
      fun q => E.H (.inl (.inr (.inl q))))
    dsimp only
    step with points_spec h sl hsl hsh as ⟨pts, hp⟩
    simp only [clone_fp, bind_tc_ok, WP.spec_ok]
    exact ⟨tag, rq, hv, p, hi, hr, ⟨a1, a2, w, hw, by rw [e]; rfl⟩, hsl, hp⟩

open Classical in
theorem close_spec {Ix} (hs : E.StRep Ix s k k₁ t) (info req ans : Slice U8) (sl : serve.Slots)
    (tag : E.S.H.Tag) (rq : E.S.Request) {p} {a : E.P.Slot → E.P.F} (hi : bytesV info.val = tag.1.1)
    (hr : bytesV req.val = E.reqBytes rq) (hsl : SlotsRep (P := E.P) sl p)
    (ha : bytesV ans.val = encFs a) (hc : t.1 tag.1.1 < 2 ^ 64) :
    serve.close E.cx s info req sl ans ⦃ s' y => ∃ r,
      (E.Z.lift (E.S.respondSym k.kid tag rq.ct fun j =>
        if p.1 j = 0 then E.P.chi (p.2 j) else E.P.chi (p.1 j) * a j)).val E.H = some r ∧
      bytesV y.val = E.C.encResponse E.N r ∧
      E.StRep Ix s' k k₁ (Function.update t.1 tag.1.1 (t.1 tag.1.1 + 1),
        fun t' c => if t' = tag ∧ c = rq.ct then some p else t.2.1 t' c, t.2.2) ⦄ := by
  have h := E.wf
  have l := E.ct_le hr
  have l3 := ctLen_le h
  have la : ans.val.length = num(fpBytes) * (E.P.nMain + E.P.nChk) := by rw [← length_bytesV, ha, length_encFs]
  have li : info.val.length < 65535 := by rw [← length_bytesV, hi]; exact tag.1.2
  unfold serve.close params.MAX_INPUT_LEN
  simp only [bind_tc_ok]
  rw [if_neg (by scalar_tac)]
  step with get_fps_spec h ans _ h.num.slots (by simp [la]) as ⟨o, _, ho⟩
  obtain ⟨av, rfl, hav⟩ := ho a (by rw [← ha, List.take_of_length_le (by rw [length_bytesV, la])])
  dsimp only
  step with ct_words_spec h as ⟨nw, hnw⟩
  step as ⟨i, hi'⟩
  step as ⟨s1, hs1, ls1⟩
  have pre : bytesV s1.val = Ct.enc (P := E.P) rq.ct := by
    rw [hs1, bytesV_prefix, hr, hi', hnw]
    exact E.take_reqBytes rq
  step with symbols_spec h sl hsl av.deref (by rwa [deref_val]) as ⟨c, hc'⟩
  step with reply_spec E s.key.kid info s1 c.deref tag rq.ct hi pre (by rwa [deref_val]) as ⟨r, y, r1, r2⟩
  step with count_spec as ⟨n, hn⟩
  rw [hs.cnt, hi] at hn
  step as ⟨n1, hn1⟩
  step with seen_key_spec E info req tag rq hi hr as ⟨key, hkey⟩
  step with Trie.set_spec _ _ _ hs.seenOk as ⟨sn, sn1, sn2⟩
  step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) info as ⟨iv, hiv⟩
  step with Trie.set_spec _ _ _ hs.cntOk as ⟨cn, cn1, cn2⟩
  rw [hs.key.kid] at r1
  refine ⟨r, r1, r2, hs.key, hs.k1, hs.index, sn1, fun t' c' key' e => ?_, fun key' v e => ?_, cn1, fun key' => ?_⟩
  · dsimp only
    rw [sn2]
    by_cases c : key' = key.val
    · subst c
      obtain ⟨e1, e2⟩ := List.append_inj (e.symm.trans hkey) (by unfold Ct.enc; rw [length_bytes, length_bytes, length_ctWords]; exact congrArg _ (length_ctWords _).symm)
      rw [if_pos rfl, if_pos ⟨Subtype.ext (Subtype.ext e2), Ct.enc_injective e1⟩]
      exact .some hsl
    · rw [if_neg c, if_neg]
      · exact hs.seen _ _ _ e
      · rintro ⟨rfl, rfl⟩; exact c (bytesV_inj' (e.trans hkey.symm))
  · rw [sn2] at e
    split at e
    · cases e; exact ⟨hsl.1.len, hsl.2.len⟩
    · exact hs.slots _ _ e
  · dsimp only
    rw [cn2, hiv]
    by_cases c : key' = info.val
    · subst c; rw [if_pos rfl, hi, Function.update_self]; simp [hn1, hn]
    · rw [if_neg c, Function.update_of_ne, hs.cnt]
      exact fun e => c (bytesV_inj' (e.trans hi.symm))

end Sylvanite.Impl
