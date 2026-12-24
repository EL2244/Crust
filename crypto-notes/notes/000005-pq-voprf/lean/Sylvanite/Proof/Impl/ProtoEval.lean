import Meta.Num
import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! Direct evaluation and evaluation-only keys. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

theorem length_header {P : Params} (C : Consts P) : C.header.length = 2 := rfl

theorem putEk_spec (E : Env) : E.PutEkSpec := by
  intro ek kid k hk
  have h := E.wf
  have he := h.num.small.2.2.2.2.1
  have hl := hk.k.len
  have hm : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold server.put_ek
  step with header_spec h as ⟨o, ho⟩
  have lo : o.length = 2 := by simpa [length_bytesV, length_header] using congrArg List.length ho
  simp only [lift, bind_tc_ok]
  step with words_to_bytes_spec' as ⟨o1, h1⟩
  rw [ho, Array.val_to_slice, wordsV_digest, hk.kid] at h1
  unfold server.put_ek_loop
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec U8 × Usize) => E.P.e + 1 - x.2.val)
    (fun x => x.2.val ≤ E.P.e + 1 ∧
      bytesV x.1.val = E.C.header ++ encD kid ++ ((List.ofFn k).take x.2.val).flatMap encF)
  · rintro ⟨out, b⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold server.put_ek_loop.body
    dsimp only
    split
    · have hb : b.val < E.P.e + 1 := by scalar_tac
      step as ⟨f, hf⟩
      have hr := hk.k.rep ⟨b.val, hb⟩ (by simpa [hl] using hb)
      rw [← hf] at hr
      have lo : out.length ≤ 200 := by
        have := congrArg List.length a2
        rw [length_bytesV, List.length_append, List.length_append, length_encD, length_header,
          List.length_flatMap] at this
        simp only [length_encF, List.map_const', List.sum_replicate, List.length_take,
          List.length_ofFn, smul_eq_mul] at this
        show out.val.length ≤ _
        omega
      step with put_fp_spec h hr as ⟨o2, h2⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [h2, a2, hb1, List.take_succ_eq_append_getElem (by simpa using hb)]
      simp only [List.flatMap_append, List.getElem_ofFn, List.flatMap_singleton, List.append_assoc]
    · have hb : b.val = E.P.e + 1 := by scalar_tac
      rw [WP.spec_ok]
      dsimp only
      rw [a2, hb, List.take_of_length_le (by simp)]; rfl
  · exact ⟨by simp, by simpa [encD] using h1⟩

theorem loadEk_spec (E : Env) : E.LoadEkSpec := by
  intro b
  have h := E.wf
  have he := h.num.small.2.2.2.2.1
  have ht := h.num.tau
  have len : ∀ kid k, (E.C.encEk kid k).length = num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1) := by
    intro kid k
    simp only [Consts.encEk, List.length_append, length_header, length_encD, length_encFs]
  unfold server.load_ek params.DIGEST_BYTES params.FP_BYTES
  step as ⟨o, ho⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · rw [WP.spec_ok]
    refine ⟨by simp [IsOk], fun kid k e => ?_⟩
    have := congrArg List.length e
    rw [len, length_bytesV] at this
    exfalso; scalar_tac
  have lb : b.val.length = num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1) := by scalar_tac
  step with header_ok_spec h as ⟨c, hc⟩
  split; swap
  · rw [WP.spec_ok]
    refine ⟨by simp [IsOk], fun kid k e => ?_⟩
    exfalso
    rw [e] at hc
    simp_all [Consts.encEk, Consts.header]
  have hh : (bytesV b.val).take 2 = E.C.header := hc.1 ‹_›
  step as ⟨s, s1, s2⟩
  have es : bytesV s.val = ((bytesV b.val).drop 2).take num(digestBytes) := by
    simp [s1, bytesV, List.slice, ho, List.map_take, List.map_drop]
  have cut : ∀ kid k, bytesV b.val = E.C.encEk kid k →
      bytesV s.val = encD kid ∧ (bytesV b.val).drop num(digestBytes + 2) = encFs k := by
    intro kid k e
    rw [es, e, Consts.encEk, List.append_assoc]
    constructor
    · rw [List.drop_left' (length_header _), List.take_left' (length_encD _)]
    · rw [← List.append_assoc, List.drop_left' (by simp [length_header, length_encD])]
  step with bytes_to_words_spec' as ⟨w, w1, w2⟩
  cases w with
  | none =>
    rw [WP.spec_ok]
    refine ⟨by simp [IsOk], fun kid k e => ?_⟩
    obtain ⟨_, c, -⟩ := w2 _ (cut kid k e).1
    cases c
  | some kw =>
    have w1 := w1 kw rfl
    have lw : kw.val.length = num(digestWords) := by
      have := congrArg List.length w1
      rw [Hash.length_bytes, length_bytesV] at this
      simp only [wordsV, List.length_map] at this
      scalar_tac
    dsimp only
    step as ⟨s', t1, t2⟩
    have es' : (bytesV s'.val).take (num(fpBytes) * (E.P.e + 1)) = (bytesV b.val).drop num(digestBytes + 2) := by
      simp [t1, bytesV, List.slice, ho, List.map_take, List.map_drop, List.take_take, lb]
    step with get_fps_spec h s' _ ht (by scalar_tac) as ⟨g, g1, g2⟩
    rw [es'] at g1 g2
    cases g with
    | none =>
      rw [WP.spec_ok]
      refine ⟨by simp [IsOk], fun kid k e => ?_⟩
      obtain ⟨_, c, -⟩ := g2 _ (cut kid k e).2
      cases c
    | some kv =>
      dsimp only
      step with digest_at_spec kw.deref (by simp [deref_val, lw]) as ⟨a, ha⟩
      rw [deref_val, List.take_of_length_le (by simp [wordsV, lw])] at ha
      have ea : encD (digestV a) = bytesV s.val := by rw [encD, ha, w1]
      constructor
      · intro _
        obtain ⟨x, -, hx⟩ := g1 kv rfl
        refine ⟨digestV a, x, ?_⟩
        rw [Consts.encEk, ea, es, ← hx, ← hh, List.append_assoc,
          show (bytesV b.val).drop num(digestBytes + 2) = ((bytesV b.val).drop 2).drop num(digestBytes) by simp,
          List.take_append_drop, List.take_append_drop]
      · intro kid k e
        obtain ⟨c1, c2⟩ := cut kid k e
        obtain ⟨_, c, hv⟩ := g2 _ c2
        cases c
        exact ⟨_, rfl, List.ofFn_injective (bytes_inj (ea.trans c1)), hv⟩

theorem val_prf' (S : Suite) (H : ∀ q, S.R q) (kid k tag x) :
    (S.prf kid k tag x).val H = some ((S.H.toH (H (.inl (.ht kid tag)))).bind fun h =>
      let p := S.H.toX (H (.inl (.h1 kid tag x)))
      if p = 0 ∨ S.P.tagKey k h + p = 0 then none else
        some (H (.inl (.h2 kid tag x (S.P.chi (S.P.tagKey k h + p)))))) := by
  unfold Suite.prf
  simp only [Comp.val_bind, Suite.val_hash, Option.bind_some]
  cases S.H.toH (H (.inl (.ht kid tag))) with
  | none => rfl
  | some h =>
    simp only [Comp.val_bind, Suite.val_hash, Option.bind_some]
    split_ifs <;> rfl

theorem val_prf (E : Env) (kid : Digest) (k) (tag : E.S.H.Tag) (x : Short) :
    (E.Z.lift (E.S.prf kid k tag x)).val E.H = some
      ((E.S.H.toH (E.H (.inl (.inl (.ht kid tag))))).bind fun h =>
        let p := pointOf E.C kid tag.1.1 x.1
        if p = 0 ∨ E.P.tagKey k h + p = 0 then none else
          some (E.C.hf hashFn 2 0 [encD kid, tag.1.1, x.1, encF (E.P.chi (E.P.tagKey k h + p))])) := by
  have e : E.S.H.toX (E.H (.inl (.inl (.h1 kid tag x)))) = pointOf E.C kid tag.1.1 x.1 :=
    congrArg (Consts.wideP E.P) (E.eqs.h1 kid tag x)
  refine (Seeding.val_lift _ _).trans ((val_prf' E.S _ kid k tag x).trans ?_)
  rw [← e]
  refine congrArg some (congrArg (Option.bind _) (funext fun h => ?_))
  exact congrArg (fun o => ite _ none (some o)) (E.eqs.h2 kid tag x _)

theorem tag_key_spec {cx : params_ctx.Ctx} {P : Params} {C : Consts P} (h : Ctx.WF cx C)
    (kv : alloc.vec.Vec _) {k : P.Blk → P.F} (hk : Fps P.p kv.val k) (hv : Fin P.e → P.F) {a z}
    {y x : P.F} (hy : Fp.Rep P.p a y) (hy' : ∀ b, y = hv b) (hz : Fp.Rep P.p z (k 0 + x)) :
    (if cx.s.tau = 2#usize then do
        let f1 ← kv.index_usize 1#usize
        let f2 ← cx.fc.mul a f1
        cx.fc.add z f2
      else Result.ok z) ⦃ z1 => Fp.Rep P.p z1 (P.tagKey k hv + x) ⦄ := by
  have he := h.num.small.2.2.2.2.1
  have ht := h.num.tau
  have hl := hk.len
  have e : P.tagKey k hv = k 0 + ∑ i, hv i * k i.succ := by
    simp [Params.tagKey, Params.mult, dotProduct, Fin.sum_univ_succ]
  split
  · have e1 : P.e = 1 := by scalar_tac
    step as ⟨f1, hf1⟩
    have h1 := hk.rep ⟨1, by omega⟩ (by simp [hl, e1])
    have h1' : Fp.Rep P.p f1 (k ⟨1, by omega⟩) := by rw [hf1]; exact h1
    step with fp_mul_spec h.fc hy h1' as ⟨m, hm⟩
    apply WP.spec_mono (fp_add_spec h.fc hz hm)
    intro r hr
    rw [e, Finset.sum_eq_single ⟨0, by omega⟩ (fun b _ c => absurd (Fin.ext (by omega)) c)
      (by simp), ← hy', add_right_comm]
    exact hr
  · have e0 : P.e = 0 := by scalar_tac
    have : IsEmpty (Fin P.e) := by rw [e0]; infer_instance
    rw [WP.spec_ok, e, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hz

theorem evaluate_spec (E : Env) : E.EvaluateSpec := by
  intro ek kid k info input hk
  have h := E.wf
  have he := h.num.small.2.2.2.2.1
  have ht := h.num.tau
  have hl := hk.k.len
  obtain rfl := hk.kid
  simp only [Computes]
  unfold server.evaluate
  step with tweak_spec E as ⟨r, r1, r2⟩
  cases r with
  | Err e =>
    rw [WP.spec_ok]
    refine ⟨by simp [IsOk], fun tag x e1 e2 => ⟨_, val_prf E _ k tag x, ?_⟩⟩
    have := r2 tag e1
    split at this
    · simp at this
    · next hn => rw [hn]; trivial
  | Ok tw =>
    obtain ⟨tag, et⟩ := r1 tw rfl
    have uniq : ∀ tag' : E.S.H.Tag, bytesV info.val = tag'.1.1 → tag' = tag := fun t e =>
      Subtype.ext (Subtype.ext (e.symm.trans et))
    have := r2 tag et
    split at this; swap; · simp at this
    rename_i hv hh
    obtain ⟨_, c, ⟨y, hy, hy'⟩, -, -⟩ := this
    cases c
    dsimp only
    step with hpoint_spec h as ⟨r', hr⟩
    rw [et] at hr
    split_ifs at hr with c
    · obtain ⟨a, rfl, ha⟩ := hr
      dsimp only
      step as ⟨f, hf⟩
      have h0 := hk.k.rep 0 (by simp [hl])
      simp only [Fin.val_zero] at h0
      rw [← hf] at h0
      step with fp_add_spec h.fc h0 ha as ⟨z, hz⟩
      have hz1 := tag_key_spec h ek.k hk.k hv hy hy' hz
      step with hz1 as ⟨z1, h1⟩
      step with fp_is_zero_spec h.fc h1 as ⟨i, hi⟩
      step as ⟨i', hi'⟩
      subst hi'
      split
      · rw [WP.spec_ok]
        refine ⟨by simp [IsOk], fun t x e1 e2 => ⟨_, val_prf E _ k t x, ?_⟩⟩
        obtain rfl := uniq t e1
        rw [hh, Option.bind_some, ← e2, if_pos]; · trivial
        right; by_contra c'
        rw [if_neg c'] at hi; scalar_tac
      · step with chi_spec h h1 as ⟨f1, hf1⟩
        step with output_spec h _ _ _ hf1 as ⟨o, ho⟩
        refine ⟨fun _ => ⟨tag, ⟨_, (length_bytesV input.val).trans_lt c.1⟩, et, rfl⟩,
          fun t x e1 e2 => ⟨_, val_prf E _ k t x, ?_⟩⟩
        obtain rfl := uniq t e1
        rw [hh, Option.bind_some, ← e2, if_neg]
        · show _ = _
          rw [ho, e1]
        · rintro (c' | c')
          · exact c.2 c'
          · rw [if_pos c'] at hi; scalar_tac
    · obtain ⟨e, rfl⟩ := hr
      dsimp only
      rw [WP.spec_ok]
      refine ⟨by simp [IsOk], fun t x e1 e2 => ⟨_, val_prf E _ k t x, ?_⟩⟩
      obtain rfl := uniq t e1
      rw [hh, Option.bind_some, ← e2, if_pos]; · trivial
      left; by_contra c'
      refine c ⟨?_, c'⟩
      have := x.2
      rwa [← e2, length_bytesV] at this

end Sylvanite.Impl
