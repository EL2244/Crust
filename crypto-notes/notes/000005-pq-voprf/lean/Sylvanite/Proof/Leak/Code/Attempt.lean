import Sylvanite.Proof.Leak.Code.Tweak
import Sylvanite.Proof.Math.Leak.Results
/-! client.rs: what the attempts of Blind show. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Impl.Blind Params Spec.Sample Hash Words Classical
open Leak (Dec.loop_spec firstL)

theorem words_attempt {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} (hL : L.Ok)
    (H : ∀ q, N.cl.R q) {ck tag h xs t c} (hc : C.enc N h xs t = some c)
    (det : ∀ r, ((N.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r).val H).isSome) :
    wordsOf H (Leak.attempt L ck tag h xs t) =
      [[0], flat3 fun γ a i => ((c.ct ck.K).cu γ a i).val, flat3 fun γ a i => ((c.ct ck.K).cv γ a i).val] ++
      (L.coinsCl (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))).word ++ ((C.seeding N).prover t).elim [] fun r =>
        wordsOf H (L.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r) ++
          if ((N.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r).val H).join.isSome
          then bit (c.wit.Short ck.K h (c.ct ck.K)) else []) := by
  unfold Leak.attempt
  simp only [hc]
  cases (C.seeding N).prover t with
  | none => simp [wordsOf]
  | some r =>
    have e := (congrArg (Comp.val H) (hL.cl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r)).symm.trans
      (Comp.val_map ..)
    have d := det r
    rw [e] at d
    obtain ⟨⟨l, o⟩, ho⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ d)
    rw [ho] at e
    simp only [wordsOf, Option.elim_some, e, Comp.val_bind, ho, Option.bind_some, Option.map_some, Option.join_some]
    cases o <;> simp

theorem attempt_dec (E : Env) {L : E.N.Shows} (hL : L.Ok) (hN : NizkShows E.nz L) {key} {kid : Digest}
    {K : E.P.FullKey} (hk : E.KeyRep key ⟨kid, K⟩)
    (info : Slice U8) {tag : E.S.H.Tag} (ht : bytesV info.val = tag.1.1) {tw h}
    (htw : E.TweakRep tw h) (xinv : Slice _) {x : Fin E.P.nMain → E.P.F}
    (hx : Fps E.P.p xinv.val fun i => (x i)⁻¹) (σ) :
    Leak.Of.sylvanite_core.client.attempt.dec E.cx key info tw xinv σ ⦃ d =>
      d = wordsOf (fun q => E.H (.inl (.inr (.inl q)))) (Leak.attempt L ⟨kid, K⟩ tag h
        (E.S.slotX x (E.Z.sel (E.C.blindTape hashFn (digestV σ)))) (E.C.blindTape hashFn (digestV σ))) ⦄ := by
  have W := E.wf
  have A := W.num
  have hz := W.rg.zq
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := A.small
  have smp := A.samplers
  simp only [Sample.samplersOk, Bool.and_eq_true, A.n, A.m, A.deg] at smp
  have oR : Sample.gaussOk (Sample.steps E.cx.s.lad_r) (E.P.n * E.P.N) = true := by tauto
  have oW : Sample.gaussOk (Sample.steps E.cx.s.lad_w) (E.P.m * E.P.N) = true := by tauto
  have o1 : Sample.gaussOk (Sample.steps E.cx.s.lad_y1) E.cx.s.j1.val = true := by tauto
  have o2 : Sample.gaussOk (Sample.steps E.cx.s.lad_y2) E.cx.s.j2.val = true := by tauto
  clear smp
  have kW : tags.X_W.val = 0x19 := by simp [tags.X_W]
  have kR : tags.X_R.val = 0x1b := by simp [tags.X_R]
  have kE : tags.X_E.val = 0x1c := by simp [tags.X_E]
  have kY : tags.X_Y.val = 0x1d := by simp [tags.X_Y]
  have km : KeyMats W key K := ⟨hk.a, hk.b, hk.u, hk.v⟩
  obtain ⟨hv, hh1, hh2⟩ := htw.val
  obtain ⟨hq, hq1, hq2⟩ := htw.hh
  have := A.du; have := A.dv; have := A.comp; have := umax
  unfold Leak.Of.sylvanite_core.client.attempt.dec
  step with sources_spec E as ⟨src, hsrc⟩
  step with len_m_spec W as ⟨lm, hlm⟩
  step with gaussian_blocks_spec W _ _ _ _ hlm A.ladW.1 (hlm ▸ oW) as ⟨w, hw, bw⟩
  rw [A.ladW.2, kW] at hw; rw [A.ladW.2] at bw
  rw [← deref_val] at hw bw
  step with ctx_slots_spec W _ hw (fun y hy => (bw y hy).trans_lt A.wMax) as ⟨gam, hgam⟩
  rw [← deref_val] at hgam hsrc
  step with any_zero_spec W _ hgam as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  subst hi2
  set t := E.C.blindTape hashFn (digestV σ) with htdef
  split
  · rename_i hz1
    have : ∃ j, E.P.slots (fun γ : Fin E.P.G => E.C.gaussV E.C.ladW E.P.m (E.C.strm hashFn 0x19 (digestV σ) γ)) j = 0 := by
      by_contra c
      rw [hz1, if_neg c] at hi1; cases hi1
    have e : E.Z.enc h (E.S.slotX x (E.Z.sel t)) t = none := if_pos this
    rw [WP.spec_ok, hz1]
    unfold Leak.attempt
    erw [show E.C.enc E.N h (E.S.slotX x (E.Z.sel t)) t = none from e]
    rfl
  · rename_i hz1
    have nz : ¬ ∃ j, E.P.slots (fun γ : Fin E.P.G => E.C.gaussV E.C.ladW E.P.m (E.C.strm hashFn 0x19 (digestV σ) γ)) j = 0 := by
      intro c
      rw [if_pos c] at hi1; exact hz1 (UScalar.eq_of_val_eq hi1)
    obtain ⟨c, hc, cw, cβ, cr, ce, cm⟩ : ∃ c : E.S.Enc, E.Z.enc h (E.S.slotX x (E.Z.sel t)) t = some c ∧
        c.w = (fun γ : Fin E.P.G => E.C.gaussV E.C.ladW E.P.m (E.C.strm hashFn 0x19 (digestV σ) γ)) ∧
        c.β = E.C.beta (fun b j => E.P.mult h b * (show E.P.F from E.S.muOf (E.S.slotX x (E.Z.sel t))
          (E.P.slots fun γ => E.C.gaussV E.C.ladW E.P.m (E.C.strm hashFn 0x19 (digestV σ) γ)) j))
          (fun γb => t (.inr (.inr (.inl γb)))) ∧
        c.r = (fun γ : Fin E.P.G => E.C.gaussV E.C.ladR E.P.n (E.C.strm hashFn 0x1b (digestV σ) γ)) ∧
        c.e₀ = (fun γ : Fin E.P.G => E.C.gaussV E.C.ladR E.P.n (E.C.strm hashFn 0x1c (digestV σ) γ)) ∧
        c.mask = E.N.clMask (E.C.gaussL E.C.ladY0 E.C.J0 (E.C.strm hashFn 0x1d (digestV σ) 0))
          (E.C.gaussL E.C.ladY1 E.C.J1 (E.C.strm hashFn 0x1d (digestV σ) 1)) :=
      ⟨_, if_neg nz, rfl, rfl, rfl, rfl, rfl⟩
    step with multipliers_spec E _ _ _ hx hsrc hgam as ⟨mu, bl, hmu, hbl⟩
    step with betas_spec W _ _ _ hh1 hh2 (deref_val _ ▸ hmu) as ⟨beta, hβ⟩
    step with len_n_spec W as ⟨ln, hln⟩
    step with gaussian_blocks_spec W _ _ _ _ hln A.ladR.1 (hln ▸ oR) as ⟨r, hr, _⟩
    step with gaussian_blocks_spec W _ _ _ _ hln A.ladR.1 (hln ▸ oR) as ⟨e, he, _⟩
    rw [A.ladR.2, kR, ← cr, ← deref_val] at hr; rw [A.ladR.2, kE, ← ce, ← deref_val] at he
    replace hβ : ICoefs2 E.P.N beta.deref.val (cols c.β) := by rw [cβ, deref_val]; exact hβ
    rw [← cw] at hw hbl
    step with to_ntt2 W.rg _ hr as ⟨rn, hrn⟩
    step with to_ntt2 W.rg _ hβ as ⟨bn, hbn⟩
    step with encrypt_spec W km _ _ _ _ (β := c.β) (deref_val _ ▸ hrn) (deref_val _ ▸ hbn) he hw
      as ⟨cu, cv, hcu, hcv⟩
    rw [← deref_val] at hcu hcv
    step
    step
    step with put_ct_spec W _ _ _ hcu hcv as ⟨ct, hct⟩
    step with Blind.pcast32 as ⟨d1, hd1⟩
    step with decompress_u_spec W _ _ _ (hd1.trans A.du) hcu as ⟨u, hu⟩
    step with Blind.pcast32 as ⟨d2, hd2⟩
    step with decompress_v_spec W _ _ _ (hd2.trans A.dv) hcv as ⟨v, hv'⟩
    step with icast2 hz _ hr as ⟨wr, hwr⟩
    step with icast2 hz _ hβ as ⟨wb, hwb⟩
    have l1 : wr.val.length ≤ 16 * 16 * 1024 :=
      hwr.len ▸ Nat.mul_le_mul (Nat.mul_le_mul a4 a2) a1
    have l2 : wb.val.length ≤ 16 * (2 * 16) * 1024 :=
      hwb.len ▸ Nat.mul_le_mul (Nat.mul_le_mul a4 (Nat.mul_le_mul (Nat.succ_le_succ a5) a3)) a1
    step with extend_spec as ⟨wit, hwit⟩
    step with gaussians_spec W _ _ _ _ _ A.ladY0.1 o1 as ⟨g0, lg0, hg0, _⟩
    step with modList_spec hz as ⟨y0, ly0, hy0⟩
    step with gaussians_spec W _ _ _ _ _ A.ladY1.1 o2 as ⟨g1, lg1, hg1, _⟩
    step with modList_spec hz as ⟨y1, ly1, hy1⟩
    simp only [Sample.gaussOk, Bool.and_eq_true, decide_eq_true_eq] at o1 o2
    have b1 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans o1.2
    have b2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans o2.2
    simp only [Slice.length, alloc.vec.Vec.length, deref_val] at ly0 ly1 lg0 lg1 hy0 hy1
    step with extend_spec as ⟨y, hy⟩
    step with statement_spec W as ⟨h0, hh0⟩
    rw [hk.kid, ht, htw.enc, deref_val, hct] at hh0
    step with hN.client_prove _ K ⟨kid, tag, h, c.ct K⟩ _ _ _ _ _ _ hq σ c.wit wr.val wb.val y0.val
      y1.val _ _ (deref_val _ ▸ hk.mx) (deref_val _ ▸ hq1) hq2 hh0 (deref_val _ ▸ hu)
      (deref_val _ ▸ hv') (deref_val _ ▸ hwit) hwr hwb (deref_val _ ▸ hy) hy0 hy1
      (by rw [List.length_map, lg0, A.j1]) (by rw [List.length_map, lg1, A.j2]) as ⟨d, hd⟩
    rw [hg0, hg1, A.ladY0.2, A.ladY1.2, A.j1, A.j2, kY, ← cm] at hd
    rw [if_neg nz] at hi1
    refine Eq.trans ?_ (words_attempt hL _ (ck := ⟨kid, K⟩) hc fun r => E.nz.detCl _ _ _ _ r).symm
    rw [hd, hi1]
    exact congrArg₂ (fun a b => [[0], a, b] ++ _) hcu hcv

theorem attempts_dec (E : Env) {L : E.N.Shows} (hL : L.Ok) (hN : NizkShows E.nz L) {key} {kid : Digest}
    {K : E.P.FullKey} (hk : E.KeyRep key ⟨kid, K⟩)
    (info : Slice U8) {tag : E.S.H.Tag} (ht : bytesV info.val = tag.1.1) (xs : E.S.Inputs) {tw h}
    (htw : E.TweakRep tw h) (xinv : Slice _) {x : Fin E.P.nMain → E.P.F}
    (hx : Fps E.P.p xinv.val fun i => (x i)⁻¹) (seed) (ts : List E.Z.BT) (hl : ts.length = 32)
    (hts : ∀ a (ha : a < ts.length), ts[a] = E.C.blindTape hashFn
      (hash hashFn (tg E.C.id 8 a) (List.ofFn (digestV seed)))) {β} (g : E.Z.BT → _ → β) :
    Leak.Of.sylvanite_core.client.attempts.dec E.cx key info tw xinv seed ⦃ d => ∃ o,
      (firstL (fun t => Prod.map id (Option.map (g t)) <$>
        Leak.attempt L ⟨kid, K⟩ tag h (E.S.slotX x (E.Z.sel t)) t) ts).val
        (fun q => E.H (.inl (.inr (.inl q)))) = some o ∧ d = o.1.2 ⦄ := by
  set c := fun t => Prod.map id (Option.map (g t)) <$> Leak.attempt L ⟨kid, K⟩ tag h (E.S.slotX x (E.Z.sel t)) t
  set H : ∀ q, E.N.cl.R q := fun q => E.H (.inl (.inr (.inl q)))
  have M : params.MAX_BLIND_ATTEMPTS.val = 32 := by simp [params.MAX_BLIND_ATTEMPTS]
  have att : ∀ t o, (E.Z.blindAttempt ⟨kid, K⟩ tag xs h x t).val H = some o → ∃ o' : Option β,
      (c t).val H = some (wordsOf H (Leak.attempt L ⟨kid, K⟩ tag h (E.S.slotX x (E.Z.sel t)) t), o') ∧
        o'.isSome = o.isSome := fun t o ho => by
    erw [← Leak.snd_attempt hL, Comp.val_map] at ho
    obtain ⟨⟨l, r⟩, e, rfl⟩ := Option.map_eq_some_iff.1 ho
    refine ⟨r.map (g t), ?_, by simp⟩
    simp only [c, Comp.val_map, wordsOf]
    erw [e]; rfl
  have det : ∀ t, ∃ o, (E.Z.blindAttempt ⟨kid, K⟩ tag xs h x t).val H = some o := fun t => by
    cases e : E.Z.enc h (E.S.slotX x (E.Z.sel t)) t with
    | none => unfold Seeding.blindAttempt; simp only [e]; exact ⟨_, rfl⟩
    | some y => exact ⟨_, val_blindAttempt E.Z H (ck := ⟨kid, K⟩) e fun r => E.nz.detCl _ _ _ _ r⟩
  have tot : ∀ l : List E.Z.BT, ∃ o, (firstL c l).val H = some o := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons t l ih =>
      obtain ⟨o, ho⟩ := det t
      obtain ⟨o', e, -⟩ := att t o ho
      obtain ⟨r, hr⟩ := ih
      rw [firstL, Comp.val_bind, e, Option.bind_some]
      cases o'
      · dsimp only; rw [Comp.val_map, hr]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  let rest (a : ℕ) : Words := ((firstL c (ts.drop a)).val H).elim [] (·.1.2)
  obtain ⟨o, ho⟩ := tot ts
  suffices Leak.Of.sylvanite_core.client.attempts.dec E.cx key info tw xinv seed ⦃ d => d = rest 0 ⦄ from
    WP.spec_mono this fun d e => ⟨o, ho, by rw [e]; simp [rest, ho]⟩
  unfold Leak.Of.sylvanite_core.client.attempts.dec Leak.Of.sylvanite_core.client.attempts_loop.dec
  apply Dec.loop_spec (fun (p : Option client.Attempt × U32) => 32 - p.2.val) (fun p => p.2.val ≤ 32)
    (fun p => rest p.2.val)
  · rintro ⟨r, a⟩ h1
    dsimp only at h1 ⊢
    have last : rest 32 = [] := by simp only [rest, List.drop_of_length_le hl.le]; rfl
    unfold Leak.Of.sylvanite_core.client.attempts_loop.body.dec client.attempts_loop.body
    split
    · have ha : a.val < 32 := by scalar_tac
      obtain ⟨tg', e1, htg⟩ := WP.spec_imp_exists (tag_spec E.wf tags.BLIND_SEED a)
      simp only [e1, lift, bind_tc_ok]
      obtain ⟨σ, e2, hσ⟩ := WP.spec_imp_exists (Xof.hash_spec tg' seed.to_slice)
      simp only [e2, bind_tc_ok]
      have e : E.C.blindTape hashFn (digestV σ) = ts[a.val] := by
        rw [hts, hσ, htg, ← wordsV_digest]; simp [tags.BLIND_SEED]
      apply WP.spec_mono (attempt_dec E hL hN hk info ht htw xinv hx σ)
      rintro _ rfl
      step with attempt_spec E hk info ht xs htw xinv hx σ as ⟨o1, o2, ho, hrel⟩
      rw [e] at ho ⊢
      obtain ⟨o', e', hs⟩ := att _ _ ho
      have key : rest a.val = wordsOf H (Leak.attempt L ⟨kid, K⟩ tag h (E.S.slotX x (E.Z.sel ts[a.val])) ts[a.val]) ++
          if o'.isSome then [] else rest (a.val + 1) := by
        simp only [rest]
        rw [List.drop_eq_getElem_cons (by omega), firstL, Comp.val_bind, e', Option.bind_some]
        cases o'
        · obtain ⟨r, hr⟩ := tot (ts.drop (a.val + 1))
          dsimp only; rw [Comp.val_map, hr]; rfl
        · simp
      rw [key, hs]
      cases hrel with
      | none =>
        step as ⟨a2, ha2⟩
        exact ⟨by omega, by omega, by rw [ha2]; rfl⟩
      | some hr =>
        simp only [WP.spec_ok]
        exact ⟨by omega, by omega, by rw [M, last]; rfl⟩
    · have ha : a.val = 32 := by scalar_tac
      simp only [WP.spec_ok, ha, last]
  · simp

end Sylvanite.LeakCode
