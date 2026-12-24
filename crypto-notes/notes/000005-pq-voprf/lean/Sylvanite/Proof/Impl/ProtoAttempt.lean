import Sylvanite.Proof.Impl.ProtoEncrypt
import Sylvanite.Proof.Impl.ProtoBeta
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! client.rs: one attempt of Blind. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Blind
open Params Spec.Sample Hash

open Classical in
theorem val_blindAttempt {S : Suite} (Z : Seeding S) (H : ∀ q, S.cl.R q) {ck tag xs h x t c}
    (hc : Z.enc h (S.slotX x (Z.sel t)) t = some c)
    (det : ∀ r, ((Z.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r).val H).isSome) :
    (Z.blindAttempt ck tag xs h x t).val H = some
      ((if c.wit.Short ck.K h (c.ct ck.K) then (Z.prover t).bind fun r =>
        ((Z.proveCl ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask r).val H).join else none).map fun π =>
        (⟨c.ct ck.K, π⟩, ⟨ck.kid, tag, xs, c.ct ck.K, Z.sel t,
          S.blindOf (S.slotX x (Z.sel t)) (S.P.slots c.w)⟩)) := by
  unfold Seeding.blindAttempt
  simp only [hc]
  cases hp : Z.prover t with
  | none => simp
  | some r =>
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (det r)
    simp only [Comp.val_bind, ho, Option.bind_some, Option.join_some]
    cases o with
    | none => simp
    | some π => dsimp only; split_ifs <;> simp

theorem icast2 {z : zq.Zq} {q N a b : ℕ} (hz : Zq.WF z q) (x : Slice I64)
    {v : Fin a → Fin b → Neg ℤ N} (hx : ICoefs2 N x.val v) :
    z.vfrom_i64 x ⦃ o => Coefs2 q N o.val fun i j => Neg.cast (ZMod q) (v i j) ⦄ := by
  step with vfrom_i64_spec hz as ⟨o, q1, q2, q3⟩
  exact coefs2_iff.2 ((icoefs2_iff.1 hx).cast q1 q2 q3)

theorem to_ntt2 {r : ring.Ring} {q N logn a b : ℕ} {ψ : ZMod q} (h : Ring.WF r q N logn ψ)
    (x : Slice I64) {v : Fin a → Fin b → Neg ℤ N} (hx : ICoefs2 N x.val v) :
    linalg.to_ntt r x ⦃ o => MatVals h o.val fun i j => Neg.cast (ZMod q) (v i j) ⦄ := by
  step with to_ntt_spec h x (icoefs2_iff.1 hx) as ⟨o, ho⟩
  exact matVals_iff.2 ho

theorem modList_spec {z : zq.Zq} {q : ℕ} (hz : Zq.WF z q) (x : Slice I64) :
    z.vfrom_i64 x ⦃ o => o.length = x.length ∧ ModList q o.val (x.val.map (·.val)) ⦄ := by
  step with vfrom_i64_spec hz as ⟨o, q1, q2, q3⟩
  suffices o.val.map (fun x => (x.val : ZMod q)) = (x.val.map (·.val)).map Int.cast from
    ⟨q1, q2, this.trans (by generalize x.val.map (·.val) = l; induction l <;> simp_all)⟩
  refine List.ext_getElem (by simpa using q1) fun i h1 h2 => ?_
  have h3 : i < x.val.length := by simpa using h2
  have := q3 i h3
  rw [← vw_get q (by simpa using h1), getElem!_pos x.val i h3] at this
  simpa using this

structure _root_.Sylvanite.Impl.Env.AttRep (E : Env) (kid tag xs) (a : client.Attempt)
    (b : E.S.Request × E.S.ClientState) : Prop where
  wf : E.nz.wfCl b.1.π
  proof : wordsV a.proof.val = E.nz.encCl b.1.π
  len : a.proof.length ≤ 2 ^ 20
  ct : bytesV a.ct.val = b.1.ct.enc
  st : b.2 = ⟨kid, tag, xs, b.1.ct, b.2.sel, b.2.blind⟩
  src : E.SrcRep a.src.val b.2.sel
  blind : Fps E.P.p a.blind.val b.2.blind

open Classical in
theorem attempt_spec (E : Env) {key} {kid : Digest} {K : E.P.FullKey} (hk : E.KeyRep key ⟨kid, K⟩)
    (info : Slice U8) {tag : E.S.H.Tag} (ht : bytesV info.val = tag.1.1) (xs : E.S.Inputs) {tw h}
    (htw : E.TweakRep tw h) (xinv : Slice _) {x : Fin E.P.nMain → E.P.F}
    (hx : Fps E.P.p xinv.val fun i => (x i)⁻¹) (σ) :
    client.attempt E.cx key info tw xinv σ ⦃ r => ∃ o,
      (E.Z.blindAttempt ⟨kid, K⟩ tag xs h x (E.C.blindTape hashFn (digestV σ))).val
        (fun q => E.H (.inl (.inr (.inl q)))) = some o ∧ Option.Rel (E.AttRep kid tag xs) r o ⦄ := by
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
  unfold client.attempt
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
    refine (WP.spec_ok _).2 ⟨none, ?_, .none⟩
    unfold Seeding.blindAttempt
    simp only [e]; rfl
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
    step with pcast32 as ⟨d1, hd1⟩
    step with decompress_u_spec W _ _ _ (hd1.trans A.du) hcu as ⟨u, hu⟩
    step with pcast32 as ⟨d2, hd2⟩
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
    step with E.nz.client_prove _ K ⟨kid, tag, h, c.ct K⟩ _ _ _ _ _ _ hq σ c.wit wr.val wb.val y0.val
      y1.val _ _ (deref_val _ ▸ hk.mx) (deref_val _ ▸ hq1) hq2 hh0 (deref_val _ ▸ hu)
      (deref_val _ ▸ hv') (deref_val _ ▸ hwit) hwr hwb (deref_val _ ▸ hy) hy0 hy1
      (by rw [List.length_map, lg0, A.j1]) (by rw [List.length_map, lg1, A.j2]) as ⟨pf, hl, hpf⟩
    rw [hg0, hg1, A.ladY0.2, A.ladY1.2, A.j1, A.j2, kY] at hpf
    have hval := val_blindAttempt E.Z (fun q => E.H (.inl (.inr (.inl q)))) (ck := ⟨kid, K⟩)
      (tag := tag) (xs := xs) hc fun r => E.nz.detCl _ _ _ _ r
    rw [hval, cm]
    have hpf' : pf.map (fun pf => wordsV pf.val) = Option.map E.nz.encCl
        (if c.wit.Short K h (c.ct K) then (E.Z.prover t).bind fun r =>
          ((E.N.proveCl ⟨kid, tag, h, c.ct K⟩ K c.wit c.mask r).val
            fun q => E.H (.inl (.inr (.inl q)))).join else none) := by
      rw [hpf, cm]
      by_cases hs : c.wit.Short K h (c.ct K)
      · exact (if_pos hs).trans (congrArg _ (if_pos hs).symm)
      · refine (if_neg hs).trans ?_; rw [if_neg hs]; rfl
    rw [← cm]
    generalize ho : (if c.wit.Short K h (c.ct K) then (E.Z.prover t).bind fun r =>
          ((E.N.proveCl ⟨kid, tag, h, c.ct K⟩ K c.wit c.mask r).val
            fun q => E.H (.inl (.inr (.inl q)))).join else none) = o at hpf'
    cases pf with
    | none =>
      cases o with
      | none => refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩; erw [ho]; exact .none
      | some _ => cases hpf'
    | some p =>
      cases o with
      | none => cases hpf'
      | some π =>
        have wf : E.nz.wfCl π := by
          split_ifs at ho
          obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.1 ho
          exact E.nz.proveWfCl _ _ _ _ _ _ (Option.join_eq_some_iff.1 hr)
        refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
        erw [ho]
        exact .some ⟨wf, Option.some.inj hpf', hl p rfl, hct, rfl, deref_val src ▸ hsrc, hbl⟩

end Sylvanite.Impl.Blind
