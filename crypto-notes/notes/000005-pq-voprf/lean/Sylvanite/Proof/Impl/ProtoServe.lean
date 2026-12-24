import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Proof.Impl.ProtoPow
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! BlindEvaluate. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem vsub_vals (h : Ctx.WF cx C) {k : ℕ} (a b : Slice U64) {x y : Fin k → P.Rq}
    (ha : Vals h.rg a.val x) (hb : Vals h.rg b.val y) :
    cx.rg.zq.vsub a b ⦃ o => Vals h.rg o.val (x - y) ⦄ := by
  apply WP.spec_mono (vsub_spec h.rg.zq a b (ha.len.trans hb.len.symm).le ha.red hb.red)
  rintro o ⟨h1, h2, h3⟩
  exact ha.sub hb h1 h2 h3

theorem vcentre_coefs (h : Ctx.WF cx C) {k : ℕ} (a : Slice U64) {x : Fin k → P.Rq}
    (ha : Coefs P.q P.N a.val x) :
    cx.rg.zq.vcentre a ⦃ o => ICoefs P.N o.val (fun i => Neg.lift (x i)) ∧
      ∀ t ∈ o.val, |t.val| < 2 ^ 47 ⦄ := by
  apply WP.spec_mono (vcentre_spec h.rg.zq a ha.red)
  rintro o ⟨h1, h2⟩
  refine ⟨ha.lift h1 h2, fun t ht => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have e := h2 i (h1 ▸ hi)
  rw [getElem!_pos o.val i hi] at e
  have b := ZMod.natAbs_valMinAbs_le (vw P.q a.val i)
  have hq : P.q < 2 ^ 48 := by rcases h.rg.zq.ok with c | c <;> omega
  rw [e, ← Int.natCast_natAbs]
  omega

theorem phase_spec (h : Ctx.WF cx C) (st u v : Slice U64) {M : Matrix (Fin P.m) (Fin P.n) P.Rq}
    {x : Fin P.n → P.Rq} {y : Fin P.m → P.Rq} (hm : MatVals h.rg st.val M)
    (hu : Coefs P.q P.N u.val x) (hv : Coefs P.q P.N v.val y) :
    server.phase cx st u v ⦃ o => ICoefs P.N o.val (fun i => Neg.lift ((P.tq • (y - M *ᵥ x)) i)) ∧
      ∀ a ∈ o.val, |a.val| < 2 ^ 47 ⦄ := by
  obtain ⟨b1, b2, b3, -⟩ := h.num.small
  unfold server.phase
  step with ntt_of_spec h.rg as ⟨a, ha⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with ntt_of_spec h.rg as ⟨b, hb⟩
  have ho : P.m * P.N ≤ Usize.max := by
    have : P.m * P.N ≤ 16 * 1024 := Nat.mul_le_mul b3 b1
    scalar_tac
  step with matvec_spec' h.rg st b.deref _ _ h.num.m h.num.n hm (by rwa [deref_val]) (by omega) ho
    as ⟨c, hc⟩
  step with vsub_vals h a.slice c.deref ha (by rwa [deref_val]) as ⟨d, hd⟩
  step with scale_spec h.rg cx.th.deref (alloc.vec.Vec.deref ⟨d⟩) (by rw [deref_val]; exact h.th)
    (by rw [deref_val]; exact hd) as ⟨e, he⟩
  step with intt_vec_spec h.rg e.slice he as ⟨f, hf⟩
  exact vcentre_coefs h (alloc.vec.Vec.deref ⟨f⟩) (by rw [deref_val]; exact hf)

theorem extend_i64_spec (v : alloc.vec.Vec I64) (s : Slice I64)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneI64 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneI64.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

/-- The slot values of the phases, for the matrix `M = Sᵀ`. -/
theorem decrypt_spec (h : Ctx.WF cx C) (st u v : Slice U64) {S : Matrix (Fin P.n) (Fin P.m) P.Rz}
    {c : P.Ct} (hm : MatVals h.rg st.val (S.map P.red)ᵀ) (hu : Coefs2 P.q P.N u.val c.u)
    (hv : Coefs2 P.q P.N v.val c.v) :
    server.decrypt cx st u v ⦃ z => Fps P.p z.val (decrypt S c) ⦄ := by
  obtain ⟨b1, b2, b3, b4, -⟩ := h.num.small
  unfold server.decrypt server.phases
  simp only [bind_assoc]
  step with len_n_spec h as ⟨lu, hlu⟩
  step with len_m_spec h as ⟨lv, hlv⟩
  have c1 : P.n * P.N ≤ 16 * 1024 := Nat.mul_le_mul b2 b1
  have c2 : P.m * P.N ≤ 16 * 1024 := Nat.mul_le_mul b3 b1
  let φ : Fin P.G → Fin P.m → P.Rz := fun γ i =>
    Neg.lift ((P.tq • (c.v γ - (S.map P.red)ᵀ *ᵥ c.u γ)) i)
  have key : server.phases_loop cx st u v lu lv (alloc.vec.Vec.new I64) 0#usize ⦃ phi =>
      ∃ l : ℕ → List I64, phi.val = ((List.range P.G).map l).flatten ∧ phi.val.length = P.G * (P.m * P.N) ∧
        (∀ γ : Fin P.G, γ.val < P.G → ICoefs P.N (l γ) (φ γ)) ∧ ∀ a ∈ phi.val, |a.val| < 2 ^ 47 ⦄ := by
    unfold server.phases_loop
    refine count_loop _ P.G (fun g (phi : alloc.vec.Vec I64) => ∃ l : ℕ → List I64,
      phi.val = ((List.range g).map l).flatten ∧ phi.val.length = g * (P.m * P.N) ∧
      (∀ γ : Fin P.G, γ.val < g → ICoefs P.N (l γ) (φ γ)) ∧ ∀ a ∈ phi.val, |a.val| < 2 ^ 47) _
      ⟨fun _ => [], by simp, by simp, by simp, by simp⟩ ?_ ?_
    · rintro s g hg ⟨l, e1, e2, e3, e4⟩
      have hG := h.num.cts
      have d1 : (g.val + 1) * (P.n * P.N) ≤ u.length := by
        rw [show u.length = _ from hu.len, mul_assoc]; exact Nat.mul_le_mul_right _ hg
      have d2 : (g.val + 1) * (P.m * P.N) ≤ v.length := by
        rw [show v.length = _ from hv.len, mul_assoc]; exact Nat.mul_le_mul_right _ hg
      have d3 : g.val * (P.n * P.N) ≤ (g.val + 1) * (P.n * P.N) := Nat.mul_le_mul_right _ (by omega)
      have d4 : g.val * (P.m * P.N) ≤ (g.val + 1) * (P.m * P.N) := Nat.mul_le_mul_right _ (by omega)
      have d5 : g.val * (P.m * P.N) ≤ 16 * (16 * 1024) := Nat.mul_le_mul (by omega) c2
      rw [← hlu] at d1 d3
      rw [← hlv] at d2 d4
      dsimp only
      unfold server.phases_loop.body
      rw [if_pos (by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [hi1] at hi2
      step as ⟨s1, hs1, ls1⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      rw [hi1] at hi4
      step as ⟨s2, hs2, ls2⟩
      have r1 := hu.row ⟨g, hg⟩
      have r2 := hv.row ⟨g, hg⟩
      step with phase_spec h st s1 s2 hm (x := c.u ⟨g, hg⟩) (y := c.v ⟨g, hg⟩)
        (by rw [hs1, hi, hi2, hlu]; exact r1) (by rw [hs2, hi3, hi4, hlv]; exact r2)
        as ⟨p, hp1, hp2⟩
      have lp := hp1.len
      step with extend_i64_spec s p.deref (by rw [deref_val, e2, lp]; scalar_tac) as ⟨s', hs'⟩
      rw [deref_val] at hs'
      refine ⟨_, _, rfl, hi1, Function.update l g p.val, ?_, by rw [hs']; simp [e2, lp]; ring, ?_, ?_⟩
      · rw [hs', e1, List.range_succ, List.map_append, List.flatten_append]
        congr 1
        · congr 1
          exact List.map_congr_left fun a ha => by
            rw [Function.update_of_ne (List.mem_range.1 ha).ne]
        · simp
      · intro γ hγ
        by_cases e : γ.val = g.val
        · obtain rfl : γ = ⟨g, hg⟩ := Fin.ext e
          rw [Function.update_self]; exact hp1
        · rw [Function.update_of_ne e]; exact e3 γ (by omega)
      · intro a ha
        rw [hs', List.mem_append] at ha
        exact ha.elim (e4 a) (hp2 a)
    · intro s g hg
      have hG := h.num.cts
      dsimp only
      unfold server.phases_loop.body
      rw [if_neg (by scalar_tac)]
  obtain ⟨phi, e0, l, e1, -, e3, e4⟩ := WP.spec_imp_exists key
  rw [e0, bind_tc_ok]
  refine ctx_slots_spec h phi.deref (v := φ) ?_ (by rwa [deref_val])
  have e : (List.range P.G).map l = List.ofFn fun γ : Fin P.G => l γ := by
    apply List.ext_getElem <;> simp
  rw [deref_val, e1, e]
  exact ICoefs2.of_rows _ fun γ => e3 γ γ.2

theorem main_values_spec (h : Ctx.WF cx C) (z : Slice _) {f : P.Slot → P.F} (hz : Fps P.p z.val f) :
    server.main_values cx z ⦃ r => bytesV r.val = encFs fun i => P.chi (f (P.main i)) ⦄ := by
  unfold server.main_values
  have hl := hz.len
  have hs := h.num.small
  have hn := h.num.nMain
  step as ⟨s, s1, s2⟩
  step with chi_all_spec h s (hz.mains (by rw [s1, hn])) as ⟨v, hv⟩
  apply WP.spec_mono (put_fps_spec h v.deref _ (by rwa [deref_val]) (by omega) (by simp))
  intro r hr
  simpa [bytesV] using hr

theorem chunk_values_spec (h : Ctx.WF cx C) (z : Slice _) (out : alloc.vec.Vec U8)
    {f : P.Slot → P.F} (hz : Fps P.p z.val f) (hl : out.length ≤ 2 ^ 20) :
    server.chunk_values cx z out ⦃ r => bytesV r.val = bytesV out.val ++
      encFs fun γ => P.chi (P.fold (fun j => f (P.chk j)) γ) ⦄ := by
  unfold server.chunk_values
  step with ctx_folds_spec h z hz as ⟨u, hu⟩
  step with chi_all_spec h u.deref (by rwa [deref_val]) as ⟨v, hv⟩
  exact put_fps_spec h v.deref _ (by rwa [deref_val]) (nGrp_le h) hl

theorem clone_u8 (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) (fun _ _ => rfl))
  rw [e, bind_tc_ok]

theorem respond_spec (E : Env) (kid) (info ct : Slice U8) (z : Slice _) (tag : E.S.H.Tag) (c : E.P.Ct)
    {f : E.P.Slot → E.P.F} (hi : bytesV info.val = tag.1.1) (hc : bytesV ct.val = c.enc)
    (hz : Fps E.P.p z.val f) :
    server.respond E.cx kid info ct z ⦃ r => ∃ rs,
      (E.Z.lift (E.S.respond (digestV kid) tag c f)).val E.H = some rs ∧
      bytesV r.val = E.C.encResponse E.N rs ⦄ := by
  have h := E.wf
  have hs := h.num.small
  have h1 := h.num.nMain
  have h2 := h.num.slots
  unfold server.respond
  step with main_values_spec h z hz as ⟨y, hy⟩
  have l := congrArg List.length hy
  rw [length_bytesV, length_encFs] at l
  rw [Seeding.val_lift]
  unfold Suite.respond
  split
  · have hn : ¬ E.S.P.nChk = 0 := by show ¬ E.P.nChk = 0; scalar_tac
    rw [clone_u8, bind_tc_ok]
    step with chunk_values_spec h z y hz (by scalar_tac) as ⟨yz, hyz⟩
    step with check_spec h as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with words_to_bytes_spec' s y (by scalar_tac) as ⟨o, ho⟩
    refine ⟨_, (congrArg _ (if_neg hn)).trans rfl, ?_⟩
    rw [ho, hy, hs, Array.val_to_slice, wordsV_digest, ha, deref_val, hyz, hy, hi, hc]
    exact congrArg (fun d => _ ++ encD d) (E.eqs.hc ..).symm
  · have hn : E.S.P.nChk = 0 := by show E.P.nChk = 0; scalar_tac
    simp only [WP.spec_ok]
    exact ⟨_, (congrArg _ (if_pos hn)).trans rfl, hy.trans (List.append_nil _).symm⟩

theorem Env.reqBytes_eq (E : Env) (rq : E.S.Request) :
    E.reqBytes rq = bytes (Ct.words (P := E.P) rq.ct ++ E.nz.encCl rq.π) := (bytes_append ..).symm

theorem Env.reqBytes_inj (E : Env) {a b : E.S.Request} (e : E.reqBytes a = E.reqBytes b) : a = b := by
  rw [E.reqBytes_eq, E.reqBytes_eq] at e
  obtain ⟨e1, e2⟩ := List.append_inj (bytes_injective e)
    ((length_ctWords _).trans (length_ctWords _).symm)
  obtain ⟨c, π⟩ := a
  obtain ⟨c', π'⟩ := b
  obtain rfl : c = c' := ctWords_inj E.wf e1
  obtain rfl : π = π' := E.nz.injCl e2
  rfl

theorem Env.take_reqBytes (E : Env) (rq : E.S.Request) :
    (E.reqBytes rq).take (8 * ctLen E.P) = Ct.enc (P := E.P) rq.ct :=
  List.take_left' (by rw [Ct.enc, length_bytes, length_ctWords]; rfl)

theorem bytesV_prefix (l : List U8) (n : ℕ) : bytesV (l.slice 0 n) = (bytesV l).take n := by
  simp [bytesV, List.slice, List.map_take]

/-- The tag has a value and the proof is valid. -/
def Env.Accepts (E : Env) (ck : E.S.ClientKey) (tag : E.S.H.Tag) (rq : E.S.Request) : Prop :=
  ∃ h, E.S.H.toH (E.H (.inl (.inl (.ht ck.kid tag)))) = some h ∧
    (E.N.cl.verify ⟨ck.kid, tag, h, rq.ct⟩ ck.K rq.π).val (fun q => E.H (.inl (.inr (.inl q)))) =
      some true

theorem verify_request_spec (E : Env) (key : keygen.Key) {ck} (hk : E.KeyRep key ck)
    (info req : Slice U8) :
    server.verify_request E.cx key info req ⦃ r =>
      (∀ u v, r = some (u, v) → ∃ (tag : E.S.H.Tag) (rq : E.S.Request), bytesV info.val = tag.1.1 ∧
        E.nz.wfCl rq.π ∧ bytesV req.val = E.reqBytes rq ∧ E.Accepts ck tag rq ∧
        Coefs2 E.P.q E.P.N u.val (Ct.u (P := E.P) rq.ct) ∧
        Coefs2 E.P.q E.P.N v.val (Ct.v (P := E.P) rq.ct)) ∧
      (r = none → ∀ (tag : E.S.H.Tag) (rq : E.S.Request), bytesV info.val = tag.1.1 →
        E.nz.wfCl rq.π → bytesV req.val = E.reqBytes rq → ¬ E.Accepts ck tag rq) ⦄ := by
  have h := E.wf
  unfold server.verify_request
  step with bytes_to_words_spec' as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ tag rq _ _ e => ?_⟩
    obtain ⟨w, hw, -⟩ := ho2 _ (e.trans (E.reqBytes_eq rq))
    cases hw
  | some w =>
  have hw := ho1 w rfl
  have words : ∀ rq : E.S.Request, bytesV req.val = E.reqBytes rq →
      wordsV w.val = Ct.words (P := E.P) rq.ct ++ E.nz.encCl rq.π := fun rq e =>
    bytes_injective (hw.trans (e.trans (E.reqBytes_eq rq)))
  dsimp only
  step with get_ct_spec h as ⟨o1, hc1, hc2⟩
  rw [deref_val] at hc1 hc2
  cases o1 with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ tag rq _ _ e => ?_⟩
    obtain ⟨u, v, hw, -⟩ := hc2 rq.ct (by rw [words rq e]; exact List.take_left' (length_ctWords _))
    cases hw
  | some p =>
  obtain ⟨u, v⟩ := p
  obtain ⟨c, hc⟩ := hc1 rfl
  obtain ⟨u', v', e, hu, hv⟩ := hc2 c hc
  obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' := by simpa using e
  dsimp only
  step with tweak_spec E as ⟨r, ht1, ht2⟩
  rw [hk.kid] at ht2
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ tag rq hi _ _ ⟨hh, e1, _⟩ => ?_⟩
    have := ht2 tag hi
    rw [e1] at this
    obtain ⟨_, e, -⟩ := this
    cases e
  | Ok tw =>
  obtain ⟨tag, hi⟩ := ht1 tw rfl
  have ht := ht2 tag hi
  cases e1 : E.S.H.toH (E.H (.inl (.inl (.ht ck.kid tag)))) with
  | none => rw [e1] at ht; obtain ⟨_, e⟩ := ht; cases e
  | some hh =>
  rw [e1] at ht
  obtain ⟨tw', e, htw⟩ := ht
  cases e
  obtain ⟨x, hx1, hx2⟩ := htw.hh
  have l1 := congrArg List.length hc
  have l2 := congrArg List.length hw
  rw [List.length_take, length_wordsV, length_ctWords] at l1
  rw [length_bytes, length_wordsV, length_bytesV] at l2
  have l3 := ctLen_le h
  dsimp only
  step with ct_words_spec h as ⟨nw, hnw⟩
  step as ⟨i, hi'⟩
  step as ⟨s1, hs1, ls1⟩
  step with statement_spec h as ⟨h0, hh0⟩
  step as ⟨pf, hpf, lpf⟩
  have split : wordsV w.val = c.words ++ wordsV pf.val := by
    rw [← hc, hpf, hnw]
    simp [wordsV, List.slice, List.map_drop, List.take_of_length_le]
  have pre : bytesV s1.val = c.enc := by
    rw [hs1, bytesV_prefix, ← hw, split, bytes_append, hi', hnw]
    exact List.take_left' (by rw [length_bytes, length_ctWords])
  have := E.nz.client_verify key.mx.deref ck.K ⟨ck.kid, tag, hh, c⟩ tw.hh.deref u.deref v.deref pf h0 x
    (by rw [deref_val]; exact hk.mx) (by rw [deref_val]; exact hx1) hx2
    (by rw [hh0, hk.kid, hi, htw.enc, pre]; rfl) (by rwa [deref_val]) (by rwa [deref_val])
  step with this as ⟨b, hb⟩
  split
  · obtain ⟨π, p1, p2, p3⟩ := hb.1 ‹_›
    simp only [WP.spec_ok]
    refine ⟨fun u' v' e => ?_, by simp⟩
    obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' := by simpa using e
    exact ⟨tag, ⟨c, π⟩, hi, p1, by rw [E.reqBytes_eq, ← hw, split, p2], ⟨hh, e1, p3⟩, hu, hv⟩
  · rename_i hb'
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ tag' rq hi2 wf e ⟨hh', e2, p3⟩ => hb' (hb.2 ?_)⟩
    obtain rfl : tag = tag' := Subtype.ext (Subtype.ext (hi.symm.trans hi2))
    obtain rfl : hh = hh' := Option.some.inj (e1.symm.trans e2)
    obtain ⟨a1, a2⟩ := List.append_inj (split.symm.trans (words rq e))
      ((length_ctWords _).trans (length_ctWords _).symm)
    obtain rfl : c = rq.ct := ctWords_inj h a1
    exact ⟨rq.π, wf, a2, p3⟩

open Classical in
theorem Env.val_evaluate (E : Env) (k : E.S.ServerKey) (tag) (rq : E.S.Request) :
    (E.Z.lift (E.S.evaluate k tag rq)).val E.H = if E.Accepts ⟨k.kid, k.full⟩ tag rq then
      ((E.Z.lift (E.S.respond k.kid tag rq.ct (decrypt k.coins.S rq.ct))).val E.H).map some
    else some none := by
  simp only [Seeding.val_lift, Suite.evaluate, Comp.val_bind, Suite.val_hash, Option.bind_some,
    Env.Accepts]
  rw [show Seeding.induced E.H (.inl (.ht k.kid tag)) = E.H (.inl (.inl (.ht k.kid tag))) from rfl]
  cases E.S.H.toH (E.H (.inl (.inl (.ht k.kid tag)))) with
  | none => simp
  | some h =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (E.nz.detVerCl ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π)
    have hb' : (E.S.cl.verify ⟨k.kid, tag, h, rq.ct⟩ k.full rq.π).val
      (fun q => Seeding.induced E.H (.inr (.inl q))) = some b := hb
    simp only [Comp.val_bind, Suite.val_liftCl, hb', Option.bind_some, Option.some.injEq,
      exists_eq_left']
    cases b
    · exact (if_neg fun c => by simpa using hb.symm.trans c).symm
    · exact (Comp.val_map ..).trans (if_pos hb).symm

theorem blindEvaluate (E : Env) : E.BlindEvaluateSpec := by
  intro srv k info req hs
  have h := E.wf
  unfold server.blind_evaluate
  step with verify_request_spec E srv.key hs.key as ⟨o, h1, h2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨fun ⟨_, e⟩ => (by cases e), fun tag rq a b c => ⟨none, ?_, trivial⟩⟩
    rw [E.val_evaluate, if_neg (h2 rfl tag rq a b c)]
  | some p =>
  obtain ⟨u, v⟩ := p
  obtain ⟨tag, rq, hi, wf, hr, acc, hu, hv⟩ := h1 u v rfl
  have l := congrArg List.length hr
  rw [length_bytesV, E.reqBytes_eq, length_bytes, List.length_append] at l
  have l' := length_ctWords (P := E.P) rq.ct
  replace l : 8 * ctLen E.P ≤ req.val.length := by rw [l, ← l']; omega
  have l3 := ctLen_le h
  dsimp only
  step with decrypt_spec h srv.st.deref u.deref v.deref (S := k.coins.S) (c := rq.ct)
    (by rw [deref_val]; exact hs.st) (by rwa [deref_val]) (by rwa [deref_val]) as ⟨z, hz⟩
  step with ct_words_spec h as ⟨nw, hnw⟩
  step as ⟨i, hi'⟩
  step as ⟨s, hs1, ls1⟩
  have pre : bytesV s.val = Ct.enc (P := E.P) rq.ct := by
    rw [hs1, bytesV_prefix, hr, hi', hnw]
    exact E.take_reqBytes rq
  obtain ⟨o, eo, rs, r1, r2⟩ := WP.spec_imp_exists
    (respond_spec E srv.key.kid info s z.deref tag rq.ct hi pre (by rw [deref_val]; exact hz))
  rw [eo]
  simp only [bind_tc_ok, WP.spec_ok]
  refine ⟨fun _ => ⟨tag, rq, hi, wf, hr⟩, fun tag' rq' a _ c => ⟨some rs, ?_, r2⟩⟩
  obtain rfl : tag = tag' := Subtype.ext (Subtype.ext (hi.symm.trans a))
  obtain rfl : rq = rq' := E.reqBytes_inj (hr.symm.trans c)
  rw [hs.key.kid] at r1
  rw [E.val_evaluate, if_pos acc]
  exact congrArg (Option.map some) r1

end Sylvanite.Impl
