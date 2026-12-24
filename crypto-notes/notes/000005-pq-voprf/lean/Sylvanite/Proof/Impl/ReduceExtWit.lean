import Meta.Num
import Sylvanite.Proof.Impl.ReduceExtDefs
import Sylvanite.Proof.Impl.ProtoServe
/-! The extracted table, and the slots of a witness. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Consts Client Matrix

theorem interpolate_list {F : Type} [Field F] {S : List ℕ} (hS : S.Nodup) (pt r : ℕ → F) :
    Lagrange.interpolate S.toFinset pt r = ∑ j ∈ range S.length,
      Polynomial.C (r (S.getD j 0)) * Lagrange.basis (range S.length) (fun j => pt (S.getD j 0)) j := by
  have inj : Set.InjOn (S.getD · 0) (range S.length) := fun i hi j hj e => by
    have hi : i < S.length := by simpa using hi
    have hj : j < S.length := by simpa using hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
    exact (hS.getElem_inj_iff).1 e
  have im : S.toFinset = (range S.length).image (S.getD · 0) := by
    ext x
    simp only [List.mem_toFinset, mem_image, mem_range, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, (List.getD_eq_getElem _ _ hi).trans e⟩,
      fun ⟨i, hi, e⟩ => ⟨i, hi, (List.getD_eq_getElem _ _ hi).symm.trans e⟩⟩
  rw [Lagrange.interpolate_apply, im, sum_image inj]
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have er : ((range S.length).image (S.getD · 0)).erase (S.getD j 0) =
      ((range S.length).erase j).image (S.getD · 0) := by
    ext x
    simp only [mem_erase, mem_image]
    exact ⟨fun ⟨n, i, hi, e⟩ => ⟨i, ⟨by rintro rfl; exact n e.symm, hi⟩, e⟩,
      fun ⟨i, ⟨n, hi⟩, e⟩ => ⟨fun e' => n (inj hi hj (e.trans e')), i, hi, e⟩⟩
  rw [Lagrange.basis, Lagrange.basis, er, prod_image (inj.mono (by simp))]

theorem extract_spec (hg : GatherSpec) (hb : BasisSpec) {q η d B m e : ℕ} [Fact q.Prime]
    {St Msg X : Type} {z : zq.Zq} {p : nizk_a.ParamsA} (t : trie.Trie VecU)
    (Λ : Log _ (Ans St Msg (Leaf (ZMod q) (TailA.Row m e) η) Digest X))
    (rt : Array U64 num(digestWords)#usize) (gm cm : Slice VecU) (Γ : Fin η → TailA.Row m e → ZMod q)
    (Cm : Polys (ZMod q) η d) (hz : Zq.WF z q) (hp : ParamsA.WF q p B) (hm : p.m.val = m) (he : p.e.val = e)
    (hη : p.decs.eta.val = η) (hd : p.decs.d1.val = d + 1) (hi : IndexRep (Decs.dom p.decs) (TailA.rowIx m e) t Λ)
    (h1 : IsMat q η (m + e + e) gm.val (ext2 fun j i => Γ j ((TailA.rowIx m e).symm i)))
    (h2 : IsMat q η (d + 1) cm.val (ext2 Cm)) :
    extract.extract z p t rt gm cm ⦃ r => IsVec q (m * p.k.val) r.val (unroll m p.k.val fun i c =>
      (extRows (2 ^ p.decs.logn.val) (nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q))
        (committedFirst Λ p.decs.logn.val (digestV rt)) Γ Cm (.inl (.inl i))).coeff c) ⦄ := by
  have G := hg (TailA.rowIx m e) t Λ rt gm cm Γ Cm hz hp.decs (by rw [hp.nr, hm, he]) hη hd hi h1 h2
  dsimp only at G
  generalize committedFirst Λ p.decs.logn.val (digestV rt) = g at G ⊢
  set pt := nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q)
  set S := picked (2 ^ p.decs.logn.val) pt g Γ Cm with hS
  have nd : S.Nodup := (sort_nodup _ _).sublist (List.take_sublist ..)
  have ls : S.length ≤ d + 1 := List.length_take_le ..
  have lt : ∀ x ∈ S, x < 2 ^ p.decs.logn.val := fun x hx =>
    mem_range.1 (goodSet_subset ((mem_sort _).1 (List.mem_of_mem_take hx)))
  have q2 : q ≠ 2 := by have := hz.ok; rintro rfl; simp [QOk] at this
  have pinj := nttPoint_injOn (neg_one_ne_one q2) hp.decs.psi
  have hl : p.decs.d1.val ≤ 2 ^ 15 := by
    have := hp.decs.d1.2; have := hp.decs.lc.2; have := hp.decs.logn
    exact le_trans ‹_ ≤ 2 ^ _› (Nat.pow_le_pow_right (by omega) (by omega))
  have kd := hp.d1
  have k10 := hp.sizes.2
  have m12 := hp.decs.rows.2.1
  have nr := hp.nr
  have mk : m * p.k.val ≤ 2 ^ 12 * 2 ^ 10 := Nat.mul_le_mul (by omega) k10
  have um := usize_max_ge
  unfold extract.extract
  rw [← bind_assoc]
  refine spec_bind' G ?_
  rintro ⟨xs, cols⟩ ⟨hx, hc⟩
  refine spec_bind' (hb xs.deref p.decs.d1 _ hz hx.drf (fun i hi j hj e => ?_) (by omega) hl) fun bs hbs => ?_
  · have hi : i < S.length := by simpa using hi
    have hj : j < S.length := by simpa using hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
    exact nd.getElem_inj_iff.1 (pinj (by simpa using lt _ (List.getElem_mem hi))
      (by simpa using lt _ (List.getElem_mem hj)) e)
  unfold extract.extract_loop
  refine count_loop _ m (fun i (o : VecU) => IsVec q (i * p.k.val) o.val _) _ (by simpa using .nil _) ?_ ?_
  · intro o i hi ho
    have : (i.val + 1) * p.k.val ≤ m * p.k.val := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    dsimp only
    unfold extract.extract_loop.body
    rw [if_pos (by scalar_tac)]
    step with column_spec' cols.deref i hc.drf (by omega) as ⟨v, hv⟩
    step with lincomb_spec hz v.deref bs.deref p.k hv.drf hbs.drf le_rfl (by omega)
      (show S.length ≤ _ by omega) as ⟨w, hw⟩
    step with extend_u64 o w.deref (by rw [deref_val, ho.len, hw.len]; omega) as ⟨o', ho'⟩
    step as ⟨i', hi'⟩
    refine ⟨_, _, rfl, hi', ?_⟩
    rw [ho', deref_val, Nat.succ_mul]
    refine ho.extend hw fun c hc => ?_
    have e1 : (i.val * p.k.val + c) / p.k.val = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
    have e2 : (i.val * p.k.val + c) % p.k.val = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    simp only [unroll, LinearMap.coe_mk, AddHom.coe_mk, e1, e2]
    rw [dif_pos ⟨hi, by omega⟩, extRows, show List.take _ _ = S from rfl, interpolate_list nd,
      Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, ext0_fin _ (show i.val < m + e + e by omega)]
    congr 2
    rw [Equiv.symm_apply_eq]; rfl
  · intro o i hi
    dsimp only
    unfold extract.extract_loop.body
    rw [if_neg (by scalar_tac)]

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem first_blocks_spec (h : Ctx.WF cx C) (w : Slice U64) {n f} (hw : IsVec P.q n w.val f)
    (hn : n = P.G * (P.n * P.N) + P.G * ((P.e + 1) * P.m * P.N)) :
    serve.first_blocks cx w ⦃ r => IsVec P.q (P.G * (P.m * P.N)) r.val fun j =>
      f (P.G * (P.n * P.N) + j / (P.m * P.N) * ((P.e + 1) * P.m * P.N) + j % (P.m * P.N)) ⦄ := by
  have lw : w.val.length ≤ Usize.max := w.property
  rw [hw.len] at lw
  have hG := h.num.cts
  have le : P.m * P.N ≤ (P.e + 1) * P.m * P.N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  unfold serve.first_blocks
  step with len_n_spec h as ⟨a, ha⟩
  have : cx.s.cts.val * a.val ≤ Usize.max := by rw [hG, ha]; omega
  step as ⟨o, ho⟩
  step with len_beta_spec h as ⟨lb, hlb⟩
  step with len_m_spec h as ⟨lm, hlm⟩
  rw [hG, ha] at ho
  rw [← ho, ← hlb] at hn
  rw [← ho, ← hlb, ← hlm]
  rw [← hlb, ← hlm] at le
  unfold serve.first_blocks_loop
  refine count_loop _ P.G (fun i (x : VecU) => IsVec P.q (i * lm.val) x.val _) _ (by simpa using .nil _) ?_ ?_
  · intro x g hg hx
    have b1 : (g.val + 1) * lb.val ≤ P.G * lb.val := Nat.mul_le_mul_right _ hg
    have b2 : g.val * lm.val ≤ g.val * lb.val := Nat.mul_le_mul_left _ le
    rw [Nat.succ_mul] at b1
    have := hw.len
    dsimp only
    unfold serve.first_blocks_loop.body
    rw [if_pos (by scalar_tac)]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s, hs, ls⟩
    have hs' := hw.slice (lo := i2.val) (hi := i3.val) (by omega)
    rw [← hs, show i3.val - i2.val = lm.val by omega] at hs'
    step with extend_u64 x s (by rw [hx.len, hs'.len]; omega) as ⟨x', hx'⟩
    step as ⟨g', hg'⟩
    refine ⟨_, _, rfl, hg', ?_⟩
    rw [hx', Nat.succ_mul]
    refine hx.extend hs' fun c hc => ?_
    rw [Nat.add_comm (g.val * lm.val), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc, h2, h1]
  · intro x g hg
    dsimp only
    unfold serve.first_blocks_loop.body
    rw [if_neg (by scalar_tac)]

/-- Centring, then the slots. -/
theorem centre_slots (h : Ctx.WF cx C) (a : Slice U64) {f} (ha : IsVec P.q (P.G * (P.m * P.N)) a.val f)
    {x : Fin P.G → Fin P.m → P.Rq} (hx : ∀ (g : Fin P.G) (i : Fin P.m) (c : Fin P.N), f ((g * P.m + i) * P.N + c) = Neg.coeff (x g i) c)
    {α} (k : alloc.vec.Vec (fp.Fp num(limbs)#usize) → Result α) (post : α → Prop)
    (hk : ∀ r, Fps P.p r.val (P.slots fun g i => Neg.lift (x g i)) → k r ⦃ post ⦄) :
    (do let v ← cx.rg.zq.vcentre a; let r ← cx.slots v.deref; k r) ⦃ post ⦄ := by
  have lt : ∀ (g : Fin P.G) (i : Fin P.m), g * P.m + i < P.G * P.m := fun g i => idx_lt g i
  have hc : Coefs P.q P.N a.val fun u : Fin (P.G * P.m) => cf P.q P.N a.val u :=
    .of_eq (by rw [ha.len, mul_assoc]) ha.bd
  have hc' : ∀ (g : Fin P.G) (i : Fin P.m), cf P.q P.N a.val (g * P.m + i) = x g i := fun g i => by
    rw [← Neg.ofCoeff_coeff (x g i), cf]
    congr 1; funext c
    rw [← hx]
    exact ha.val _ (by rw [← mul_assoc]; exact idx_lt ⟨_, lt g i⟩ c)
  step with vcentre_coefs h a hc as ⟨v, h1, h2⟩
  have h3 : ICoefs2 P.N v.deref.val fun g i => Neg.lift (x g i) := by
    rw [deref_val]
    refine ⟨h1.len, fun g i => ?_⟩
    rw [← hc']
    exact h1.eq ⟨_, lt g i⟩
  step with ctx_slots_spec h v.deref h3 (by rwa [deref_val]) as ⟨r, hr⟩
  exact hk r hr

theorem slots_of_spec (h : Ctx.WF cx C) (hp : PaShape cx.pa P) (key : keygen.Key) (tw : phash.Tweak)
    (u v w : Slice U64) {K : P.FullKey} {x} {ct : P.Ct} {f}
    (hm : KeyMat C.logN h.rg.root cx.pa.shape key.mx.val (keyM K))
    (hx : Vals h.rg tw.hh.val fun _ : Fin 1 => x) (hu : Coefs2 P.q P.N u.val ct.u)
    (hv : Coefs2 P.q P.N v.val ct.v) (hw : IsVec P.q cx.pa.nw.val w.val f) :
    serve.slots_of cx key tw u v w ⦃ r => Fps P.p r.mu.val (toWit (witOf (ringF P.N f))).mu ∧
      Fps P.p r.gamma.val ((toWit (witOf (ringF P.N f))).gamma K ct) ⦄ := by
  have hz := h.rg.zq
  have hG := h.num.cts
  have N0 : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
  unfold serve.slots_of
  refine client_head h hp tw.hh.deref u v (by rwa [deref_val]) hu hv _ _ fun x0 x1 c h0 h1 hc => ?_
  step with forward_flat h.rg.nttOk hp key.mx.deref x0.deref x1.deref w K x (by rwa [deref_val]) h0.drf h1.drf hw
    as ⟨y, hy⟩
  step with nvsub_spec hz c.deref y.deref hc.drf hy.drf as ⟨ev, he⟩
  have le := he.len
  have um : ev.val.length ≤ Usize.max := ev.property
  have ne : cx.pa.ne.val = P.G * (P.n * P.N) + P.G * (P.m * P.N) + P.G * (P.e * P.m * P.N) := by
    rw [hp.ne]; ring
  step with len_n_spec h as ⟨a, ha⟩
  have : cx.s.cts.val * a.val ≤ Usize.max := by rw [hG, ha]; omega
  step as ⟨lr, hlr⟩
  step with len_m_spec h as ⟨b, hb⟩
  have : cx.s.cts.val * b.val ≤ Usize.max := by rw [hG, hb]; omega
  step as ⟨lw, hlw⟩
  rw [hG, ha] at hlr
  rw [hG, hb] at hlw
  step with first_blocks_spec h w hw (by rw [hp.nw, hp.nW_eq, hp.copies, hp.n, hp.nb]; ring) as ⟨fb, hfb⟩
  refine centre_slots h fb.deref hfb.drf (x := fun g i => (toWit (witOf (ringF P.N f))).β g (0, i))
    (fun g i c => ?_) _ _ fun mu hmu => ?_
  · have e : (g * P.m + i) * P.N + c = (i * P.N + c) + g * (P.m * P.N) := by ring
    have l : i * P.N + c < P.m * P.N := idx_lt i c
    rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l]
    simp only [toWit, witOf, ringF, Neg.coeff_ofCoeff, ixW_β]
    congr 1; simp; ring
  step as ⟨i3, h3⟩
  step as ⟨s, hs, ls⟩
  have hs' := he.slice (lo := lr.val) (hi := i3.val) (by omega)
  rw [← hs, show i3.val - lr.val = P.G * (P.m * P.N) by omega] at hs'
  refine centre_slots h s hs' (x := fun g i => (toWit (witOf (ringF P.N f))).wh K ct g i)
    (fun g i c => ?_) _ _ fun ga hga => by simpa using ⟨hmu, hga⟩
  have e : lr.val + ((g * P.m + i) * P.N + c) = (P.G * P.n + (g * P.m + i)) * P.N + c := by rw [hlr]; ring
  have e1 : ∀ a : ℕ, (a * P.N + c) / P.N = a := fun a => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ N0, Nat.div_eq_of_lt c.2, Nat.zero_add]
  have e2 : ∀ a : ℕ, (a * P.N + c) % P.N = c := fun a => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]
  have e3 : ctRing ct (P.G * P.n + (g * P.m + i)) = P.tq * ct.v g i := by
    rw [ctRing, if_neg (by omega), Nat.add_sub_cancel_left, Nat.add_comm (g * P.m),
      Nat.add_mul_div_right _ _ i.pos, Nat.div_eq_of_lt i.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2,
      Nat.zero_add, ext0_fin _ g.2, ext0_fin _ i.2]
  rw [e, clM_mul hp, coefF, coefF, e1, e2, mulR_w hp, e3, ext0_fin _ c.2, ext0_fin _ c.2]
  have : (toWit (witOf (ringF P.N f))).wh K ct g i = P.tq * ct.v g i - P.tq *
      (K.Bᵀ *ᵥ (toWit (witOf (ringF P.N f))).r g + K.V *ᵥ (toWit (witOf (ringF P.N f))).β g) i := by
    simp only [Params.ClWit.wh, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [this, map_sub]; rfl

end Sylvanite.Impl
