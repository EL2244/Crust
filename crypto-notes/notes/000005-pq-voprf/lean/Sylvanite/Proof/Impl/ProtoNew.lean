import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.ProtoNew
import Sylvanite.Proof.Impl.ProtoCtx
import Sylvanite.Proof.Impl.ProtoAgrees
import Sylvanite.Proof.Impl.ExtMul
import Sylvanite.Proof.Impl.FpInst
/-! `Ctx::new` builds well-formed tables for each suite. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Suites

theorem log2_loop (f : Usize → Result (ControlFlow Usize Usize)) (n : Usize) (hn : n.val ≤ 2 ^ 20)
    (hf : ∀ k, f k = params_ctx.log2_loop.body n k) :
    loop f 0#usize ⦃ r => n.val ≤ 2 ^ r.val ∧ ∀ j < r.val, 2 ^ j < n.val ⦄ := by
  apply loop.spec_decr_nat (fun k : Usize => 21 - k.val)
    (fun k => k.val ≤ 20 ∧ ∀ j < k.val, 2 ^ j < n.val)
  · rintro k ⟨h1, h2⟩
    rw [hf]
    unfold params_ctx.log2_loop.body
    have b : 2 ^ k.val ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) h1
    have : k.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
    step as ⟨i, hi⟩
    have e : i.val = 2 ^ k.val := by
      rw [hi, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
    split
    · have lt : 2 ^ k.val < n.val := by scalar_tac
      have : k.val < 20 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)
      step as ⟨k1, hk⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hk ▸ hj) with h | rfl
      exacts [h2 j h, lt]
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, h2⟩
  · simp

theorem log2_spec (n : Usize) {k : ℕ} (hn : n.val = 2 ^ k) (hk : n.val ≤ 2 ^ 20) :
    params_ctx.log2 n ⦃ r => r.val = k ⦄ := by
  apply WP.spec_mono (log2_loop _ n hk fun _ => rfl)
  rintro r ⟨h1, h2⟩
  rw [hn] at h1 h2
  have := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 h1
  by_contra c
  exact absurd (h2 k (by omega)) (lt_irrefl _)

theorem widen_spec (a : Slice I32) :
    params_ctx.widen a ⦃ r => r.length = a.length ∧ ∀ i < a.length, gi r.val i = a.val[i]!.val ⦄ := by
  unfold params_ctx.widen params_ctx.widen_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec I64 × Usize => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ p.1.val.length = p.2.val ∧
      ∀ i < p.2.val, gi p.1.val i = a.val[i]!.val)
  · rintro ⟨o, i⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold params_ctx.widen_loop.body
    dsimp only
    split
    · have hi : i.val < a.length := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨o1, ho⟩
      step as ⟨i1, h1⟩
      refine ⟨by omega, by simp [ho, a2, h1], fun j hj => ?_, by omega⟩
      rw [ho]; unfold gi
      by_cases c : j < i.val
      · rw [← a3 j c]; unfold gi; simp_lists
      · rw [show j = o.val.length + 0 by omega, show (o.val ++ [y])[o.val.length + 0]! = y by simp_lists,
          hy, hx, a2]
        simp
    · simp only [WP.spec_ok]
      have e : i.val = a.length := by scalar_tac
      exact ⟨a2.trans e, e ▸ a3⟩
  · simp

theorem inverses_spec {r : ring.Ring} {q : ℕ} [Fact q.Prime] (h : Zq.WF r.zq q) (a : Slice U64)
    (ha : Bd q a.val) : params_ctx.inverses r a ⦃ o => o.length = a.length ∧ Bd q o.val ∧
      ∀ i < a.length, vw q o.val i = (vw q a.val i)⁻¹ ⦄ := by
  unfold params_ctx.inverses params_ctx.inverses_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧
      Blocks q 1 p.2.val p.1.val fun i _ => (vw q a.val i)⁻¹)
  · rintro ⟨o, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold params_ctx.inverses_loop.body
    dsimp only
    split
    · have hi : i.val < a.length := by scalar_tac
      have := a2.len
      step as ⟨x, hx⟩
      have := inv_spec h x (hx ▸ ha.get _)
      step with this as ⟨y, y1, y2⟩
      step as ⟨o1, ho⟩
      step as ⟨i1, h1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, h1]
      refine a2.append rfl (Bd_iff'.2 (by simpa using y1)) fun c hc => ?_
      obtain rfl : c = 0 := by omega
      rw [← vw_get q hi, ← hx, ← y2]; rfl
    · simp only [WP.spec_ok]
      have e : i.val = a.length := by scalar_tac
      exact ⟨by simpa [e] using a2.len, a2.red, fun j hj => by simpa using a2.eq j (e ▸ hj) 0 one_pos⟩
  · exact ⟨by simp, Blocks.nil _ _ _⟩

theorem pmul_le_spec (x y : Usize) (a b : ℕ) (hx : x.val ≤ a) (hy : y.val ≤ b) (h : a * b ≤ 2 ^ 24) :
    x * y ⦃ r => r.val ≤ a * b ⦄ := by
  have := Nat.mul_le_mul hx hy
  step as ⟨r, hr⟩
  omega

variable {s : params.Suite} {P : Params} {C : Consts P}

theorem params_a_total (h : Agrees s C) (hs : clientSmall s) {z : zq.Zq} (hz : Zq.WF z P.q) :
    nizk.params_a s z ⦃ _ => True ⦄ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.small
  rw [← h.deg] at h1; rw [← h.n] at h2; rw [← h.m] at h3; rw [← h.cts] at h4
  have t := h.tau
  rw [h.q] at c7 c8
  have := hz.gt
  have := hz.q_eq
  unfold nizk.params_a nizk.seg nizk.root
  step as ⟨i, _⟩
  step as ⟨d1, _⟩
  step as ⟨i1, _⟩
  step with pmul_le_spec _ _ 1 16 as ⟨nx, _⟩
  step with pmul_le_spec _ _ 16 16 as ⟨i2, _⟩
  step with pmul_le_spec _ _ 256 1024 as ⟨lr, _⟩
  step with pmul_le_spec _ _ 16 2 as ⟨i3, _⟩
  step with pmul_le_spec _ _ 32 16 as ⟨i4, _⟩
  step with pmul_le_spec _ _ 512 1024 as ⟨lb, _⟩
  step with pmul_le_spec _ _ 16 16 as ⟨i5, _⟩
  step with pmul_le_spec _ _ 256 1024 as ⟨lw, _⟩
  step with pmul_le_spec _ _ 16 16 as ⟨i6, _⟩
  step with pmul_le_spec _ _ 256 1024 as ⟨lx, _⟩
  step as ⟨nw, _⟩
  have um : 8 ≤ Usize.max := by scalar_tac
  step as ⟨s11, e1⟩
  have l1 : s11.val.length = 1 := by simp [e1]
  step as ⟨s12, e2⟩
  have l2 : s12.val.length = 2 := by simp [e2, l1]
  step as ⟨s13, e3⟩
  have l3 : s13.val.length = 3 := by simp [e3, l2]
  step as ⟨s14, e4⟩
  have l4 : s14.val.length = 4 := by simp [e4, l3]
  step as ⟨i7, _⟩
  step as ⟨i8, _⟩
  step as ⟨s15, _⟩
  step as ⟨s21, _⟩
  step as ⟨j0, _⟩
  step as ⟨j1, _⟩
  step as ⟨j2, _⟩
  step with pow_spec hz as ⟨i9, _⟩
  step as ⟨i10, _⟩
  have := log2_loop (fun b => nizk.log2_ceil_loop.body d1 b) d1 (by scalar_tac) fun _ => rfl
  unfold nizk.log2_ceil nizk.log2_ceil_loop
  step with this as ⟨i11, _⟩
  step as ⟨i12, _⟩
  step as ⟨i13, _⟩
  step as ⟨i14, _⟩
  step as ⟨i15, _⟩
  step with Ext.new_spec hz as ⟨e, _⟩
  step as ⟨i16, _⟩
  step as ⟨i17, _⟩
  step as ⟨i18, _⟩
  step as ⟨i19, _⟩
  step as ⟨i20, _⟩
  step as ⟨i21, _⟩
  step as ⟨i22, _⟩
  step as ⟨i23, _⟩
  step with pmul_le_spec _ _ 2 16 as ⟨i24, _⟩

theorem ring_new_spec' (uq psi : U64) (logn : Usize) {q N k : ℕ} {ψ : ZMod q} (e1 : uq.val = q)
    (e2 : logn.val = k) (e3 : N = 2 ^ k) (e4 : (psi.val : ZMod q) = ψ) (hq : QOk q) (hp : q.Prime)
    (hl : k ≤ 15) (hpsi : psi.val < q) (h : ψ ^ N = -1) :
    ring.Ring.new uq psi logn ⦃ r => Ring.WF r q N k ψ ⦄ := by
  subst e1 e2 e3 e4; exact Ring.new_spec uq psi logn hq hp hl hpsi h

theorem ctx_new_spec (h : Agrees s C) (k : NewOk s C) :
    params_ctx.Ctx.new s ⦃ cx => cx.s = s ∧ Ctx.WF cx C ⦄ := by
  obtain ⟨h1, -⟩ := h.small
  have N0 : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
  have eq := h.q
  have eN := h.deg
  have ed := h.d
  have kd := k.d
  have := k.q.gt
  have c8 := k.client.2.2.2.2.2.2.2
  have hlog : C.logN ≤ 15 := by
    by_contra c
    have : 2 ^ 15 ≤ 2 ^ C.logN := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← C.hN] at this; omega
  unfold params_ctx.Ctx.new params.FP_BYTES
  have := new_spec s.q (eq ▸ k.q)
  step with this as ⟨z, hz⟩
  rw [eq] at hz
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = P.N := by rw [hi1, ← eN]; simp
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with pow_spec hz as ⟨psi, p1, p2⟩
  have := log2_spec s.deg (eN.trans C.hN) (by omega)
  step with this as ⟨lg, hlg⟩
  have := ring_new_spec' s.q psi lg eq hlg C.hN
    (by rw [p2, hi3, hi, hi2, e1, eq]; exact k.psi) k.q Fact.out hlog p1 C.hψ
  step with this as ⟨rg, hrg⟩
  simp only [lift, bind_tc_ok]
  have := fp_new_spec (L := num(limbs)#usize) (Array.to_slice params_prf.PRF_P) num(fpBytes)#usize k.pok
    (by rw [Array.val_to_slice]; exact k.p.1) (by rw [Array.val_to_slice]; decide +kernel) k.p.2.1 k.p.2.2
    (by decide +kernel)
  step with this as ⟨fc, hfc, hnb⟩
  step as ⟨s2, s21, s22⟩
  step with widen_spec as ⟨t, t1, t2⟩
  have tl : t.val.length = P.d := by scalar_tac
  have ht : zpoly P.d t.val = P.t := by
    ext j
    have := j.2
    have l256 : s.t.val.length = 256 := s.t.property
    rw [coeff_zpoly, t2 _ (t1 ▸ (show j.val < t.val.length by omega)), ← k.t, s21,
      List.getElem!_slice _ _ _ _ ⟨by simp only [Array.val_to_slice]; omega, by simp; omega⟩]
    simp
  rw [← apply_ite Result.ok, ← apply_ite Result.ok]
  simp only [bind_tc_ok]
  step with from_wide_spec hfc as ⟨f, hf⟩
  step with from_wide_spec hfc as ⟨f1, hf1⟩
  rw [Array.val_to_slice, k.y0] at hf
  rw [Array.val_to_slice, k.tp0] at hf1
  have := slots_new_spec hfc t.deref (by omega) k.l1 (by rw [deref_val, tl]) (by rw [deref_val, ht])
    hf hf1
  step with this as ⟨sl, hsl⟩
  have := embed_spec hrg s.s t.deref h.s' (by simp only [Slice.length, deref_val, tl])
  step with this as ⟨th, hth⟩
  rw [deref_val, ht] at hth
  have := inverses_spec hrg.zq th.deref (by rw [deref_val]; exact hth.red)
  step with this as ⟨ti, i1', i2', i3'⟩
  simp only [Slice.length, deref_val] at i1' i3'
  obtain ⟨pa, epa, -⟩ := WP.spec_imp_exists (params_a_total h k.client hrg.zq)
  simp only [epa, bind_tc_ok, WP.spec_ok, true_and]
  refine ⟨h, hrg, ?_, hfc, by rw [hnb]; rfl, hsl, hth, ⟨i1'.trans hth.len, i2', fun u => ?_⟩, epa, rfl⟩
  · have b1 := hrg.zq.bits_lo
    have b2 := hrg.zq.bits_hi
    have a1 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (b1.trans_lt k.qb.2)
    have a2 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (k.qb.1.trans_lt b2)
    show rg.zq.bits.val = _
    omega
  · funext c
    have e := congrFun (hth.eq u) c
    have m := congrFun (congrArg (Neg.ntt C.logN C.ψ hrg.root) P.tq_mul_tinv) c
    rw [map_mul, map_one, Pi.mul_apply, Pi.one_apply] at m
    unfold blk at e ⊢
    rw [i3' _ (by rw [hth.len]; exact idx_lt u c), e]
    exact (eq_inv_of_mul_eq_one_right m).symm

theorem zmod_pow_eq {q a e ψ : ℕ} (h : PrimeCert.powMod a e q = ψ % q) :
    (a : ZMod q) ^ e = ψ := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', ← PrimeCert.powMod_eq, h]

theorem zmod_int_eq {p a : ℕ} {b : ℤ} (h : (a : ℤ) % p = b % p) : (a : ZMod p) = (b : ℤ) := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff']; exact h

theorem pseq_ofList (d : ℕ) [NeZero d] (a : List ℤ) : Neg.seq (Neg.ofList d a) 0 = a.getD 0 0 := by
  rw [Neg.seq, dif_pos (Nat.pos_of_ne_zero (NeZero.ne d)), Neg.ofList, Neg.coeff_ofCoeff]

set_option maxRecDepth 4000 in
protected theorem _root_.Sylvanite.SuiteId.newOk (s : SuiteId) : NewOk s.rust s.C where
  client := by cases s <;> decide +kernel
  q := by cases s <;> decide +kernel
  qb := by cases s <;> decide +kernel
  psi := by cases s <;> exact zmod_pow_eq (by decide +kernel)
  pok := by cases s <;> exact pok3
  p := by cases s <;> decide +kernel
  d := by cases s <;> decide +kernel
  l1 := by rw [Neg.l1, s.t_l1]; cases s <;> decide
  t := fun i => by cases s <;> exact ((congrFun (Neg.coeff_ofCoeff _) i).trans (by revert i; decide +kernel)).symm
  y0 := by cases s <;> exact zmod_int_eq (by decide +kernel)
  tp0 := by cases s <;> exact (zmod_int_eq (by decide +kernel)).trans (congrArg _ (pseq_ofList _ _).symm)

protected theorem _root_.Sylvanite.SuiteId.new (s : SuiteId) : params_ctx.Ctx.new s.rust ⦃ cx => cx.s = s.rust ∧ Ctx.WF cx s.C ⦄ :=
  ctx_new_spec s.agrees s.newOk

end Sylvanite.Impl
