import Sylvanite.Proof.Impl.ReduceKeys
/-! code/reduce, keys.rs: the three key builders and their numbers of words. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix
set_option linter.unusedVariables false

namespace Sylvanite.Impl.Reduce
open Params Spec.Sample Cost
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem run_do {α β} (p : Sampler α) (f : α → Sampler β) (s) :
    (p >>= f).run s = (f (p.run s).1).run (p.run s).2 := Sampler.run_bind p f s

theorem words_p_spec (h : Ctx.WF cx C) : keys.words_p cx ⦃ r => r.val = encW P ∧ r.val ≤ 2 ^ 17 ⦄ := by
  unfold keys.words_p
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : P.n * P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : P.n * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : P.m * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : cx.s.tau.val * cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  have : cx.s.n.val * cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  have : cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  have : cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  step as ⟨i, e⟩
  rw [hn, etm] at e
  step with small_words_spec h i e n4 as ⟨i1, e1, _⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [hm, etm] at e3
  step with small_words_spec h i3 e3 n5 as ⟨i4, e4, _⟩
  step as ⟨i5, e5⟩
  have : cx.s.tau.val * params.FP_WORDS.val = (P.e + 1) * 12 := by rw [ht, e12]
  step as ⟨i7, e7⟩
  step as ⟨r, er⟩
  unfold encW cbdW; omega

/-- The words hold the matrix of uniform elements that starts at element `a` of the `n` drawn. -/
theorem matAt_vals (h : Ctx.WF cx C) {l c : List U64} {o r w n a : ℕ} {κ : Type} (ix : κ ≃ Fin w)
    (hv : Vals h.rg l fun i : Fin (r * w) => eltAt P (tape c (o + 5 * a * P.N)) i)
    (hn : a + r * w ≤ n) : MatVals h.rg l fun i j =>
      matAt r ix ((unifS P n).run (tape c o)).1 a i (ix.symm j) := by
  refine matVals_iff.2 ?_
  convert hv using 2 with u
  have := u.2
  simp only [matAt, Matrix.of_apply, Equiv.apply_symm_apply, fin_prod_val]
  rw [run_unifS _ _ _ (by omega), eltAt_shift]

theorem key_b_spec (h : Ctx.WF cx C) (a0 y : Slice U64) (i : Usize) (c : Slice U64) {A : P.MatA}
    {b : Fin P.n → P.Rq} (j : Fin P.m) (ha : Coefs2 P.q P.N a0.val A) (hy : Coefs P.q P.N y.val b)
    (hi : i.val = j) (hc : colBW P ≤ c.length) :
    keys.key_b cx a0 y i c ⦃ st => let o := ((colB j A b).run (tape c.val 0)).1
      StartRep h st (o.1 0) (Fin.tail o.1) A o.2 ⦄ := by
  unfold keys.key_b
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : P.n * P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : P.n * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : P.m * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : cx.s.tau.val * cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  have : cx.s.n.val * cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  have : cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  have : cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  unfold colBW encW cbdW at hc
  step as ⟨i1, e1⟩
  rw [hn, hm] at e1
  step with small_words_spec h i1 e1 (by omega) as ⟨o1, f1, _⟩
  step as ⟨o2, f2⟩
  step as ⟨i2, e2⟩
  rw [hn, etm] at e2
  step with small_words_spec h i2 e2 n4 as ⟨i3, e3, _⟩
  step as ⟨o3, f3⟩
  step with small_words_spec h i2 e2 n4 as ⟨i4, e4, _⟩
  step as ⟨o4, f4⟩
  step as ⟨i5, e5'⟩
  rw [hm, etm] at e5'
  step with small_words_spec h i5 e5' n5 as ⟨i6, e6, _⟩
  step as ⟨o5, f5⟩
  step with ntt_of_spec h.rg a0 (coefs2_iff.1 ha) as ⟨a, ha⟩
  replace ha := matVals_iff.2 ha
  step with small_spec h i1 c 0#usize (Equiv.refl _) e1 (by omega) (by simp only [show (0#usize).val = 0 from rfl]; omega) as ⟨s, hs⟩
  step with small_spec h i1 c o1 (Equiv.refl _) e1 (by omega) (by omega) as ⟨e, he⟩
  step with sample_spec h a.deref s.deref e.deref _ _ _ hn hn hm (deref_val _ ▸ ha) (deref_val _ ▸ hs)
    (deref_val _ ▸ he) (by omega) (by omega) (by omega) as ⟨re, hre⟩
  step with words_p_spec h as ⟨i7, e7, _⟩
  step as ⟨i8, e8⟩
  unfold encW cbdW at e7
  have : 5 * (P.n * P.m) * P.N = P.n * P.m * P.N * 5 := by ring
  step with uniform_ring_spec h i1 c i8 e1 (by omega) as ⟨x, hx⟩
  replace hx := matAt_vals h (a := 0) (n := P.n * P.m) (o := i8.val) (c := c.val) (Equiv.refl _)
    (by simpa using hx) (by omega)
  step with ntt_of_spec h.rg y hy as ⟨yv, hyv⟩
  step with mix_spec h _ _ _ i x.deref yv.deref re.deref j hd hn hm hi (deref_val _ ▸ hx)
    (deref_val _ ▸ hyv) (deref_val _ ▸ hre) (by omega) as ⟨bb, hb⟩
  step with small_spec h i2 c o2 (colIx P) e2 n4 (by omega) as ⟨pr, hpr⟩
  step with transpose_spec h.rg _ a.deref _ _ hd hn hn (deref_val _ ▸ ha) as ⟨at', hat⟩
  step with small_spec h i2 c o3 (colIx P) e2 n4 (by omega) as ⟨pu, hpu⟩
  step with sample_spec h at'.deref pr.deref pu.deref _ _ _ hn hn etm (deref_val _ ▸ hat)
    (deref_val _ ▸ hpr) (deref_val _ ▸ hpu) (by omega) (by omega) (by omega) as ⟨u, hu⟩
  step with transpose_spec h.rg _ bb.deref _ _ hd hn hm (deref_val _ ▸ hb) as ⟨bt, hbt⟩
  step with small_spec h i5 c o4 (colIx P) e5' n5 (by omega) as ⟨pv, hpv⟩
  step with sample_spec h bt.deref pr.deref pv.deref _ _ _ hm hn etm (deref_val _ ▸ hbt)
    (deref_val _ ▸ hpr) (deref_val _ ▸ hpv) (by omega) (by omega) (by omega) as ⟨v, hv⟩
  step with wides_spec h _ c o5 ht (by omega) as ⟨k, hk⟩
  simp only [colB, run_do, run_cbdS, run_wideS, Sampler.run_pure]
  rw [show 0 + (P.n * P.m * P.N + 15) / 16 = o1.val by omega,
    show o1.val + (P.n * P.m * P.N + 15) / 16 = o2.val by omega,
    show o2.val + (P.n * ((P.e + 1) * P.m) * P.N + 15) / 16 = o3.val by omega,
    show o3.val + (P.n * ((P.e + 1) * P.m) * P.N + 15) / 16 = o4.val by omega,
    show o4.val + (P.m * ((P.e + 1) * P.m) * P.N + 15) / 16 = o5.val by omega,
    show o5.val + (P.e + 1) * 12 = i8.val by omega]
  exact start_spec h a bb u v _ ha hb hu hv (deref_val _ ▸ hk)

theorem key_uv_spec (h : Ctx.WF cx C) (m0 y0 : Slice U64) (i : Usize) (c : Slice U64)
    {M : Matrix (Fin P.n ⊕ Fin P.m) (Fin P.n) P.Rq} {y : Fin P.n ⊕ Fin P.m → P.Rq}
    (j : Fin ((P.e + 1) * P.m))
    (hM : Coefs2 P.q P.N m0.val fun r => M (finSumFinEquiv.symm r))
    (hy : Coefs P.q P.N y0.val fun r => y (finSumFinEquiv.symm r))
    (hi : i.val = j) (hc : colUVW P ≤ c.length) :
    keys.key_uv cx m0 y0 i c ⦃ st => let o := ((colUV j M y).run (tape c.val 0)).1
      StartRep h st (o.1 0) (Fin.tail o.1) o.2.1 o.2.2 ⦄ := by
  unfold keys.key_uv
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : P.n * P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : P.n * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : P.m * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : cx.s.tau.val * cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  have : cx.s.n.val * cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  have : cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  have : cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  unfold colUVW encW cbdW at hc
  step as ⟨i1, e1⟩
  rw [hn, etm] at e1
  step with small_words_spec h i1 e1 n4 as ⟨o1, f1, _⟩
  step as ⟨o2, f2⟩
  step as ⟨i2, e2⟩
  rw [hm, etm] at e2
  step with small_words_spec h i2 e2 n5 as ⟨i3, e3, _⟩
  step as ⟨o3, f3⟩
  step with words_p_spec h as ⟨o4, f4, _⟩
  unfold encW cbdW at f4
  step with ntt_of_spec h.rg m0 (coefs2_iff.1 hM) as ⟨mx, hmx⟩
  step with ntt_of_spec h.rg y0 hy as ⟨yv, hyv⟩
  have l1 := hmx.len
  have l2 := hyv.len
  have m1 : P.n * P.n ≤ 16 * 16 := Nat.mul_le_mul s2 s2
  have m2 : (P.n + P.m) * P.n = P.n * P.n + P.m * P.n := by ring
  have m3 : P.n * P.n * P.N ≤ (P.n + P.m) * P.n * P.N := Nat.mul_le_mul_right _ (by omega)
  have m4 : P.n * P.N ≤ (P.n + P.m) * P.N := Nat.mul_le_mul_right _ (by omega)
  have := mx.property
  have := yv.property
  have : cx.s.n.val * cx.s.n.val ≤ 256 := by rw [hn]; exact m1
  step as ⟨i4, e4⟩
  rw [hn] at e4
  have : i4.val * cx.s.deg.val = P.n * P.n * P.N := by rw [e4, hd]
  step as ⟨i5, e5'⟩
  step as ⟨sa, ha, _⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [hn, hm] at e7
  have : i7.val * cx.s.n.val ≤ 32 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i8, e8⟩
  rw [e7, hn] at e8
  have : i8.val * cx.s.deg.val = (P.n + P.m) * P.n * P.N := by rw [e8, hd]
  step as ⟨i9, e9⟩
  step as ⟨sb, hb, _⟩
  have ha : MatVals h.rg sa.val M.toRows₁ := by
    refine matVals_iff.2 ?_
    have := hmx.slice (s := 0) (m := P.n * P.n) (by omega)
    rw [← show sa.val = mx.val.slice (0 * P.N) ((0 + P.n * P.n) * P.N) by
      rw [ha, zero_mul, zero_add]; congr 1; omega] at this
    convert this using 2 with u
    simp only [toRows₁, Matrix.of_apply]
    congr 1
    · rw [eq_comm, Equiv.symm_apply_eq]; ext; simp [Fin.divNat]
    · ext; simp [Fin.modNat]
  have hb : MatVals h.rg sb.val M.toRows₂ := by
    refine matVals_iff.2 ?_
    have := hmx.slice (s := P.n * P.n) (m := P.m * P.n) (by omega)
    rw [← show sb.val = mx.val.slice (P.n * P.n * P.N) ((P.n * P.n + P.m * P.n) * P.N) by
      rw [hb, ← m2]; congr 1 <;> omega] at this
    convert this using 2 with u
    simp only [toRows₂, Matrix.of_apply]
    congr 1
    · rw [eq_comm, Equiv.symm_apply_eq]; ext
      simp [Fin.divNat, Nat.mul_add_div h.num.pos.1]
    · ext; simp [Fin.modNat]
  step with small_spec h i1 c 0#usize (colIx P) e1 n4 (by simp only [show (0#usize).val = 0 from rfl]; omega) as ⟨pr, hpr⟩
  step with small_spec h i1 c o1 (colIx P) e1 n4 (by omega) as ⟨pu, hpu⟩
  step with sample_spec h sa pr.deref pu.deref _ _ _ hn hn etm ha
    (deref_val _ ▸ hpr) (deref_val _ ▸ hpu) (by omega) (by omega) (by omega) as ⟨ru, hru⟩
  step with small_spec h i2 c o2 (colIx P) e2 n5 (by omega) as ⟨pv, hpv⟩
  step with sample_spec h sb pr.deref pv.deref _ _ _ hm hn etm hb
    (deref_val _ ▸ hpr) (deref_val _ ▸ hpv) (by omega) (by omega) (by omega) as ⟨rv, hrv⟩
  have k1 : (P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)) * P.N * 5 =
    5 * (P.n * ((P.e + 1) * P.m)) * P.N + 5 * (P.m * ((P.e + 1) * P.m)) * P.N := by ring
  step with uniform_ring_spec h i1 c o4 e1 (by omega) as ⟨x, hx⟩
  replace hx := matAt_vals h (a := 0) (n := P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m))
    (o := o4.val) (c := c.val) (colIx P) (by simpa using hx) (by omega)
  have : cx.s.n.val * cx.s.deg.val = P.n * P.N := by rw [hn, hd]
  step as ⟨i10, e10⟩
  step as ⟨y1, hy1, _⟩
  have hy1 : Vals h.rg y1.val fun r => y (.inl r) := by
    have := hyv.slice (s := 0) (m := P.n) (by omega)
    rw [← show y1.val = yv.val.slice (0 * P.N) ((0 + P.n) * P.N) by
      rw [hy1, zero_mul, zero_add]; congr 1; omega] at this
    convert this using 3 with u
    rw [eq_comm, Equiv.symm_apply_eq]; ext; simp
  step with mix_spec h _ _ _ i x.deref y1 ru.deref j hd hn etm hi (deref_val _ ▸ hx) hy1
    (deref_val _ ▸ hru) n4 as ⟨u, hu⟩
  step as ⟨i11, e11⟩
  rw [e5, hn] at e11
  have : i11.val * tm.val ≤ 80 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i12, e12'⟩
  have : i12.val * cx.s.deg.val = 5 * (P.n * ((P.e + 1) * P.m)) * P.N := by
    rw [e12', e11, etm, hd]; ring
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step with uniform_ring_spec h i2 c i14 e2 (by omega) as ⟨x2, hx2⟩
  replace hx2 := matAt_vals h (a := P.n * ((P.e + 1) * P.m))
    (n := P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)) (o := o4.val) (c := c.val) (colIx P)
    (by rwa [show i14.val = o4.val + 5 * (P.n * ((P.e + 1) * P.m)) * P.N by omega] at hx2) le_rfl
  have : i7.val * cx.s.deg.val = (P.n + P.m) * P.N := by rw [e7, hd]
  step as ⟨i15, e15⟩
  step as ⟨y2, hy2, _⟩
  have hy2 : Vals h.rg y2.val fun r => y (.inr r) := by
    have := hyv.slice (s := P.n) (m := P.m) le_rfl
    rw [← show y2.val = yv.val.slice (P.n * P.N) ((P.n + P.m) * P.N) by
      rw [hy2]; congr 1 <;> omega] at this
    convert this using 3 with u
    rw [eq_comm, Equiv.symm_apply_eq]; ext; simp
  step with mix_spec h _ _ _ i x2.deref y2 rv.deref j hd hm etm hi (deref_val _ ▸ hx2) hy2
    (deref_val _ ▸ hrv) n5 as ⟨v, hv⟩
  step with transpose_spec h.rg _ sa _ _ hd hn hn ha as ⟨a, ha⟩
  step with transpose_spec h.rg _ sb _ _ hd hm hn hb as ⟨b, hb⟩
  step with wides_spec h _ c o3 ht (by omega) as ⟨k, hk⟩
  simp only [colUV, run_do, run_cbdS, run_wideS, Sampler.run_pure]
  rw [show 0 + (P.n * ((P.e + 1) * P.m) * P.N + 15) / 16 = o1.val by omega,
    show o1.val + (P.n * ((P.e + 1) * P.m) * P.N + 15) / 16 = o2.val by omega,
    show o2.val + (P.m * ((P.e + 1) * P.m) * P.N + 15) / 16 = o3.val by omega,
    show o3.val + (P.e + 1) * 12 = o4.val by omega]
  exact start_spec h a b u v _ ha hb (cols_mix .. ▸ hu) (cols_mix .. ▸ hv) (deref_val _ ▸ hk)

theorem key_prf_spec (h : Ctx.WF cx C) (c : Slice U64) (hc : uniKeyW P ≤ c.length) :
    keys.key_prf cx c ⦃ st => let o := ((uniKey P).run (tape c.val 0)).1
      StartRep h st 0 o.1 o.2.1 o.2.2 ⦄ := by
  unfold keys.key_prf
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : P.n * P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : P.n * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : P.m * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : cx.s.tau.val * cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  have : cx.s.n.val * cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  have : cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  have : cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  unfold uniKeyW at hc
  have k1 : (P.n * P.n + P.n * P.m + P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)) * P.N * 5 =
    5 * (P.n * P.n) * P.N + 5 * (P.n * P.m) * P.N + 5 * (P.n * ((P.e + 1) * P.m)) * P.N +
      5 * (P.m * ((P.e + 1) * P.m)) * P.N := by ring
  have m1 : P.n * P.n ≤ 16 * 16 := Nat.mul_le_mul s2 s2
  have := c.property
  have : draw.WIDE.val * cx.s.deg.val = 5 * P.N := by rw [e5, hd]
  step as ⟨w, ew⟩
  step as ⟨i, ei⟩
  have : i.val * params.FP_WORDS.val = P.e * 12 := by rw [e12]; omega
  step as ⟨o0, f0⟩
  have : w.val * cx.s.n.val ≤ 5120 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, e2⟩
  have e2 : i2.val = 5 * P.N * P.n := by rw [e2, hn]; congr 1; omega
  have : i2.val * cx.s.n.val = 5 * (P.n * P.n) * P.N := by rw [e2, hn]; ring
  step as ⟨i3, e3⟩
  step as ⟨o1, f1⟩
  have : i2.val * cx.s.m.val = 5 * (P.n * P.m) * P.N := by rw [e2, hm]; ring
  step as ⟨i4, e4⟩
  step as ⟨o2, f2⟩
  have : i2.val * tm.val = 5 * (P.n * ((P.e + 1) * P.m)) * P.N := by rw [e2, etm]; ring
  step as ⟨i5, e5'⟩
  step as ⟨o3, f3⟩
  refine WP.spec_bind (Pₘ := fun k => Fp.Rep P.p k
    (∑ b, ((wideS P P.e).run (tape c.val 0)).1 b)) ?_ fun k hk => ?_
  · split
    · have : P.e = 1 := by scalar_tac
      step as ⟨s, hs, _⟩
      refine WP.spec_mono (from_wide_spec h.fc s) fun k hk => (sum_one this fun b => ?_).symm ▸ hk
      have b0 : b.val = 0 := by have := b.2; omega
      rw [wide_at _ b (by simp only [Slice.length] at hc; omega), hs, b0, e12]
    · rename_i c'
      have : P.e = 0 := by
        by_contra hh; exact c' (by scalar_tac)
      exact WP.spec_mono (fp_zero_spec h.fc) fun k hk => by rwa [sum_none this]
  have : cx.s.n.val * cx.s.n.val ≤ 256 := by rw [hn]; exact m1
  step as ⟨i6, e6⟩
  step with uniform_ring_spec h i6 c o0 (hn ▸ e6) (by omega) as ⟨a, ha⟩
  step as ⟨i7, e7⟩
  rw [hn, hm] at e7
  step with uniform_ring_spec h i7 c o1 e7 (by omega) as ⟨b, hb⟩
  step as ⟨i8, e8⟩
  rw [hn, etm] at e8
  step with uniform_ring_spec h i8 c o2 e8 (by omega) as ⟨u, hu⟩
  step as ⟨i9, e9⟩
  rw [hm, etm] at e9
  step with uniform_ring_spec h i9 c o3 e9 (by omega) as ⟨v, hv⟩
  step with fp_zero_spec h.fc as ⟨z, hz⟩
  simp only [uniKey, run_do, run_wideS, Sampler.run_pure]
  rw [show 0 + P.e * 12 = o0.val by omega]
  have k2 : 5 * (P.n * P.n + P.n * P.m) * P.N = 5 * (P.n * P.n) * P.N + 5 * (P.n * P.m) * P.N := by ring
  have k3 : 5 * (P.n * P.n + P.n * P.m + P.n * ((P.e + 1) * P.m)) * P.N = 5 * (P.n * P.n) * P.N +
    5 * (P.n * P.m) * P.N + 5 * (P.n * ((P.e + 1) * P.m)) * P.N := by ring
  exact ⟨matAt_vals h (a := 0) (Equiv.refl _) (by simpa using ha) (by omega),
    matAt_vals h (Equiv.refl _) (by rwa [show o1.val = o0.val + 5 * (P.n * P.n) * P.N by omega] at hb) (by omega),
    matAt_vals h (colIx P) (by rwa [show o2.val = o0.val + 5 * (P.n * P.n + P.n * P.m) * P.N by omega] at hu) (by omega),
    matAt_vals h (colIx P) (by rwa [show o3.val = o0.val +
      5 * (P.n * P.n + P.n * P.m + P.n * ((P.e + 1) * P.m)) * P.N by omega] at hv) le_rfl, hz, hk⟩

theorem words_b_spec (h : Ctx.WF cx C) : keys.words_b cx ⦃ r => r.val = colBW P ⦄ := by
  unfold keys.words_b
  obtain ⟨s1, s2, s3, -⟩ := h.num.small
  have n3 : P.n * P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : cx.s.n.val * cx.s.m.val = P.n * P.m := by rw [h.num.n, h.num.m]
  step as ⟨nm, e⟩
  step with small_words_spec h nm (e.trans this) (by omega) as ⟨i, e1, _⟩
  step as ⟨i1, e2⟩
  step with words_p_spec h as ⟨i2, e3, _⟩
  step as ⟨i3, e4⟩
  have : draw.WIDE.val * nm.val = 5 * (P.n * P.m) := by rw [e5]; omega
  step as ⟨i4, e6⟩
  have : P.n * P.m * P.N ≤ 256 * 1024 := Nat.mul_le_mul n3 s1
  have : i4.val * cx.s.deg.val = P.n * P.m * P.N * 5 := by
    rw [show i4.val = 5 * (P.n * P.m) by omega, h.num.deg]; ring
  step as ⟨i5, e7⟩
  step as ⟨r, er⟩
  unfold colBW cbdW; omega

theorem words_uv_spec (h : Ctx.WF cx C) : keys.words_uv cx ⦃ r => r.val = colUVW P ⦄ := by
  unfold keys.words_uv
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have := h.num.n; have := h.num.m; have := h.num.tau; have := h.num.deg
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  step with words_p_spec h as ⟨i, e, _⟩
  step as ⟨i1, e1⟩
  have : draw.WIDE.val * i1.val = 5 * (P.n + P.m) := by rw [e5]; omega
  step as ⟨i2, e2⟩
  have : i2.val * cx.s.tau.val ≤ 160 * 2 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, e3⟩
  have : i3.val * cx.s.m.val ≤ 320 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i4, e4⟩
  have : i4.val * cx.s.deg.val ≤ 5120 * 1024 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, e6⟩
  step as ⟨r, er⟩
  rw [er, e, e6, e4, e3, show i2.val = 5 * (P.n + P.m) by omega, h.num.tau, h.num.m, h.num.deg, colUVW]
  ring

theorem words_prf_spec (h : Ctx.WF cx C) : keys.words_prf cx ⦃ r => r.val = uniKeyW P ⦄ := by
  unfold keys.words_prf
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : P.n * P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : P.n * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : P.m * ((P.e + 1) * P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
  have e5 : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : cx.s.tau.val * cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  have : cx.s.n.val * cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  have : cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  have : cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  have m1 : P.n * P.n ≤ 16 * 16 := Nat.mul_le_mul s2 s2
  have : cx.s.n.val * cx.s.n.val ≤ 256 := by rw [hn]; exact m1
  step as ⟨i, ei⟩
  have : i.val * params.FP_WORDS.val = P.e * 12 := by rw [e12]; omega
  step as ⟨i2, e2⟩
  have : draw.WIDE.val * cx.s.deg.val = 5 * P.N := by rw [e5, hd]
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5'⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have : i3.val * i10.val ≤ 5120 * 2048 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i11, e11⟩
  step as ⟨r, er⟩
  rw [er, e11, e10, e9, e8, e7, e6, e5', e4, show i3.val = 5 * P.N by omega,
    show i2.val = P.e * 12 by omega, hn, hm, etm, uniKeyW]
  ring

end Sylvanite.Impl.Reduce
