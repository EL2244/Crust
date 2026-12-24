import Sylvanite.Proof.Impl.ProtoCtx
import Sylvanite.Proof.Math.Ring.Params
/-! keygen.rs: condition (K2). -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

/-- The secrets of the key are as small as CBD(2) samples (coefficients of size at most 2) or short lifts. -/
structure SmallKey (c : P.KeyCoins) : Prop where
  S : ∀ i j u, |Neg.coeff (c.S i j) u| ≤ 2
  E : ∀ i j u, |Neg.coeff (c.E i j) u| ≤ 2
  wit : SmallWit c.wit

theorem vec_clone_spec (v : alloc.vec.Vec U64) :
    alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec (fun _ _ => rfl))
  rintro s rfl
  simp

theorem mat_vadd_spec (h : Ctx.WF cx C) (x y : Slice U64) {a b : ℕ}
    {X Y : Matrix (Fin a) (Fin b) P.Rq} (hx : MatVals h.rg x.val X) (hy : MatVals h.rg y.val Y) :
    cx.rg.zq.vadd x y ⦃ o => MatVals h.rg o.val (X + Y) ⦄ := by
  apply WP.spec_mono (vadd_spec h.rg.zq x y (by simp [hx.len, hy.len]) hx.red hy.red)
  rintro o ⟨o1, o2, o3⟩
  exact matVals_iff.2 ((matVals_iff.1 hx).add (matVals_iff.1 hy) o1 o2 o3)

theorem mat_vsub_spec (h : Ctx.WF cx C) (x y : Slice U64) {a b : ℕ}
    {X Y : Matrix (Fin a) (Fin b) P.Rq} (hx : MatVals h.rg x.val X) (hy : MatVals h.rg y.val Y) :
    cx.rg.zq.vsub x y ⦃ o => MatVals h.rg o.val (X - Y) ⦄ := by
  apply WP.spec_mono (vsub_spec h.rg.zq x y (by simp [hx.len, hy.len]) hx.red hy.red)
  rintro o ⟨o1, o2, o3⟩
  exact matVals_iff.2 ((matVals_iff.1 hx).sub (matVals_iff.1 hy) o1 o2 o3)

theorem times_t_spec (h : Ctx.WF cx C) (x : Slice U64) {a b : ℕ}
    {X : Matrix (Fin a) (Fin b) P.Rq} (hx : MatVals h.rg x.val X) :
    keygen.times_t cx x ⦃ o => Coefs2 P.q P.N o.val fun i j => P.tq * X i j ⦄ := by
  unfold keygen.times_t
  have := scale_spec h.rg cx.th.deref x (deref_val _ ▸ h.th) (matVals_iff.1 hx)
  step with this as ⟨y, hy⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have := intt_vec_spec h.rg y.slice hy
  step with this as ⟨z, hz⟩
  exact coefs2_iff.2 hz

theorem abs_coeff_dot_le {k : ℕ} (a b : Fin k → P.Rz) (ha : ∀ i u, |Neg.coeff (a i) u| ≤ 2)
    (hb : ∀ i u, |Neg.coeff (b i) u| ≤ 2) (u) :
    |Neg.coeff (∑ i, a i * b i) u| ≤ 4 * k * P.N := by
  rw [map_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (4 * P.N : ℤ) fun i _ => ?_).trans (by simp; nlinarith)
  refine (Neg.abs_coeff_mul_le _ _ (hb i) u).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun v => |Neg.coeff (a i) v|) 2 fun v _ => ha i v
  simp at this; linarith

theorem abs_coeff_incl_le (a : P.Rd) {M : ℤ} (hM : 0 ≤ M) (h : ∀ u, |Neg.coeff a u| ≤ M) (j) :
    |Neg.coeff (P.incl a) j| ≤ M := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (Neg.posEquiv P.hN).surjective j
  have := congrArg (fun z => Neg.coeff z k) (Neg.slot_incl P.hN a i)
  simp only [Neg.coeff_slot] at this
  show |Neg.coeff (Neg.incl P.hN a) (Neg.pos P.hN i k)| ≤ M
  rw [this]; split_ifs
  · exact h k
  · simpa using hM

theorem abs_tz_mul_le {a : P.Rz} {M : ℤ} (h : ∀ u, |Neg.coeff a u| ≤ M) (j) :
    |Neg.coeff (P.tz * a) j| ≤ Neg.l1 P.t * M := Neg.abs_coeff_incl_mul_le P.hN P.t a h j

theorem abs_G'_le {c : P.KeyCoins} (hc : SmallKey c) (i j u) :
    |Neg.coeff (c.G' i j) u| ≤ Neg.l1 P.t * (8 * P.n * P.N + 3) := by
  have l0 := Neg.l1_nonneg P.t
  have e : c.G' i j = P.tz * (∑ a, c.E a i * c.Pr a j - ∑ a, c.S a i * c.Pu a j + c.Pv i j)
      + c.wit.diag i j := by
    simp [KeyCoins.G', PkWit.K, KeyCoins.wit, Matrix.mul_apply]; ring
  have b1 := abs_tz_mul_le (a := ∑ a, c.E a i * c.Pr a j - ∑ a, c.S a i * c.Pu a j + c.Pv i j)
    (M := 8 * P.n * P.N + 2) (fun v => by
      have x1 := abs_coeff_dot_le (fun a => c.E a i) (fun a => c.Pr a j) (fun a => hc.E a i)
        (fun a => hc.wit.Pr a j) v
      have x2 := abs_coeff_dot_le (fun a => c.S a i) (fun a => c.Pu a j) (fun a => hc.S a i)
        (fun a => hc.wit.Pu a j) v
      have x3 : |Neg.coeff (c.Pv i j) v| ≤ 2 := hc.wit.Pv i j v
      rw [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
      rw [abs_le] at *; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2]) u
  have b2 : |Neg.coeff (c.wit.diag i j) u| ≤ Neg.l1 P.t := by
    simp only [PkWit.diag, Matrix.of_apply]
    split_ifs
    · exact abs_coeff_incl_le _ l0 (fun v => by
        have := hc.wit.kt j.1 v; have := abs_nonneg (Neg.coeff (c.wit.kt j.1) v); linarith) u
    · simpa using l0
  rw [e, map_add, Pi.add_apply]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem red_G' (c : P.KeyCoins) (A : P.MatA) (i j) :
    P.tq * ((c.pub A).V - (c.S.map P.red)ᵀ * (c.pub A).U) i j = P.red (c.G' i j) := by
  have e : (c.pub A).V - (c.S.map P.red)ᵀ * (c.pub A).U =
      (c.E.map P.red)ᵀ * c.Pr.map P.red - (c.S.map P.red)ᵀ * c.Pu.map P.red + c.Pv.map P.red
        + P.tinv • c.wit.diag.map P.red := by
    simp only [KeyCoins.pub, transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have := P.tq_mul_tinv
  rw [e]
  simp only [KeyCoins.G', PkWit.K, KeyCoins.wit, Matrix.mul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, transpose_apply, map_add,
    map_mul, map_sub, map_sum]
  rw [show P.red P.tz = P.tq from rfl]
  linear_combination (P.red (PkWit.diag ⟨c.Pr, c.Pu, c.Pv, fun b => P.short (c.k b)⟩ i j)) * this

theorem nsqV_le_rows {k : ℕ} (v : Fin k → P.Rz) {M : ℤ} (h : ∀ i u, |Neg.coeff (v i) u| ≤ M) :
    Neg.nsqV v ≤ k * P.N * M ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ (P.N * M ^ 2 : ℤ) fun i _ => ?_).trans (by simp [mul_assoc])
  refine (Finset.sum_le_card_nsmul _ _ (M ^ 2) fun u _ => ?_).trans (by simp)
  exact sq_le_sq' (abs_le.1 (h i u)).1 (abs_le.1 (h i u)).2

/-- A row of `t X` for small `X`: no wrap, and a bound on the norm. -/
theorem row_small (h : Ctx.WF cx C) (v : Fin P.n → P.Rz) (hv : ∀ i u, |Neg.coeff (v i) u| ≤ 2) :
    (fun a => Neg.lift (P.tq * P.red (v a))) = (fun a => P.tz * v a) ∧
      Neg.nsqV (fun a => P.tz * v a) ≤ 2 ^ 44 := by
  have l0 := Neg.l1_nonneg P.t
  have l1 := h.sl.l1_le
  have f := h.num.k2Fit
  obtain ⟨s1, s2, -⟩ := h.num.small
  constructor
  · funext a
    refine Neg.lift_eq_of_cast (by rw [map_mul]; rfl) fun u => ?_
    have := abs_tz_mul_le (hv a) u
    have : (0 : ℤ) ≤ Neg.l1 P.t * (P.n * P.N) := by positivity
    nlinarith
  · refine (nsqV_le_rows _ (M := 2 ^ 15) fun a u => (abs_tz_mul_le (hv a) u).trans (by linarith)).trans ?_
    have : (P.n : ℤ) * P.N ≤ 16 * 1024 := by exact_mod_cast Nat.mul_le_mul s2 s1
    linarith

theorem exceeds_spec (x bound : U128) (hx : x.val < 2 ^ 127) :
    keygen.exceeds x bound ⦃ r => r.val = if x.val ≤ bound.val then 0 else 1 ⦄ := by
  unfold keygen.exceeds
  have hb : bound.val < 2 ^ 128 := bound.hBounds
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha, _⟩
  step as ⟨t, ht, _⟩
  have e : (core.num.U128.wrapping_sub bound x).val = (bound.val + (2 ^ 128 - x.val)) % 2 ^ 128 := by
    simp [core.num.U128.wrapping_sub_val_eq, U128.size, U128.numBits]
  rw [e, Nat.shiftRight_eq_div_pow] at ha
  rw [Nat.shiftRight_eq_div_pow] at ht
  have a1 : a.val ≤ 1 := by omega
  have t1 : t.val ≤ 1 := by omega
  have ca : (UScalar.cast .U64 a).val = a.val := by simp [UScalar.cast_val_eq]; omega
  have ct : (UScalar.cast .U64 t).val = t.val := by simp [UScalar.cast_val_eq]; omega
  step as ⟨i3, h3⟩
  have : (UScalar.cast .U64 a).val * i3.val ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i4, h4⟩
  step as ⟨r, hr⟩
  rw [hr, h4, ca, h3, ct]
  obtain c | c : t.val = 0 ∨ t.val = 1 := by omega
  all_goals rw [c]; split_ifs <;> omega

theorem k2_loop_spec (h : Ctx.WF cx C) (g te ts : alloc.vec.Vec U64) (ln lg : Usize) (l2 : U128)
    {G : Fin P.m → Fin ((P.e + 1) * P.m) → P.Rq} {E S : Fin P.m → Fin P.n → P.Rq}
    (hg : Coefs2 P.q P.N g.val G) (he : Coefs2 P.q P.N te.val E) (hs : Coefs2 P.q P.N ts.val S)
    (hn : ln.val = P.n * P.N) (hl : lg.val = (P.e + 1) * P.m * P.N) (h2 : l2.val = P.L ^ 2)
    (be : ∀ i, Neg.nsqV (fun a => Neg.lift (E i a)) ≤ 2 ^ 44)
    (bs : ∀ i, Neg.nsqV (fun a => Neg.lift (S i a)) ≤ 2 ^ 44) :
    keygen.k2_loop cx.s.m cx.s.lc_sq cx.rg.zq g te ts ln lg l2 0#u64 0#usize ⦃ b => b.val ≤ 1 ∧ (b.val = 0 ↔
      ∀ i, (P.L : ℤ) ^ 2 * (Neg.nsqV (fun a => Neg.lift (E i a)) + Neg.nsqV fun a => Neg.lift (S i a))
        + Neg.nsqV (fun a => Neg.lift (G i a)) ≤ (P.CL : ℤ) ^ 2) ⦄ := by
  unfold keygen.k2_loop
  have hm := h.num.m
  obtain ⟨s1, s2, s3, -, s5, -, s7, -⟩ := h.num.small
  have n1 : P.n * P.N ≤ 16 * 1024 := Nat.mul_le_mul s2 s1
  have n2 : (P.e + 1) * P.m * P.N ≤ 2 * 16 * 1024 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) s3) s1
  have nL : P.L ^ 2 ≤ 2 ^ 32 := by nlinarith
  apply loop.spec_decr_nat (fun p : U64 × Usize => P.m - p.2.val)
    (fun p => p.2.val ≤ P.m ∧ p.1.val ≤ 1 ∧ (p.1.val = 0 ↔ ∀ i : Fin P.m, i.val < p.2.val →
      (P.L : ℤ) ^ 2 * (Neg.nsqV (fun a => Neg.lift (E i a)) + Neg.nsqV fun a => Neg.lift (S i a))
        + Neg.nsqV (fun a => Neg.lift (G i a)) ≤ (P.CL : ℤ) ^ 2))
  · rintro ⟨ok, i⟩ ⟨h1, h0, h3⟩
    dsimp only at h1 h0 h3 ⊢
    unfold keygen.k2_loop.body
    split
    · have hi : i.val < P.m := by scalar_tac
      have a1 : (i.val + 1) * ln.val ≤ 16 * (16 * 1024) := Nat.mul_le_mul (by omega) (by omega)
      have a2 : (i.val + 1) * lg.val ≤ 16 * (2 * 16 * 1024) := Nat.mul_le_mul (by omega) (by omega)
      have a3 : i.val * ln.val ≤ (i.val + 1) * ln.val := Nat.mul_le_mul_right _ (by omega)
      have a4 : i.val * lg.val ≤ (i.val + 1) * lg.val := Nat.mul_le_mul_right _ (by omega)
      have a5 : (i.val + 1) * ln.val ≤ P.m * P.n * P.N := by
        rw [hn, mul_assoc]; exact Nat.mul_le_mul_right _ hi
      have a6 : (i.val + 1) * lg.val ≤ P.m * ((P.e + 1) * P.m) * P.N := by
        rw [hl, mul_assoc P.m]; exact Nat.mul_le_mul_right _ hi
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      rw [← e4] at a1 a2 a3 a4 a5 a6
      step as ⟨i5, e5⟩
      have := norm_sq_q_spec h.rg.zq te.deref i3 i5 (v := E ⟨i, hi⟩) (by omega)
        (by simp only [Slice.length, deref_val, he.len]; omega)
        (by rw [deref_val, e3, e5, e4, hn]; exact he.row ⟨i, hi⟩) (by omega)
      step with this as ⟨x1, x1e, _⟩
      step as ⟨i7, e7⟩
      have := norm_sq_q_spec h.rg.zq ts.deref i3 i7 (v := S ⟨i, hi⟩) (by omega)
        (by simp only [Slice.length, deref_val, hs.len]; omega)
        (by rw [deref_val, e3, e7, e4, hn]; exact hs.row ⟨i, hi⟩) (by omega)
      step with this as ⟨x2, x2e, _⟩
      have c1 : x1.val ≤ 2 ^ 44 := by have := be ⟨i, hi⟩; rw [← x1e] at this; exact_mod_cast this
      have c2 : x2.val ≤ 2 ^ 44 := by have := bs ⟨i, hi⟩; rw [← x2e] at this; exact_mod_cast this
      step as ⟨y, ey⟩
      have c3 : l2.val * y.val ≤ 2 ^ 32 * 2 ^ 45 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      have := norm_sq_q_spec h.rg.zq g.deref i10 i11 (v := G ⟨i, hi⟩) (by omega)
        (by simp only [Slice.length, deref_val, hg.len]; omega)
        (by rw [deref_val, e10, e11, e4, hl]; exact hg.row ⟨i, hi⟩) (by omega)
      step with this as ⟨x3, x3e, c4⟩
      step as ⟨i13, e13⟩
      step with exceeds_spec i13 cx.s.lc_sq (by omega) as ⟨x, hx⟩
      have : x.val ≤ 1 := by rw [hx]; split_ifs <;> omega
      step as ⟨bad, hbad⟩
      have hor : bad.val ≤ 1 ∧ (bad.val = 0 ↔ ok.val = 0 ∧ x.val = 0) := by
        rw [hbad, UScalar.val_or]
        generalize ok.val = u at *; generalize x.val = v at *
        interval_cases u <;> interval_cases v <;> simp
      refine ⟨by omega, by omega, ?_, by omega⟩
      have key : i13.val ≤ cx.s.lc_sq.val ↔ (P.L : ℤ) ^ 2 * (Neg.nsqV (fun a => Neg.lift (E ⟨i, hi⟩ a)) +
          Neg.nsqV fun a => Neg.lift (S ⟨i, hi⟩ a))
          + Neg.nsqV (fun a => Neg.lift (G ⟨i, hi⟩ a)) ≤ (P.CL : ℤ) ^ 2 := by
        rw [← x1e, ← x2e, ← x3e, e13, e9, ey, h2, h.num.lcSq]; norm_cast
      rw [hor.2, hx, ite_eq_left_iff, h3, e4, imp_iff_not one_ne_zero, not_not, key]
      constructor
      · rintro ⟨p1, p2⟩ j hj
        by_cases c : j.val < i.val
        · exact p1 j c
        · obtain rfl : j = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          exact p2
      · exact fun p => ⟨fun j hj => p j (by omega), p _ (by simp)⟩
    · have : i.val = P.m := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h0, ?_⟩
      rw [h3]; exact ⟨fun p j => p j (by omega), fun p j _ => p j⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem k2_spec (E : Env) (d : keygen.Draw) {ρ A c} (hd : E.DrawRep d ρ A c) (hc : SmallKey c) :
    keygen.k2 E.cx d ⦃ b => b = true ↔ c.K2 ⦄ := by
  have h := E.wf
  obtain ⟨s1, s2, s3, -, s5, -, s7, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have n2 : (E.P.e + 1) * E.P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  unfold keygen.k2
  have : E.cx.s.tau.val * E.cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  step with vec_clone_spec as ⟨x, ex⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have := matmul_spec E.wf.rg d.st.deref d.body.u.deref E.cx.s.m E.cx.s.n tm hm h.num.n etm
    (deref_val _ ▸ hd.st) (deref_val _ ▸ hd.body.u) (by omega) (by omega) (by omega) (by omega)
  step with this as ⟨v, hv⟩
  have := mat_vsub_spec E.wf x.slice v.deref (ex ▸ hd.body.v) (deref_val _ ▸ hv)
  step with this as ⟨w, hw⟩
  have := times_t_spec E.wf (alloc.vec.Vec.deref ⟨w⟩) (by rw [deref_val]; exact hw)
  step with this as ⟨g, hg⟩
  have := times_t_spec E.wf d.et.deref (deref_val _ ▸ hd.et)
  step with this as ⟨te, hte⟩
  have := times_t_spec E.wf d.st.deref (deref_val _ ▸ hd.st)
  step with this as ⟨ts, hts⟩
  step with len_n_spec h as ⟨ln, eln⟩
  step with len_beta_spec h as ⟨lg, elg⟩
  have hw' : (UScalar.cast .U128 E.cx.s.weight).val = E.P.L := by
    rw [← h.num.weight]; simp
  have : (UScalar.cast .U128 E.cx.s.weight).val * (UScalar.cast .U128 E.cx.s.weight).val ≤ 2 ^ 32 := by
    rw [hw']; nlinarith
  step as ⟨l2, el2⟩
  have rE := fun i => row_small h (fun a => c.E a i) fun a => hc.E a i
  have rS := fun i => row_small h (fun a => c.S a i) fun a => hc.S a i
  have := k2_loop_spec h g te ts ln lg l2 hg hte hts eln elg (by rw [el2, hw', sq])
    (fun i => (congrArg Neg.nsqV (rE i).1).trans_le (rE i).2)
    (fun i => (congrArg Neg.nsqV (rS i).1).trans_le (rS i).2)
  step with this as ⟨b, _, hb⟩
  step as ⟨r, hr⟩
  rw [hr, decide_eq_true_eq, show b = 0#u64 ↔ b.val = 0 from by scalar_tac, hb]
  refine forall_congr' fun i => iff_of_eq ?_
  congr 2
  · congr 1
    congr 1
    exacts [congrArg Neg.nsqV (rE i).1, congrArg Neg.nsqV (rS i).1]
  · refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j => congrArg Neg.nsq ?_
    refine Neg.lift_eq_of_cast (red_G' c A i _).symm fun u => ?_
    have := abs_G'_le hc i (finProdFinEquiv.symm j) u
    have := h.num.k2Fit
    linarith

end Sylvanite.Impl
