import Sylvanite.Proof.Impl.NizkBPoly
import Sylvanite.Proof.Impl.NizkDecsDefs
/-! The committed rows of tail B. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset Polynomial
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.B
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {p : nizk_b.ParamsB} {B logk logq : ℕ} {ψk ψq : ZMod q}

theorem placed_poly (h : Zq.WF z q) (v : Slice U64) (lo len : Usize) {n} {P : (ZMod q)[X]}
    (hv : IsVec q n v.val P.coeff) (hP : P.natDegree < n) (hl : lo.val + n ≤ len.val) :
    nizk_vec.placed v lo len ⦃ o => IsVec q len.val o.val (X ^ lo.val * P).coeff ⦄ := by
  apply WP.spec_mono (placed_spec h v lo len hv hl)
  refine fun o ho => ho.congr fun i _ => ?_
  rw [coeff_X_pow_mul']
  split_ifs with a b b
  · rfl
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · rfl

theorem vadd_poly (h : Zq.WF z q) (a b : Slice U64) {n} {P Q : (ZMod q)[X]} (ha : IsVec q n a.val P.coeff)
    (hb : IsVec q n b.val Q.coeff) : nizk_vec.vadd z a b ⦃ r => IsVec q n r.val (P + Q).coeff ⦄ := by
  apply WP.spec_mono (nvadd_spec h a b ha hb)
  exact fun o ho => ho.congr fun i _ => (coeff_add ..).symm

/-- The polynomial with coefficients `f 0, …, f (n - 1)`. -/
noncomputable abbrev pf (n : ℕ) (f : ℕ → ZMod q) : (ZMod q)[X] := ofFn n fun i => f i

theorem isVec_pf {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) : IsVec q n l (pf n f).coeff :=
  h.congr fun _ hi => (ofFn_coeff_eq_val_of_lt (fun i : Fin n => f i) hi).symm

theorem pf_deg {n} (hn : 1 ≤ n) (f : ℕ → ZMod q) : (pf n f).natDegree < n := ofFn_natDegree_lt hn _

theorem sizes (hp : ParamsB.WF q p B logk logq ψk ψq) : 1 ≤ p.k.val ∧ p.k.val ≤ 512 ∧ p.m.val ≤ 4096 ∧
    p.decs.ell.val ≤ 256 ∧ p.decs.eta.val ≤ 256 ∧ 2 ^ 32 - 1 ≤ Usize.max := by
  have h1 := hp.k; have h2 := hp.decs.rows; have := hp.decs.ell; have := hp.nr
  have : 2 ^ logk ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) h1.2
  have : 1 ≤ 2 ^ logk := Nat.one_le_two_pow
  have := usize_max_ge
  omega

/-- Row `i` of the witness part. -/
noncomputable def wRow (k logk l : ℕ) (ψ : ZMod q) (w f : ℕ → ZMod q) (i : ℕ) : (ZMod q)[X] :=
  ip k logk ψ (fun c => w (i * k + c)) + (X ^ k + 1) * pf (l + 1) fun j => f (i * (l + 1) + j)

theorem witness_rows_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (w coins : Slice U64) {N wf f}
    (hw : IsVec q (p.m.val * p.k.val) w.val wf) (hc : IsVec q N coins.val f)
    (hN : p.m.val * (p.decs.ell.val + 1) ≤ N) :
    nizk_b.witness_rows z p w coins ⦃ r => IsMat q p.m.val p.decs.d1.val r.val
      fun i => (wRow p.k.val logk p.decs.ell.val ψk wf f i).coeff ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have hd := hp.d1
  unfold nizk_b.witness_rows nizk_b.witness_rows_loop
  step as ⟨nb, hnb⟩
  refine count_loop _ p.m.val (fun i (o : alloc.vec.Vec VecU) => IsMat q i p.decs.d1.val o.val
    fun i => (wRow p.k.val logk p.decs.ell.val ψk wf f i).coeff) _ (by simpa using mat_nil _ _) ?_ ?_
  · intro o i hi ho
    have b1 : (i.val + 1) * nb.val ≤ p.m.val * (p.decs.ell.val + 1) := hnb ▸ Nat.mul_le_mul_right _ hi
    have b2 : (i.val + 1) * p.k.val ≤ p.m.val * p.k.val := Nat.mul_le_mul_right _ hi
    have b3 : p.m.val * (p.decs.ell.val + 1) ≤ 4096 * 257 := Nat.mul_le_mul s3 (by omega)
    have b4 : p.m.val * p.k.val ≤ 4096 * 512 := Nat.mul_le_mul s3 s2
    rw [add_mul, one_mul] at b1 b2
    have := ho.len
    simp only [nizk_b.witness_rows_loop.body]
    rw [if_pos (by scalar_tac)]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    · rw [h4, add_mul, one_mul]; omega
    rw [h4, add_mul, one_mul] at h5
    step with range_spec coins i3 i5 hc (k := p.decs.ell.val + 1) (by omega) (by omega) as ⟨r, hr⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    rw [h4, add_mul, one_mul] at h7
    step with range_spec w i6 i7 hw (k := p.k.val) (by omega) (by omega) as ⟨s, hs⟩
    step with interp_spec h hp.tk hp.k.1 s hs as ⟨v, hv⟩
    step with placed_poly h _ 0#usize p.decs.d1 (dv hv) (ip_deg h hp.tk.root hp.k.1 _) (by simp; omega) as ⟨a, ha⟩
    step with placed_poly h _ 0#usize p.decs.d1 (isVec_pf hr) (pf_deg (by omega) _) (by simp; omega) as ⟨v1, hv1⟩
    step with vadd_poly h _ _ (dv ha) (dv hv1) as ⟨v2, hv2⟩
    step with placed_poly h _ p.k p.decs.d1 (isVec_pf hr) (pf_deg (by omega) _) (by omega) as ⟨v3, hv3⟩
    step with vadd_poly h _ _ (dv hv2) (dv hv3) as ⟨v4, hv4⟩
    step as ⟨o1, ho1⟩
    refine ⟨_, _, rfl, h4, ho1 ▸ mat_push ho ?_⟩
    convert hv4 using 2
    simp only [wRow, h3, h6, hnb]
    simp; ring
  · intro o i hi
    simp only [nizk_b.witness_rows_loop.body]
    rw [if_neg (by scalar_tac)]

/-- The mask `T_j` of rows `R`. -/
noncomputable def maskP (p : nizk_b.ParamsB) (R : ℕ → (ZMod q)[X]) (j : ℕ) : (ZMod q)[X] :=
  R (p.decs.nopen.val + j) + (X ^ p.k.val * R (p.m.val + 3 * j) + X ^ (2 * p.k.val) * R (p.m.val + 3 * j + 1) +
    X ^ (p.dq1.val - p.decs.d1.val) * R (p.m.val + 3 * j + 2))

theorem maskP_deg (hp : ParamsB.WF q p B logk logq ψk ψq) {R : ℕ → (ZMod q)[X]}
    (hR : ∀ i, (R i).natDegree < p.decs.d1.val) (j) : (maskP p R j).natDegree < p.dq1.val := by
  have := hp.d1; have := hp.dq1; have := hp.ell; have := (sizes hp).1
  have key : ∀ s i, s + p.decs.d1.val ≤ p.dq1.val → (X ^ s * R i).natDegree ≤ p.dq1.val - 1 := fun s i hs => by
    have := hR i
    exact natDegree_mul_le.trans ((add_le_add (natDegree_X_pow_le _) le_rfl).trans (by omega))
  have := hR (p.decs.nopen.val + j)
  refine lt_of_le_of_lt (b := p.dq1.val - 1) ((natDegree_add_le _ _).trans (max_le (by omega)
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)))) (by omega) <;>
  exact key _ _ (by omega)

theorem mask_poly_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (rows : Slice VecU) (j : Usize)
    {r} {R : ℕ → (ZMod q)[X]} (hr : IsMat q r p.decs.d1.val rows.val fun i => (R i).coeff)
    (hR : ∀ i, (R i).natDegree < p.decs.d1.val) (hn : p.decs.nr.val ≤ r) (hj : j.val < p.rho.val) :
    nizk_b.mask_poly z p rows j ⦃ o => IsVec q p.dq1.val o.val (maskP p R j.val).coeff ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.d1; have := hp.dq1; have := hp.ell; have := hp.rho; have := hp.nr; have := hp.nopen
  unfold nizk_b.mask_poly
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  step as ⟨i1, hi1⟩
  step with row_spec rows i1 hr (by omega) as ⟨v, hv⟩
  step with placed_poly h _ 0#usize p.dq1 (dv hv) (hR _) (by simp; omega) as ⟨v1, hv1⟩
  step with row_spec rows b hr (by omega) as ⟨v2, hv2⟩
  step with placed_poly h _ p.k p.dq1 (dv hv2) (hR _) (by omega) as ⟨v3, hv3⟩
  step with vadd_poly h _ _ (dv hv1) (dv hv3) as ⟨t0, ht0⟩
  step as ⟨i2, hi2⟩
  step with row_spec rows i2 hr (by omega) as ⟨v4, hv4⟩
  step as ⟨i3, hi3⟩
  step with placed_poly h _ i3 p.dq1 (dv hv4) (hR _) (by omega) as ⟨v5, hv5⟩
  step as ⟨i4, hi4⟩
  step with row_spec rows i4 hr (by omega) as ⟨v6, hv6⟩
  step as ⟨i5, hi5, _⟩
  step with placed_poly h _ i5 p.dq1 (dv hv6) (hR _) (by omega) as ⟨v7, hv7⟩
  step with vadd_poly h _ _ (dv hv5) (dv hv7) as ⟨t1, ht1⟩
  step with vadd_poly h _ _ (dv ht0) (dv ht1) as ⟨o, ho⟩
  convert ho using 2
  simp only [maskP, hi1, hi2, hi3, hi4, hi5, hb, hi]
  simp; ring

/-- The sum over the roots of `X^k + 1`. -/
noncomputable def sumR (k logk : ℕ) (ψ : ZMod q) (P : (ZMod q)[X]) : ZMod q := ∑ c : Fin k, P.eval (nttPoint logk ψ c)

theorem mean_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (a : Slice U64) {P : (ZMod q)[X]}
    (ha : IsVec q p.dq1.val a.val P.coeff) (hP : P.natDegree < p.dq1.val) :
    nizk_b.omega_mean z p.k a ⦃ r => r.val < q ∧ (p.k.val : ZMod q) * r.val = sumR p.k.val logk ψk P ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.dq1
  apply WP.spec_mono (omega_mean_spec h p.k a ha hP s1 (by omega))
  rintro r ⟨h1, M, h2, h3⟩
  let T : TailB (ZMod q) Unit Unit Unit Unit 0 p.k.val 0 0 0 0 0 0 :=
    ⟨0, 0, 0, fun c => nttPoint logk ψk c, 0, ⟨0, 0, fun _ _ => true⟩, ⟨0, fun _ => [], 0, 0⟩, fun _ => none,
      fun _ => none, fun _ => true, fun _ => none⟩
  refine ⟨h1, h3 ▸ (T.sumΩ_eq (ω_inj h hp.tk.root hp.k.1) (fun c => ?_) s1 P M h2).symm⟩
  exact Neg.nttPoint_pow logk (hp.k.1 ▸ hp.tk.root) c

/-- Rows `R` after the first `j` masks have been centred. -/
noncomputable def centred (p : nizk_b.ParamsB) (logk : ℕ) (ψ : ZMod q) (R : ℕ → (ZMod q)[X]) (j i : ℕ) : (ZMod q)[X] :=
  if p.decs.nopen.val ≤ i ∧ i < p.decs.nopen.val + j then
    R i - C ((p.k.val : ZMod q)⁻¹ * sumR p.k.val logk ψ (maskP p R (i - p.decs.nopen.val))) else R i

theorem centred_deg {R : ℕ → (ZMod q)[X]} {d} (hR : ∀ i, (R i).natDegree < d) (j i) :
    (centred p logk ψk R j i).natDegree < d := by
  unfold centred; split_ifs
  · exact (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; simpa using hR i)
  · exact hR i

theorem centre_masks_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (rows : alloc.vec.Vec VecU)
    {r} {R : ℕ → (ZMod q)[X]} (hr : IsMat q r p.decs.d1.val rows.val fun i => (R i).coeff)
    (hR : ∀ i, (R i).natDegree < p.decs.d1.val) (hn : p.decs.nr.val ≤ r) :
    nizk_b.centre_masks z p rows ⦃ o => IsMat q r p.decs.d1.val o.val
      fun i => (centred p logk ψk R p.rho.val i).coeff ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.d1; have := hp.rho; have := hp.nr; have := hp.nopen
  have hk : (p.k.val : ZMod q) ≠ 0 := fun e => by simpa [e] using hp.kinv.2
  unfold nizk_b.centre_masks nizk_b.centre_masks_loop
  refine count_loop _ p.rho.val (fun j (o : alloc.vec.Vec VecU) => IsMat q r p.decs.d1.val o.val
    fun i => (centred p logk ψk R j i).coeff) _ (hr.congr fun i _ _ _ => by rw [centred, if_neg (by omega)]) ?_ ?_
  · intro o j hj ho
    have := ho.len
    simp only [nizk_b.centre_masks_loop.body]
    rw [if_pos (by scalar_tac)]
    step with mask_poly_spec h hp _ j (dm ho) (centred_deg hR _) hn hj as ⟨v, hv⟩
    have e : maskP p (centred p logk ψk R j.val) j.val = maskP p R j.val := by
      simp only [maskP, centred]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e] at hv
    step with mean_spec h hp _ (dv hv) (maskP_deg hp hR _) as ⟨s, hs, hs'⟩
    step as ⟨i, hi⟩
    have hrow := ho.row i.val (by omega)
    have := hrow.len
    step with vidx_spec as ⟨v1, hv1⟩
    step with vidx_spec as ⟨x, hx⟩
    have hx1 : x.val < q := by rw [hx, hv1]; exact hrow.bd _ (by rw [hrow.len]; omega)
    have hx2 : (x.val : ZMod q) = (R i.val).coeff 0 := by
      have := hrow.val 0 (by omega)
      rw [centred, if_neg (by omega)] at this
      rw [hx, hv1]; exact this
    step with sub_spec h as ⟨y, hy, hy'⟩
    step with vget_mut_spec as ⟨v3, bk, hv3, hbk⟩
    step with vget_mut_spec as ⟨_, bk1, _, hbk1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, ?_⟩
    rw [hbk]
    refine (ho.set (i := i.val) (by omega) (x := bk1 y) (hbk1 y ▸ hv3 ▸ hrow.set (i := 0) (by omega) hy)).congr
      fun a _ c _ => ?_
    split_ifs with ha
    · subst ha
      have c1 : ¬ (p.decs.nopen.val ≤ i.val ∧ i.val < p.decs.nopen.val + j.val) := by omega
      have c2 : p.decs.nopen.val ≤ i.val ∧ i.val < p.decs.nopen.val + (j.val + 1) := by omega
      simp only [centred]
      rw [if_neg c1, if_pos c2, coeff_sub, coeff_C, show i.val - p.decs.nopen.val = j.val by omega,
        ← hs', hy', hx2]
      split_ifs with hc
      · subst hc; field_simp
      · simp
    · simp only [centred]
      by_cases c1 : p.decs.nopen.val ≤ a ∧ a < p.decs.nopen.val + j.val
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1, if_neg (by omega)]
  · intro o i hi
    simp only [nizk_b.centre_masks_loop.body]
    rw [if_neg (by scalar_tac)]

/-- The rows before centring. -/
noncomputable def rawRow (p : nizk_b.ParamsB) (logk : ℕ) (ψ : ZMod q) (w f : ℕ → ZMod q) (i : ℕ) : (ZMod q)[X] :=
  if i < p.m.val then wRow p.k.val logk p.decs.ell.val ψ w f i
  else pf p.decs.d1.val fun c => f (p.m.val * (p.decs.ell.val + 1) + (i - p.m.val) * p.decs.d1.val + c)

theorem rawRow_deg (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (w f i) :
    (rawRow p logk ψk w f i).natDegree < p.decs.d1.val := by
  have := hp.d1
  unfold rawRow; split_ifs
  · have h1 := ip_deg h hp.tk.root hp.k.1 fun c => w (i * p.k.val + c)
    have h2 := pf_deg (n := p.decs.ell.val + 1) (by omega) fun j => f (i * (p.decs.ell.val + 1) + j)
    have h3 : (X ^ p.k.val + 1 : (ZMod q)[X]).natDegree ≤ p.k.val :=
      (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le _) (by simp))
    refine (natDegree_add_le _ _).trans_lt (max_lt (by omega) (natDegree_mul_le.trans_lt (by omega)))
  · exact pf_deg (by omega) _

theorem rows_b_raw (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (w coins : Slice U64) {N wf f}
    (hw : IsVec q (p.m.val * p.k.val) w.val wf) (hc : IsVec q N coins.val f)
    (hN : p.m.val * (p.decs.ell.val + 1) + (4 * p.rho.val + p.decs.eta.val) * p.decs.d1.val ≤ N) :
    nizk_b.rows_b z p w coins ⦃ r => IsMat q (p.decs.nr.val + p.decs.eta.val) p.decs.d1.val r.val
      fun i => (centred p logk ψk (rawRow p logk ψk wf f) p.rho.val i).coeff ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have := hp.rho; have := hp.nr
  have b3 : p.m.val * (p.decs.ell.val + 1) ≤ 4096 * 257 := Nat.mul_le_mul s3 (by omega)
  unfold nizk_b.rows_b
  step with witness_rows_spec h hp w coins hw hc (by omega) as ⟨rows, hr⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with cut_spec coins i1 i3 p.decs.d1 hc (by rw [hi1, hi3, hi2, hi]; exact hN) as ⟨v, hv⟩
  have := hr.len; have := hv.len
  step with extend_rows rows v.deref (by rw [val_deref]; omega) as ⟨r1, hr1⟩
  have hm : IsMat q (p.m.val + i3.val) p.decs.d1.val r1.val fun i => (rawRow p logk ψk wf f i).coeff := by
    rw [hr1, val_deref]
    refine mat_append (hr.congr fun i hi _ _ => by rw [rawRow, if_pos hi]) hv fun a _ c hc => ?_
    rw [rawRow, if_neg (by omega), ofFn_coeff_eq_val_of_lt _ hc, hi1, hi, Nat.add_sub_cancel_left]
  rw [show p.m.val + i3.val = p.decs.nr.val + p.decs.eta.val by omega] at hm
  exact centre_masks_spec h hp r1 hm (rawRow_deg h hp _ _) (by omega)

end Sylvanite.Impl.B
