import OracleTerm
import PublicOffset

/-! Unlinkability (one action, true randomness): list signer under a fixed random oracle, adaptive slice,
grid target, norm retry. -/
set_option linter.unusedSectionVars false
open Finset Function Matrix
namespace ListRejectionSig.ListSignerMasking

/-! ### orbit lists c_(j,i) = g_i • H(mu, ., j) -/
section Orbit
variable {G C J0 : Type*} [Group G] [MulAction G C] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype J0] [DecidableEq J0]

/-- the list-rejection simulator: draw c uniform, program c_j := g^-1 c, leave the rest of the list -/
theorem orbit_program (j : J0) (g : G) (F : (J0 → C) → C → ℝ) :
    ∑ l, unif (J0 → C) l * F l (g • l j)
      = ∑ l, unif (J0 → C) l * ∑ c, unif C c * F (update l j (g⁻¹ • c)) c := by
  rw [resample j (fun l => F l (g • l j))]
  refine sum_congr rfl fun l _ => congrArg _ ?_
  rw [← Equiv.sum_comp (MulAction.toPerm g⁻¹)]
  simp [unif]

theorem orbit_marg (j : J0) (g : G) (F : C → ℝ) :
    ∑ l, unif (J0 → C) l * F (g • l j) = ∑ c, unif C c * F c := by
  rw [orbit_program j g (fun _ c => F c), ← sum_mul, unif_isLaw.sum, one_mul]
end Orbit

variable {R M Y W J C Ω Λ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M] [DecidableEq M]
  [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Ω]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {L : ℕ}

/-- data free of the key and of (A, e, e') -/
structure LS (R M Y C Ω Λ : Type*) (L : ℕ) where
  ι : C → R
  chal : Λ → Fin L → C       -- list entry c_a
  emb : Ω → M                -- r
  ρ : Ω → ℝ                  -- distribution of r, times the indicator of Rand's tests other than the grid test
  D : M → ℝ                  -- D_b x D_v
  g : Y → ℝ                  -- grid weight (q/J)^n [w on the grid]; g = 1: no grid
  ok : C → M → Y → ℝ         -- retry test on (c, Z, rep w1): norm, code overflow
  pmin : ℝ

/-- signer's private data; u may be anything nonnegative -/
structure Key (M Λ : Type*) (L : ℕ) where
  s : M
  u : Λ → M → Fin L → ℝ
  M' : ℝ

namespace LS
variable (S : LS R M Y C Ω Λ L) (f : M →ₗ[R] Y) (T : Finset Y) (e' : Y) (P : M → ℝ) (K : Key M Λ L)

noncomputable def gbar (c : C) (Z : M) : ℝ := ∑ w, unif Y w * (S.g w * S.ok c Z w)
/-- key-free p_B(r) -/
noncomputable def pB (r : Ω) : ℝ := ∑ v : C × M, unif C v.1 * S.D (v.2 - S.ι v.1 • S.emb r) * S.gbar v.1 v.2
/-- the leftover-hash weight om * ok / p_B(r)  (max is inert on supp ρ) -/
noncomputable def joint (v : Ω × (C × M)) : ℝ := S.ρ v.1 *
  (unif C v.2.1 * S.D (v.2.2 - S.ι v.2.1 • S.emb v.1) * S.gbar v.2.1 v.2.2 / max (S.pB v.1) S.pmin)
noncomputable def rand (t : Y) (r : Ω) : ℝ :=
  (if t + f (S.emb r) ∈ T then S.ρ r else 0) / ∑ r, if t + f (S.emb r) ∈ T then S.ρ r else 0

/-- T_c(z) = D(z) g(f z - c t - e'): a function of t = f s only -/
def tgt (t : Y) (l : Λ) (a : Fin L) (z : M) : ℝ := S.D z * S.g (f z - S.ι (S.chal l a) • t - e')
noncomputable def trial : Trial Λ M L :=
  ⟨unif Λ, P, fun l a => S.ι (S.chal l a) • K.s, S.tgt f e' (f K.s), K.u, K.M'⟩

noncomputable def sgn : Sgn Ω Y M Λ (Fin L) (Fin L × C × M) where
  ρ := S.rand f T (f K.s)
  rk r := f K.s + f (S.emb r)
  κ r y l a := (S.trial f e' P K).ker l y a *
    S.ok (S.chal l a) (y + S.ι (S.chal l a) • K.s + S.ι (S.chal l a) • S.emb r) (f y - e')
  out r y l a := (a, S.chal l a, y + S.ι (S.chal l a) • K.s + S.ι (S.chal l a) • S.emb r)
  n r := max (S.pB r) S.pmin / (K.M' / L)

/-- Real run: r ← Rand, H uniform, loop {y ~ P, mu = mu rk (f y - e'), list = H(mu, slice), pick, shift,
retry test}; the test φ sees rk, (a, c, Z) and all of H. -/
noncomputable def real (mu : Y → Y → W) (j : (W × J → Λ) → Y → J)
    (φ : Y → Fin L × C × M → (W × J → Λ) → ℝ) : ℝ :=
  (S.sgn f T e' P K).real P (fun rk y => mu rk (f y - e')) j φ

def okr (t : Y) (r : Ω) (x : Λ × Fin L × M) : ℝ :=
  S.ok (S.chal x.1 x.2.1) (x.2.2 + S.ι (S.chal x.1 x.2.1) • S.emb r) (f x.2.2 - S.ι (S.chal x.1 x.2.1) • t - e')
/-- δ + δ0 of the list-rejection trial for this (A, e', key) -/
noncomputable def d : ℝ := (S.trial f e' P K).δ + (S.trial f e' P K).δ0
/-- E_r |mass of T ok at this (A, e') - p_B(r)|: the grid-mass term -/
noncomputable def η (t : Y) : ℝ :=
  ∑ r, S.rand f T t r * |Trial.pOk (unif Λ) (S.tgt f e' t) (S.okr f e' t r) - S.pB r|
noncomputable def tvU (t : Y) : ℝ :=
  tv (push (fun z : Ω × (C × M) => (t + f (S.emb z.1), z.2)) (condT (fun _ r => t + f (S.emb r)) T S.joint))
     (fun v => unifOn T v.1 * (marg S.joint v.2 / ∑ z, S.joint z))

structure OK : Prop where
  marg : ∀ a (F : C → ℝ), ∑ l, unif Λ l * F (S.chal l a) = ∑ c, unif C c * F c
  ρ0 : ∀ r, 0 ≤ S.ρ r
  D0 : ∀ z, 0 ≤ S.D z
  g0 : ∀ w, 0 ≤ S.g w
  ok0 : ∀ c Z w, 0 ≤ S.ok c Z w
  ok1 : ∀ c Z w, S.ok c Z w ≤ 1
  p0 : 0 < S.pmin
  pB : ∀ r, S.ρ r ≠ 0 → S.pmin ≤ S.pB r
  L0 : 0 < L

variable {S f T e' P K}

theorem OK.trial (h : S.OK) (hP : IsLaw P) (hu : ∀ l y a, 0 ≤ K.u l y a) (hM : 0 < K.M') :
    (S.trial f e' P K).OK :=
  ⟨unif_isLaw, hP, fun _ _ _ => mul_nonneg (h.D0 _) (h.g0 _), hu, hM, h.L0⟩
theorem OK.rand0 (h : S.OK) (t : Y) (r : Ω) : 0 ≤ S.rand f T t r := by
  have : ∀ r, 0 ≤ if t + f (S.emb r) ∈ T then S.ρ r else 0 := fun r => by
    split_ifs; exacts [h.ρ0 r, le_rfl]
  exact div_nonneg (this r) (sum_nonneg fun r _ => this r)
theorem rand1 (t : Y) : ∑ r, S.rand f T t r ≤ 1 := by
  unfold rand; rw [← sum_div]; exact div_self_le_one _
theorem OK.gbar0 (h : S.OK) (c Z) : 0 ≤ S.gbar c Z :=
  sum_nonneg fun _ _ => mul_nonneg (unif_isLaw.nonneg _) (mul_nonneg (h.g0 _) (h.ok0 _ _ _))
theorem OK.joint0 (h : S.OK) (v) : 0 ≤ S.joint v :=
  mul_nonneg (h.ρ0 _) (div_nonneg (mul_nonneg (mul_nonneg (unif_isLaw.nonneg _) (h.D0 _)) (h.gbar0 _ _))
    (h.p0.le.trans (le_max_right _ _)))
theorem OK.joint_r (h : S.OK) (r) : ∑ v, S.joint (r, v) = S.ρ r := by
  simp only [joint, ← mul_sum, ← sum_div]
  by_cases hr : S.ρ r = 0
  · simp [hr]
  · rw [max_eq_left (h.pB r hr)]
    exact (congrArg _ (div_self (h.p0.trans_le (h.pB r hr)).ne')).trans (mul_one _)
theorem OK.sum_joint (h : S.OK) : ∑ v, S.joint v = ∑ r, S.ρ r := by
  rw [Fintype.sum_prod_type]; simp only [h.joint_r]

theorem OK.sgn (h : S.OK) (ht : (S.trial f e' P K).OK) (mu : Y → Y → W) :
    (S.sgn f T e' P K).OK P (fun rk y => mu rk (f y - e'))
      (fun rk v => mu rk (f v.2.2 - S.ι v.2.1 • rk - e')) (S.pmin / (K.M' / L)) := by
  have hk : 0 < K.M' / L := by have := h.L0; have : 0 < K.M' := ht.M; positivity
  refine ⟨h.rand0 _, rand1 _, ht.P.nonneg, fun r y l a => mul_nonneg (ht.ker0 _ _ _) (h.ok0 _ _ _),
    fun r y l => (sum_le_sum fun a _ => mul_le_of_le_one_right (ht.ker0 _ _ _) (h.ok1 _ _ _)).trans
      (ht.ker1 l y), div_pos h.p0 hk, fun r => div_le_div_of_nonneg_right (le_max_right _ _) hk.le,
    fun r y l a => ?_⟩
  simp only [LS.sgn, Setup.commit]

theorem sum_κ (r : Ω) (Φ : Λ × Fin L × M → ℝ) :
    ∑ x : M × Fin L, ∑ l, unif Λ l * (P x.1 * (S.sgn f T e' P K).κ r x.1 l x.2) *
        Φ (l, x.2, x.1 + S.ι (S.chal l x.2) • K.s)
      = ∑ x, (S.trial f e' P K).mass x * S.okr f e' (f K.s) r x * Φ x := by
  rw [Trial.sum_shift (t := S.trial f e' P K), sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
  rw [Trial.mass_eq]
  simp only [sgn, okr, trial, map_add, map_smul, add_sub_cancel_right]; ring

theorem OK.off (h : S.OK) (ht : (S.trial f e' P K).OK) :
    (S.sgn f T e' P K).off P ≤ (S.d f e' P K + S.η f T e' (f K.s)) / S.pmin := by
  have hk : 0 < K.M' / L := by have := h.L0; have : 0 < K.M' := ht.M; positivity
  have d0 : 0 ≤ S.d f e' P K := ht.δ_nonneg
  have p0 := h.p0
  calc _ ≤ ∑ r, S.rand f T (f K.s) r * ((S.d f e' P K +
        |Trial.pOk (unif Λ) (S.tgt f e' (f K.s)) (S.okr f e' (f K.s) r) - S.pB r|) / S.pmin) := by
        refine sum_le_sum fun r _ => ?_
        by_cases hr : S.ρ r = 0
        · simp [LS.sgn, rand, hr]
        refine mul_le_mul_of_nonneg_left ?_ (h.rand0 _ r)
        have e := sum_κ (S := S) (f := f) (T := T) (e' := e') (P := P) (K := K) r (fun _ => 1)
        have e2 : pbar P ((S.sgn f T e' P K).acc r)
            = ∑ x, (S.trial f e' P K).mass x * S.okr f e' (f K.s) r x := by
          simp only [mul_one] at e
          rw [← e, Fintype.sum_prod_type]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          simp only [Sgn.acc, mul_sum, mul_left_comm]
        have b := Trial.pacc_bounds (ok := S.okr f e' (f K.s) r) ht (fun _ => h.ok0 _ _ _) (fun _ => h.ok1 _ _ _)
        have en : (S.sgn f T e' P K).n r = S.pB r / (K.M' / L) := by
          simp only [LS.sgn, max_eq_left (h.pB r hr)]
        rw [e2, en, div_div_eq_mul_div _ (S.pB r)]
        refine div_le_div₀ (by positivity) ?_ p0 (h.pB r hr)
        nth_rewrite 2 [← abs_of_pos hk]
        rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hk.ne']
        refine (abs_sub_le _ (Trial.pOk (unif Λ) (S.tgt f e' (f K.s)) (S.okr f e' (f K.s) r)) _).trans
          (add_le_add ?_ le_rfl)
        change _ - S.d f e' P K ≤ K.M' / L * _ ∧ K.M' / L * _ ≤ Trial.pOk (unif Λ) (S.tgt f e' (f K.s)) _ at b
        change Trial.pOk (unif Λ) (S.tgt f e' (f K.s)) _ - _ ≤ _ ∧ _ at b
        rw [abs_le]; constructor <;> linarith [b.1, b.2]
    _ ≤ _ := by
        simp only [← mul_div_assoc, ← sum_div, mul_add, sum_add_distrib, ← sum_mul]
        exact div_le_div_of_nonneg_right (add_le_add (mul_le_of_le_one_left d0 (rand1 _)) le_rfl) p0.le

noncomputable def X (S : LS R M Y C Ω Λ L) (f : M →ₗ[R] Y) (T : Finset Y) (t : Y) (c : C) (v : Y × M) : ℝ :=
  ∑ r, S.rand f T t r * (S.D (v.2 - S.ι c • S.emb r) / max (S.pB r) S.pmin) * ind (t + f (S.emb r)) v.1
def γ (S : LS R M Y C Ω Λ L) (f : M →ₗ[R] Y) (e' : Y) (c : C) (v : Y × M) : ℝ :=
  S.g (f v.2 - S.ι c • v.1 - e') * S.ok c v.2 (f v.2 - S.ι c • v.1 - e')
/-- secret-free functional: depends on the key through t only -/
noncomputable def idl (S : LS R M Y C Ω Λ L) (f : M →ₗ[R] Y) (T : Finset Y) (e' t : Y)
    (Ψ : Y × Λ × (Fin L × C × M) → ℝ) : ℝ :=
  ∑ a : Fin L, (1 / L) * ∑ l, unif Λ l * ∑ v : Y × M, S.X f T t (S.chal l a) v * S.γ f e' (S.chal l a) v *
    Ψ (v.1, l, a, S.chal l a, v.2)

theorem idl_eq (t : Y) (Ψ : Y × Λ × (Fin L × C × M) → ℝ) : S.idl f T e' t Ψ = ∑ r, S.rand f T t r *
    ∑ x, Trial.ideal (unif Λ) (S.tgt f e' t) x * S.okr f e' t r x / max (S.pB r) S.pmin *
      Ψ (t + f (S.emb r), x.1, x.2.1, S.chal x.1 x.2.1, x.2.2 + S.ι (S.chal x.1 x.2.1) • S.emb r) := by
  simp only [idl, Fintype.sum_prod_type (α₁ := Λ), Fintype.sum_prod_type (α₁ := Fin L),
    mul_sum (s := (univ : Finset Λ)), mul_sum (s := (univ : Finset (Fin L)))]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [X, sum_mul]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single (t + f (S.emb r)) (fun b _ hb => by simp [ind, hb.symm]) (by simp),
    Setup.shift_sum _ (S.ι (S.chal l a) • S.emb r), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e : f (z + S.ι (S.chal l a) • S.emb r) - S.ι (S.chal l a) • (t + f (S.emb r))
      = f z - S.ι (S.chal l a) • t := by simp only [map_add, map_smul, smul_add]; abel
  simp only [γ, e, ind, ite_true, Trial.ideal, tgt, okr, add_sub_cancel_right]; ring

theorem OK.law_idl (h : S.OK) (ht : (S.trial f e' P K).OK) (Ψ : Y × Λ × (Fin L × C × M) → ℝ)
    (hΨ : ∀ v, |Ψ v| ≤ 1 / 2) :
    |∑ v, (S.sgn f T e' P K).law P v * Ψ v - S.idl f T e' (f K.s) Ψ| ≤ (1 / 2) * (S.d f e' P K / S.pmin) := by
  have d0 : 0 ≤ S.d f e' P K := ht.δ_nonneg
  have p0 := h.p0
  rw [Sgn.sum_law, idl_eq]
  refine avg_abs_le _ _ _ _ (h.rand0 _) (rand1 _) (by positivity) fun r => ?_
  have m0 : 0 < max (S.pB r) S.pmin := p0.trans_le (le_max_right _ _)
  have e := sum_κ (S := S) (f := f) (T := T) (e' := e') (P := P) (K := K) r (fun x =>
    K.M' / L / max (S.pB r) S.pmin * Ψ (f K.s + f (S.emb r), x.1, x.2.1, S.chal x.1 x.2.1,
      x.2.2 + S.ι (S.chal x.1 x.2.1) • S.emb r))
  have := test_le_tv
    (fun x => K.M' / L * ((S.trial f e' P K).mass x * S.okr f e' (f K.s) r x) / max (S.pB r) S.pmin)
    (fun x => Trial.ideal (unif Λ) (S.tgt f e' (f K.s)) x * S.okr f e' (f K.s) r x / max (S.pB r) S.pmin)
    (fun x => Ψ (f K.s + f (S.emb r), x.1, x.2.1, S.chal x.1 x.2.1,
      x.2.2 + S.ι (S.chal x.1 x.2.1) • S.emb r)) fun _ => hΨ _
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · congr 2
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun x _ => by ring))
    refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
    have : (S.sgn f T e' P K).n r = max (S.pB r) S.pmin / (K.M' / L) := rfl
    rw [this, div_div_eq_mul_div _ (max _ _)]
    change _ * Ψ (f K.s + f (S.emb r), l, x.2, S.chal l x.2,
      x.1 + S.ι (S.chal l x.2) • K.s + S.ι (S.chal l x.2) • S.emb r) = _
    ring
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp only [← sub_div, abs_div, abs_of_pos m0, ← sum_div]
    refine div_le_div₀ d0 (le_trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      (Trial.scaled_lost (ok := S.okr f e' (f K.s) r) ht fun _ => h.ok1 _ _ _)) p0 (le_max_right _ _)
    rw [abs_sub_comm]
    refine abs_of_nonneg ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (Trial.scaled_le ht x)) (h.ok0 _ _ _)

theorem OK.idl_pair (h : S.OK) (t t' : Y) (Ψ : Y × Λ × (Fin L × C × M) → ℝ) (hΨ : ∀ v, |Ψ v| ≤ 1 / 2) :
    |S.idl f T e' t Ψ - S.idl f T e' t' Ψ|
      ≤ ∑ c, unif C c * ((1 / 2) * ∑ v, |S.X f T t c v - S.X f T t' c v| * S.γ f e' c v) := by
  have γ0 : ∀ c v, 0 ≤ S.γ f e' c v := fun _ _ => mul_nonneg (h.g0 _) (h.ok0 _ _ _)
  have hL : (L : ℝ) ≠ 0 := by have := h.L0; positivity
  refine avg_abs_le _ _ _ _ (fun _ => by positivity) (by simp [hL]) (sum_nonneg fun c _ => mul_nonneg
    (unif_isLaw.nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun v _ => mul_nonneg (abs_nonneg _) (γ0 _ _))))
    fun a => ?_
  rw [← h.marg a, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (unif_isLaw.nonneg l)]
  refine mul_le_mul_of_nonneg_left ((test_le_tv _ _ _ fun v => hΨ _).trans (le_of_eq ?_)) (unif_isLaw.nonneg l)
  simp only [tv, ← sub_mul, abs_mul, abs_of_nonneg (γ0 _ _)]

/-- the grid condition has probability (J/q)^n over e', whatever (A, e) -/
theorem OK.avg_e (h : S.OK) (t t' : Y) :
    ∑ e', unif Y e' * ∑ c, unif C c * ((1 / 2) * ∑ v, |S.X f T t c v - S.X f T t' c v| * S.γ f e' c v)
      ≤ S.tvU f T t + S.tvU f T t' := by
  have pu : ∀ t rk c Z, push (fun z : Ω × (C × M) => (t + f (S.emb z.1), z.2))
      (condT (fun _ r => t + f (S.emb r)) T S.joint) (rk, c, Z) = unif C c * (S.X f T t c (rk, Z) * S.gbar c Z) := by
    intro t rk c Z
    rw [push_side (fun _ r => t + f (S.emb r)), hit, X, sum_mul, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have : ∑ z : Ω × (C × M), (if t + f (S.emb z.1) ∈ T then S.joint z else 0)
        = ∑ r, if t + f (S.emb r) ∈ T then S.ρ r else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [h.joint_r]
    simp only [condT, rand, this]
    split_ifs
    · simp only [joint]; ring
    · simp
  have tri := tv_triangle (push (fun z : Ω × (C × M) => (t + f (S.emb z.1), z.2))
      (condT (fun _ r => t + f (S.emb r)) T S.joint)) (fun v => unifOn T v.1 * (ListSignerMasking.marg S.joint v.2 / ∑ z, S.joint z))
      (push (fun z : Ω × (C × M) => (t' + f (S.emb z.1), z.2)) (condT (fun _ r => t' + f (S.emb r)) T S.joint))
  refine le_trans (le_of_eq ?_) (tri.trans (add_le_add le_rfl (le_of_eq (by simp only [tvU, tv, abs_sub_comm]))))
  have av : ∀ c v, ∑ e', unif Y e' * S.γ f e' c v = S.gbar c v.2 := fun c v =>
    Equiv.sum_comp (Equiv.subLeft (f v.2 - S.ι c • v.1)) (fun w => unif Y w * (S.g w * S.ok c v.2 w))
  simp only [tv, Fintype.sum_prod_type, pu, ← mul_sub, ← sub_mul, abs_mul, abs_of_nonneg (h.gbar0 _ _),
    abs_of_nonneg ((unif_isLaw (Y := C)).nonneg _), mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun rk _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  have := av c (rk, Z)
  simp only at this
  rw [← this]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- one side's error besides the leftover-hash term: (delta + eta/2 + Mr sqrt(2 ln(2 N_J) Col(mu))) / pmin -/
noncomputable def err (S : LS R M Y C Ω Λ L) (J : Type*) [Fintype J] (f : M →ₗ[R] Y) (T : Finset Y) (e' : Y)
    (P : M → ℝ) (K : Key M Λ L) (χ : ℝ) : ℝ :=
  (S.d f e' P K + S.η f T e' (f K.s) / 2 + K.M' / L * devR J χ) / S.pmin

/-- **Unlinkability, one action, fixed (A, e).** e' uniform; proposal law, bounds, hash mu, slice map and test may
depend on e'. Keys s, s' do not depend on (e', H). -/
theorem unl_fixed (h : S.OK) (f : M →ₗ[R] Y) (T : Finset Y) (P : Y → M → ℝ) (hP : ∀ e', IsLaw (P e'))
    (s s' : M) (u u' : Y → Λ → M → Fin L → ℝ) (M1 M2 : ℝ) (hu : ∀ e l y a, 0 ≤ u e l y a)
    (hu' : ∀ e l y a, 0 ≤ u' e l y a) (h1 : 0 < M1) (h2 : 0 < M2)
    (mu : Y → Y → Y → W) (χ : Y → ℝ) (hχ : ∀ e' rk, colp (fun y => mu e' rk (f y - e')) (P e') ≤ χ e')
    (j : Y → (W × J → Λ) → Y → J) (φ : Y → Y → Fin L × C × M → (W × J → Λ) → ℝ)
    (hφ : ∀ e a b c, |φ e a b c| ≤ 1 / 2) :
    ∑ e', unif Y e' * |S.real f T e' (P e') ⟨s, u e', M1⟩ (mu e') (j e') (φ e')
        - S.real f T e' (P e') ⟨s', u' e', M2⟩ (mu e') (j e') (φ e')|
      ≤ ∑ e', unif Y e' * (S.err J f T e' (P e') ⟨s, u e', M1⟩ (χ e') + S.err J f T e' (P e') ⟨s', u' e', M2⟩ (χ e'))
        + (S.tvU f T (f s) + S.tvU f T (f s')) := by
  refine le_trans ?_ (add_le_add le_rfl (h.avg_e (f s) (f s')))
  rw [← sum_add_distrib]
  refine sum_le_sum fun e' _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (unif_isLaw.nonneg _)
  have t1 : (S.trial f e' (P e') ⟨s, u e', M1⟩).OK := h.trial (hP e') (hu e') h1
  have t2 : (S.trial f e' (P e') ⟨s', u' e', M2⟩).OK := h.trial (hP e') (hu' e') h2
  have p := Sgn.pair (h.sgn (T := T) t1 (mu e')) (h.sgn (T := T) t2 (mu e')) (hχ e') (j e') (φ e') (hφ e')
  have o1 := h.off (T := T) t1
  have o2 := h.off (T := T) t2
  have t := tv_le_of_tests _ _ _ fun Ψ hΨ => (abs_sub_le _ _ _).trans (add_le_add (h.law_idl (T := T) t1 Ψ hΨ)
    ((abs_sub_le _ _ _).trans (add_le_add (h.idl_pair (f s) (f s') Ψ hΨ)
      ((abs_sub_comm _ _).trans_le (h.law_idl (T := T) t2 Ψ hΨ)))))
  refine p.trans ?_
  simp only [err, one_div_div, add_div, add_mul, div_right_comm _ (2 : ℝ), mul_div_right_comm _ (devR J _)] at *
  linarith

/-- without a grid (g = 1, ok blind to w1) eta vanishes -/
theorem η_zero (h : S.OK) (hg : ∀ w, S.g w = 1) (hok : ∀ c Z w, S.ok c Z w = S.ok c Z 0) (t : Y) :
    S.η f T e' t = 0 := by
  have hL : (L : ℝ) ≠ 0 := by have := h.L0; positivity
  refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ (abs_eq_zero.mpr (sub_eq_zero.mpr ?_))
  have gb : ∀ c Z, S.gbar c Z = S.ok c Z 0 := fun c Z => by
    rw [gbar, sum_congr rfl fun w _ => by rw [hg, hok], ← sum_mul, unif_isLaw.sum]; ring
  have e : S.pB r = ∑ c, unif C c * ∑ z, S.D z * S.ok c (z + S.ι c • S.emb r) 0 := by
    rw [pB, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Setup.shift_sum _ (S.ι c • S.emb r), mul_sum]
    simp [gb, mul_assoc]
  have : S.pB r = ∑ a : Fin L, (1 / L) * S.pB r := by simp [hL]
  rw [this, Trial.pOk, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [e, ← h.marg a, sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [okr, hok]; simp only [Trial.ideal, tgt, hg]; ring

/-- the real run has total weight 1: shifting the test by a constant x shifts the real run by x, when Rand and the loop terminate -/
theorem real_shift (mu : Y → Y → W) (j : (W × J → Λ) → Y → J) (φ : Y → Fin L × C × M → (W × J → Λ) → ℝ) (x : ℝ)
    (h1 : (∑ r, if f K.s + f (S.emb r) ∈ T then S.ρ r else 0) ≠ 0)
    (h2 : ∀ r (H : W → Λ), S.ρ r ≠ 0 → ∑ x : M × Fin L, P x.1 *
      (S.sgn f T e' P K).κ r x.1 (H (mu ((S.sgn f T e' P K).rk r) (f x.1 - e'))) x.2 ≠ 0) :
    S.real f T e' P K mu j (fun a b c => φ a b c - x) = S.real f T e' P K mu j φ - x := by
  have r1 : ∑ r, (S.sgn f T e' P K).ρ r = 1 := by
    simp only [sgn, rand]; rw [← sum_div]; exact div_self h1
  conv_rhs => rw [← one_mul x, ← r1, sum_mul]
  simp only [real, Sgn.real, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : S.ρ r = 0
  · simp [sgn, rand, hr]
  have := fun H : W × J → Λ => div_self (h2 r (fun w => H (w, j H ((S.sgn f T e' P K).rk r))) hr)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div, this, unif_isLaw.sum, one_mul]
end LS
end ListRejectionSig.ListSignerMasking
#print axioms ListRejectionSig.ListSignerMasking.orbit_program
#print axioms ListRejectionSig.ListSignerMasking.orbit_marg
#print axioms ListRejectionSig.ListSignerMasking.LS.unl_fixed
#print axioms ListRejectionSig.ListSignerMasking.LS.η_zero
#print axioms ListRejectionSig.ListSignerMasking.LS.real_shift
