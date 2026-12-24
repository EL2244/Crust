import LatticeFold.Roots
import LatticeFold.Theta
/-! The count of representatives of J_s^t in an ellipsoid. -/
open Finset Matrix Real IntegerGaussian LatticeThetaSums
noncomputable section
namespace LatticeFold
open Classical
namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t : ℕ} {γ : ℝ}

def mulR (x : R) : AddSubgroup R := (LinearMap.range (LinearMap.mulLeft ℤ x)).toAddSubgroup
theorem mem_mulR {x y : R} : y ∈ mulR x ↔ ∃ w, x * w = y := Iff.rfl
include c in
theorem mul_inj {x : R} (hx : x ≠ 0) : Function.Injective (LinearMap.mulLeft ℤ x) :=
  (injective_iff_map_eq_zero _).2 fun y e => by
    have : c.ζ ⟨0, c.h0⟩ x * c.ζ ⟨0, c.h0⟩ y = 0 := by rw [← map_mul, show x * y = 0 from e, map_zero]
    exact c.nz _ _ ((mul_eq_zero.1 this).resolve_left fun z => hx (c.nz _ _ z))
theorem index_mulR {x : R} (hx : x ≠ 0) : (mulR x).index = (Algebra.leftMulMatrix c.b x).det.natAbs := by
  haveI := Module.Free.of_basis c.b
  haveI := Module.Finite.of_basis c.b
  have := Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ (c.mul_inj hx))
  rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix]
  refine this.symm.trans (congrArg (fun g : R →ₗ[ℤ] R => (LinearMap.det g).natAbs) ?_)
  ext; rfl
include c in
theorem card_Rp : Nat.card Rp = p ^ (2 * h) := by
  have p0 : (p : R) ≠ 0 := fun e => by
    have := congrArg (c.ζ ⟨0, c.h0⟩) e
    simp only [map_natCast, map_zero, Nat.cast_eq_zero] at this
    exact c.p0.ne' this
  have k : c.red.toAddMonoidHom.ker = mulR (p : R) := by
    ext x; exact (c.ker x).trans (exists_congr fun _ => eq_comm)
  have a := AddSubgroup.index_ker c.red.toAddMonoidHom
  rw [k, c.index_mulR p0, AddMonoidHom.range_eq_top.2 c.surj, AddSubgroup.card_top, map_natCast] at a
  rw [← a, ← Matrix.diagonal_natCast, det_diagonal]
  simp [Int.natAbs_pow]
def inJ' (s : Fin f) : c.F s →+ Rp := c.e.symm.toAddMonoidHom.comp (AddMonoidHom.single c.F s)
theorem inJ_inj (s : Fin f) : Function.Injective (c.inJ s) := c.e.symm.injective.comp (Pi.single_injective s)
theorem inJ_mul (s : Fin f) (a : c.F s) (w : Rp) : c.inJ s a * w = c.inJ s (a * c.e w s) := by
  apply c.e.injective
  simp only [inJ, map_mul, RingEquiv.apply_symm_apply]
  exact (Pi.single_mul_left _).symm
/-- The lattice of representatives of J_s. -/
def lat (s : Fin f) : AddSubgroup R := (c.inJ' s).range.comap c.red.toAddMonoidHom
theorem mem_lat {s : Fin f} {y : R} : y ∈ c.lat s ↔ ∃ a, c.inJ s a = c.red y := Iff.rfl
theorem cosets {s : Fin f} {x : R} (hx : x ≠ 0) (hs : x ∈ c.lat s) :
    (mulR x).relIndex (c.lat s) * p ^ (2 * h) = (Algebra.leftMulMatrix c.b x).det.natAbs * Q := by
  have le : mulR x ≤ c.lat s := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨a, e⟩ := hs
    exact ⟨_, (c.inJ_mul s a (c.red w)).symm.trans ((congrArg (· * _) e).trans (map_mul c.red x w).symm)⟩
  have a := AddSubgroup.index_mul_card (c.inJ' s).range
  have b : Nat.card (c.inJ' s).range = Q := by
    exact (Nat.card_congr (AddMonoidHom.ofInjective (f := c.inJ' s) (c.inJ_inj s)).toEquiv).symm.trans
      (Nat.card_eq_fintype_card.trans (c.card s))
  rw [← c.index_mulR hx, ← AddSubgroup.relIndex_mul_index le, ← c.card_Rp, ← a, b, lat,
    AddSubgroup.index_comap_of_surjective _ c.surj, mul_assoc]

/-- The squared norm of v/ĝ. -/
def q (g : Fin h → ℝ) (v : Fin (2 * h) → ℝ) : ℝ := (∑ k, ‖c.emb k v‖ ^ 2 / g k ^ 2) / h
def V : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ := fun a i =>
  part (finProdFinEquiv.symm a).1 (c.ζ (finProdFinEquiv.symm a).2 (c.b i)) / √h
theorem V_form (d : Fin h → ℝ) (v : Fin (2 * h) → ℝ) :
    v ⬝ᵥ (c.Vᵀ * diagonal (fun a => d (finProdFinEquiv.symm a).2) * c.V) *ᵥ v = (∑ k, ‖c.emb k v‖ ^ 2 * d k) / h := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← part_sq, sum_mul, sum_div]
  refine sum_congr rfl fun b _ => ?_
  have : (c.V *ᵥ v) (finProdFinEquiv (b, k)) = part b (c.emb k v) / √h := by
    simp only [mulVec, dotProduct, V, Equiv.symm_apply_apply, div_mul_eq_mul_div, ← sum_div, part_sum, emb]
  rw [mulVec_diagonal, this, Equiv.symm_apply_apply, mul_left_comm, ← pow_two, div_pow, sq_sqrt c.hpos.le]; ring
theorem V_orth : c.Vᵀ * c.V = 1 := by
  ext i j
  have g := c.gram i j
  have h0 := c.hpos
  rw [mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_comm, one_apply]
  simp only [transpose_apply, V, Equiv.symm_apply_apply, div_mul_div_comm, mul_self_sqrt h0.le, ← sum_div]
  rw [show ∑ k, ∑ b, part b (c.ζ k (c.b i)) * part b (c.ζ k (c.b j)) = _ from
    (sum_congr rfl fun k _ => by simp [part]).trans g]
  split_ifs <;> simp [h0.ne']

/-- The Gaussian weight of a finite set of representatives of J_s. -/
theorem weight_le {lam σ gm gb a : ℝ} (hl : c.Short lam) (s : Fin f) (g : Fin h → ℝ) (gm0 : 0 < gm) (hg : ∀ k, gm ≤ g k)
    (gb0 : 0 ≤ gb) (hb : ∏ k, g k ≤ gb ^ h) (σ0 : 0 < σ) (ha : lam ^ 2 ≤ a * (σ * gm) ^ 2) (S : Finset R)
    (hS : ∀ y ∈ S, y ∈ c.lat s) :
    ∑ y ∈ S, exp (-π * (c.q g (c.co y) / σ ^ 2)) ≤ (1 + eps a) ^ (2 * h) * (σ * gb) ^ (2 * h) * Q / p ^ (2 * h) := by
  obtain ⟨x, hx, ⟨u, hu⟩, xs⟩ := hl s
  have g0 : ∀ k, 0 < g k := fun k => gm0.trans_le (hg k)
  have h0 := c.hpos
  have p0 : (0 : ℝ) < p := by exact_mod_cast c.p0
  have cs := c.cosets hx ⟨u, hu.symm⟩
  have ix := c.index_mulR hx
  set M := Algebra.leftMulMatrix c.b x with hM
  let Mr : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ := (Int.castRingHom ℝ).mapMatrix M
  have co_mul : ∀ w, Mr *ᵥ c.co w = c.co (x * w) := fun w => by
    ext i
    have := congrArg (fun v => ((v i : ℤ) : ℝ)) (Algebra.leftMulMatrix_mulVec_repr c.b x w)
    simpa [Mr, co, mulVec, dotProduct] using this
  have dM : Mr.det = M.det := ((Int.castRingHom ℝ).map_det M).symm
  have M0 : M.det ≠ 0 := by
    rw [hM, Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix]
    haveI := Module.Free.of_basis c.b
    haveI := Module.Finite.of_basis c.b
    exact fun z => LinearMap.ker_eq_bot.2 (c.mul_inj hx) |> (LinearMap.det_eq_zero_iff_ker_ne_bot.1 z)
  have Mu : IsUnit Mr.det := by rw [dM]; exact (Int.cast_ne_zero.2 M0).isUnit
  let d : Fin h → ℝ := fun k => (g k ^ 2 * σ ^ 2)⁻¹
  let H := c.Vᵀ * diagonal (fun a => d (finProdFinEquiv.symm a).2) * c.V
  have hH : ∀ v, v ⬝ᵥ H *ᵥ v = c.q g v / σ ^ 2 := fun v => by
    rw [c.V_form, q, div_right_comm, sum_div, sum_div, sum_div]
    exact sum_congr rfl fun k _ => by simp only [d]; field_simp
  have dV : c.V.det * c.V.det = 1 := by simpa using congrArg det c.V_orth
  have pH : H.PosDef := by
    have := (PosDef.diagonal (d := fun a : Fin (2 * h) => d (finProdFinEquiv.symm a).2) fun a => by
      have := g0 (finProdFinEquiv.symm a).2; positivity).conjTranspose_mul_mul_same (B := c.V)
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one _ dV)))
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  let G := Mrᵀ * H * Mr
  have pG : G.PosDef := by
    have := pH.conjTranspose_mul_mul_same (B := Mr) (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Mu))
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hG : ∀ v, v ⬝ᵥ G *ᵥ v = c.q g (Mr *ᵥ v) / σ ^ 2 := fun v => by
    rw [← hH, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have dG : √G.det = |(M.det : ℝ)| * ((∏ k, g k) ^ 2 * σ ^ (2 * h))⁻¹ := by
    have : G.det = (|(M.det : ℝ)| * ((∏ k, g k) ^ 2 * σ ^ (2 * h))⁻¹) ^ 2 := by
      simp only [G, H, det_mul, det_transpose, det_diagonal, dM]
      rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, mul_right_comm c.V.det, dV]
      simp only [Equiv.symm_apply_apply, d, prod_inv_distrib, prod_mul_distrib, prod_pow, prod_const, card_univ,
        Fintype.card_fin, mul_pow, sq_abs, inv_pow]
      ring
    rw [this, sqrt_sq (by positivity)]
  have diag : ∀ i, G i i ≤ a := fun i => by
    have e : c.co (c.b i) = Pi.single i 1 := by ext j; simp [co, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have := hG (c.co (c.b i))
    rw [co_mul, e] at this
    rw [show G i i = _ from by simpa using this, div_le_iff₀ (by positivity), q, div_le_iff₀ h0]
    calc _ ≤ ∑ k, ‖c.ζ k x‖ ^ 2 / gm ^ 2 := sum_le_sum fun k _ => by
          rw [emb_co, map_mul, norm_mul, c.unit, mul_one]; gcongr; exact hg k
      _ ≤ _ := by
          rw [← sum_div, sq_eq, div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left (xs.trans ha) h0.le]
  have P0 : 0 < ∏ k, g k := prod_pos fun k _ => g0 k
  have A0 : 0 < |(M.det : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 M0)
  have e0 : 0 ≤ eps a := tsum_nonneg fun _ => by positivity
  set K := (1 + eps a) ^ (2 * h) * (σ * gb) ^ (2 * h) / |(M.det : ℝ)| with hK
  have tK : ∀ v, th G v ≤ K := fun v => by
    have := theta_le a _ G pG diag v
    rw [dG, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [hK, le_div_iff₀' A0]
    refine this.trans ?_
    rw [mul_pow, mul_comm (σ ^ _), mul_comm 2 h, pow_mul gb]; gcongr
  let π' := QuotientAddGroup.mk' (mulR x)
  have one : ∀ z ∈ S.image π', ∑ y ∈ S with π' y = z, exp (-π * (c.q g (c.co y) / σ ^ 2)) ≤ K := fun z hz => by
    obtain ⟨y0, -, rfl⟩ := mem_image.1 hz
    have ex : ∀ y, ∃ w, π' y = π' y0 → x * w = y - y0 := fun y => by
      by_cases e : π' y = π' y0
      · exact (mem_mulR.1 (QuotientAddGroup.eq_iff_sub_mem.1 e)).imp fun _ a _ => a
      · exact ⟨0, fun a => absurd a e⟩
    choose w hw using ex
    refine le_trans ?_ (tK (-(Mr⁻¹ *ᵥ c.co y0)))
    refine le_trans (le_of_eq ?_) ((sumN G pG _).sum_le_tsum ((S.filter fun y => π' y = π' y0).image fun y => ⇑(c.b.repr (w y)))
      fun _ _ => (gs_pos _ _).le)
    rw [sum_image fun y a y' b e => by
      have e := c.b.repr.injective (DFunLike.coe_injective e)
      have := (hw y (mem_filter.1 a).2).symm.trans (e ▸ hw y' (mem_filter.1 b).2)
      exact sub_left_injective this]
    refine sum_congr rfl fun y a => ?_
    rw [gs, hG, sub_neg_eq_add, mulVec_add, mulVec_mulVec, mul_nonsing_inv _ Mu, one_mulVec,
      show re ⇑(c.b.repr (w y)) = c.co (w y) from rfl, co_mul, hw y (mem_filter.1 a).2]
    congr 4; ext i; simp [co]
  have cd : (S.image π').card ≤ (mulR x).relIndex (c.lat s) := by
    haveI : Finite (R ⧸ mulR x) := Nat.finite_of_card_ne_zero (ix.trans_ne (Int.natAbs_ne_zero.2 M0))
    have := AddSubgroup.relIndex_ker (c.lat s) π'
    rw [QuotientAddGroup.ker_mk'] at this
    rw [this, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun z hz => ?_) (Set.toFinite _)
    obtain ⟨y, a, rfl⟩ := mem_image.1 hz
    exact ⟨y, hS y a, rfl⟩
  rw [← sum_fiberwise_of_maps_to (g := π') fun y a => mem_image_of_mem _ a]
  refine (sum_le_card_nsmul _ _ _ one).trans ?_
  have cs' : ((mulR x).relIndex (c.lat s) : ℝ) * p ^ (2 * h) = |(M.det : ℝ)| * Q := by
    have := congrArg (Nat.cast (R := ℝ)) cs
    simpa using this
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
  rw [eq_div_iff (by positivity), mul_right_comm, cs', hK]; field_simp

/-- Δ has a representative y with |y/ĝ| ≤ r. -/
def Near (s : Fin f) (g : Fin h → ℝ) (r : ℝ) (Δ : Fin t → c.F s) : Prop :=
  ∃ y : Fin t → R, (∀ i, c.red (y i) = c.inJ s (Δ i)) ∧ (∑ k, (∑ i, ‖c.ζ k (y i)‖ ^ 2) / g k ^ 2) / h ≤ r ^ 2

theorem near_le {lam r gm gb : ℝ} (hl : c.Short lam) (l0 : 0 ≤ lam) (t0 : 0 < t) (s : Fin f) (g : Fin h → ℝ) (gm0 : 0 < gm)
    (hg : ∀ k, gm ≤ g k) (gb0 : 0 ≤ gb) (hb : ∏ k, g k ≤ gb ^ h) (r0 : 0 < r)
    (wide : lam * √(log (4 * (t * (2 * h) : ℕ)) / π) ≤ r * √(2 * π / (t * (2 * h) : ℕ)) * gm) :
    unif (fun Δ : Fin t → c.F s => if c.Near s g r Δ then 1 else 0) ≤ cnt (t * (2 * h)) (r * gb) / p ^ (t * (2 * h)) := by
  have N0 : 0 < t * (2 * h) := Nat.mul_pos t0 (by have := c.h0; omega)
  have ep := eps_pow N0
  set N := t * (2 * h) with hN
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have L0 : 0 < log (4 * N : ℝ) := log_pos (by linarith)
  have p0 : (0 : ℝ) < p := by exact_mod_cast c.p0
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast Fintype.card_pos.trans_eq (c.card s)
  set σ := r * √(2 * π / N) with hσ
  have σ0 : 0 < σ := by positivity
  have σ2 : σ ^ 2 = r ^ 2 * (2 * π / N) := by rw [hσ, mul_pow, sq_sqrt (by positivity)]
  have ha : lam ^ 2 ≤ π / log (4 * N) * (σ * gm) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) wide 2
    rw [mul_pow, sq_sqrt (by positivity)] at this
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
    field_simp
  have ex : ∀ Δ : Fin t → c.F s, ∃ y : Fin t → R, (∀ i, c.red (y i) = c.inJ s (Δ i)) ∧
      (c.Near s g r Δ → ∑ i, c.q g (c.co (y i)) ≤ r ^ 2) := fun Δ => by
    by_cases e : c.Near s g r Δ
    · obtain ⟨y, a, b⟩ := e
      refine ⟨y, a, fun _ => le_of_eq_of_le ?_ b⟩
      simp only [q, emb_co, ← sum_div]
      rw [sum_comm]; simp only [← sum_div]
    · choose y hy using fun i => c.surj (c.inJ s (Δ i))
      exact ⟨y, hy, fun a => absurd a e⟩
  choose Y hY hq using ex
  let S : Finset R := univ.image fun z : (Fin t → c.F s) × Fin t => Y z.1 z.2
  let ρ : R → ℝ := fun y => exp (-π * (c.q g (c.co y) / σ ^ 2))
  let φ : c.F s → ℝ := fun a => ∑ y ∈ S with c.red y = c.inJ s a, ρ y
  have φ0 : ∀ a, 0 ≤ φ a := fun a => sum_nonneg fun _ _ => (exp_pos _).le
  have W := c.weight_le hl s g gm0 hg gb0 hb σ0 ha S fun y a => by
    obtain ⟨z, -, rfl⟩ := mem_image.1 a
    exact ⟨_, (hY _ _).symm⟩
  have sφ : ∑ a, φ a ≤ ∑ y ∈ S, ρ y := by
    simp only [φ, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun y a => le_of_eq ?_
    obtain ⟨z, -, rfl⟩ := mem_image.1 a
    simp [hY, (c.inJ_inj s).eq_iff]
  have one : ∀ Δ, (if c.Near s g r Δ then (1 : ℝ) else 0) ≤ √(exp 1) ^ N * ∏ i, φ (Δ i) := fun Δ => by
    split_ifs with e
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (prod_le_prod₀ (f := fun i => ρ (Y Δ i)) (fun _ _ => (exp_pos _).le)
        fun i _ => single_le_sum (f := ρ) (fun _ _ => (exp_pos _).le)
          (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ (Δ, i)), hY Δ i⟩)) (by positivity))
      rw [← exp_half, ← exp_nat_mul, ← exp_sum, ← Real.exp_add, ← mul_sum, ← sum_div]
      refine one_le_exp ?_
      have : (∑ i, c.q g (c.co (Y Δ i))) / σ ^ 2 ≤ N / (2 * π) := by
        rw [div_le_iff₀ (by positivity), σ2]
        exact (hq Δ e).trans_eq (by field_simp)
      have := mul_le_mul_of_nonneg_left this pi_pos.le
      rw [show π * (N / (2 * π)) = N * (1 / 2) by field_simp] at this
      linarith
    · exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => φ0 _)
  have e0 : 0 ≤ eps (π / log (4 * N)) := tsum_nonneg fun _ => by positivity
  rw [unif, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (sum_le_sum fun Δ _ => one Δ).trans ?_
  rw [← mul_sum, ← Fintype.prod_sum fun (_ : Fin t) a => φ a, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    c.card, Fintype.card_fin]
  have k := pow_le_pow_left₀ (sum_nonneg fun a _ => φ0 a) (sφ.trans W) t
  rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 * h) t, ← hN] at k
  have cn : cnt N (r * gb) = 2 * (√(exp 1) ^ N * (σ * gb) ^ N) := by
    rw [cnt, ← mul_pow]; congr 2
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← pow_two, mul_pow (√_), mul_pow σ, σ2, sq_sqrt (exp_pos _).le]
    ring
  rw [cn]; push_cast
  calc _ ≤ √(exp 1) ^ N * (2 * (σ * gb) ^ N * Q ^ t / p ^ N) := by refine mul_le_mul_of_nonneg_left (k.trans ?_) (by positivity); gcongr
    _ = _ := by ring
end Cyc
end LatticeFold
