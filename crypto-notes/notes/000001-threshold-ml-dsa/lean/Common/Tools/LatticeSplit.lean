import Common.Tools.LatticeSum
/-! # The posterior under linear hints, and its split into a hard and a soft part -/
noncomputable section
namespace Common.Lattice
open Finset Matrix Common.Gauss
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ## Completing the square -/

/-- The diagonal precision of independent coordinates of widths `h`. -/
def diagP (h : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => 1 / h i ^ 2

theorem form_diagP (h x : ι → ℝ) : form (diagP h) x = ∑ i, x i ^ 2 / h i ^ 2 := by
  simp only [form, diagP, dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem diagP_symm (h : ι → ℝ) : (diagP h).IsSymm := by
  simp [IsSymm, diagP, diagonal_transpose]

theorem form_diagP_nonneg (h x : ι → ℝ) : 0 ≤ form (diagP h) x := by
  rw [form_diagP]; exact sum_nonneg fun i _ => by positivity

theorem form_diagP_pos {h x : ι → ℝ} (hh : ∀ i, h i ≠ 0) (hx : x ≠ 0) : 0 < form (diagP h) x := by
  rw [form_diagP]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := by simpa using hi
  have hp : ∀ {t : ℝ}, t ≠ 0 → 0 < t ^ 2 := fun ht => lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ht))
  exact sum_pos' (fun j _ => by positivity) ⟨i, mem_univ _, div_pos (hp hxi) (hp (hh i))⟩

theorem dot_symm {P : Matrix ι ι ℝ} (hP : P.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]

theorem PD.nonneg {P : Matrix ι ι ℝ} (hP : PD P) (x : ι → ℝ) : 0 ≤ form P x := by
  by_cases hx : x = 0
  · simp [hx, form]
  · exact (hP.pos x hx).le

theorem PD.isUnit_det {P : Matrix ι ι ℝ} (hP : PD P) : IsUnit P.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra h
  have := hP.pos (x - y) (sub_ne_zero.mpr h)
  simp [form, mulVec_sub, hxy] at this

/-- The precision of the old law, whose split into a hard part of widths `h` and a soft part of precision `P₂` the
next section proves. Its inverse is `diag(h²) + P₂⁻¹`. -/
def oldP (h : ι → ℝ) (P₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  P₂ - P₂ * (diagP h + P₂)⁻¹ * P₂

/-- The precision of the hard part given the sum, and the matrix of its centre. -/
def sumP (h : ι → ℝ) (P₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ := diagP h + P₂
def centreM (h : ι → ℝ) (P₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ := (diagP h + P₂)⁻¹ * P₂

/-- Completing the square: `a ⬝ D a + (y - a) ⬝ P₂ (y - a) = y ⬝ P y + (a - M y) ⬝ (D + P₂) (a - M y)`. -/
theorem complete {h : ι → ℝ} {P₂ : Matrix ι ι ℝ} (hP : P₂.IsSymm) (hU : IsUnit (sumP h P₂).det)
    (y a : ι → ℝ) : form (diagP h) a + form P₂ (y - a) =
      form (oldP h P₂) y + form (sumP h P₂) (a - centreM h P₂ *ᵥ y) := by
  set P₃ := sumP h P₂ with hP₃
  set u := centreM h P₂ *ᵥ y with hu'
  have h3 : P₃.IsSymm := by
    rw [hP₃, sumP]; exact (diagP_symm h).add hP
  have hu : P₃ *ᵥ u = P₂ *ᵥ y := by
    rw [hu', centreM, mulVec_mulVec, ← Matrix.mul_assoc, show diagP h + P₂ = P₃ from rfl, mul_nonsing_inv _ hU,
      Matrix.one_mul]
  have e1 : form P₃ (a - u) = a ⬝ᵥ diagP h *ᵥ a + a ⬝ᵥ P₂ *ᵥ a - 2 * (a ⬝ᵥ P₂ *ᵥ y) + u ⬝ᵥ P₂ *ᵥ y := by
    have s : u ⬝ᵥ P₃ *ᵥ a = a ⬝ᵥ P₂ *ᵥ y := by rw [dot_symm h3, hu]
    unfold form
    rw [mulVec_sub, hu, sub_dotProduct, dotProduct_sub, dotProduct_sub, s, hP₃, sumP, add_mulVec, dotProduct_add]
    ring
  have e2 : form (oldP h P₂) y = y ⬝ᵥ P₂ *ᵥ y - u ⬝ᵥ P₂ *ᵥ y := by
    unfold form oldP
    rw [sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← mulVec_mulVec, show (diagP h + P₂)⁻¹ * P₂ = centreM h P₂ from rfl,
      ← hu', dot_symm hP y u]
  have e4 : form P₂ (y - a) = y ⬝ᵥ P₂ *ᵥ y - 2 * (a ⬝ᵥ P₂ *ᵥ y) + a ⬝ᵥ P₂ *ᵥ a := by
    unfold form
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_symm hP y a]
    ring
  rw [e1, e2, e4]
  unfold form
  ring

theorem sumP_pd {h : ι → ℝ} {P₂ : Matrix ι ι ℝ} (hh : ∀ i, h i ≠ 0) (hP : PD P₂) : PD (sumP h P₂) :=
  ⟨(diagP_symm h).add hP.symm, fun x hx => by
    have : form (sumP h P₂) x = form (diagP h) x + form P₂ x := by
      simp [form, sumP, add_mulVec, dotProduct_add]
    rw [this]; exact add_pos_of_pos_of_nonneg (form_diagP_pos hh hx) (hP.nonneg x)⟩

theorem form_sumP (h : ι → ℝ) (P₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    form (sumP h P₂) x = form (diagP h) x + form P₂ x := by
  simp [form, sumP, add_mulVec, dotProduct_add]

/-- The old precision is positive definite, and its form lies below that of `P₂`. -/
theorem oldP_pd {h : ι → ℝ} {P₂ : Matrix ι ι ℝ} (hh : ∀ i, h i ≠ 0) (hP : PD P₂) :
    PD (oldP h P₂) ∧ ∀ y, form (oldP h P₂) y ≤ form P₂ y := by
  have hS := sumP_pd hh hP
  have hU := hS.isUnit_det
  refine ⟨⟨?_, fun y hy => ?_⟩, fun y => ?_⟩
  · unfold oldP
    refine IsSymm.ext fun i j => ?_
    have h3 : ((diagP h + P₂)⁻¹)ᵀ = (diagP h + P₂)⁻¹ := by
      rw [transpose_nonsing_inv]; congr 1; exact hS.symm.eq
    have := congrFun (congrFun (show (P₂ - P₂ * (diagP h + P₂)⁻¹ * P₂)ᵀ = P₂ - P₂ * (diagP h + P₂)⁻¹ * P₂ by
      rw [transpose_sub, transpose_mul, transpose_mul, hP.symm.eq, h3, Matrix.mul_assoc]) j) i
    simpa [transpose_apply] using this.symm
  · have e := complete hP.symm hU y (centreM h P₂ *ᵥ y)
    rw [sub_self, show form (sumP h P₂) 0 = 0 by simp [form], add_zero] at e
    rw [← e]
    by_cases hu : centreM h P₂ *ᵥ y = 0
    · rw [hu, sub_zero]
      exact add_pos_of_nonneg_of_pos (form_diagP_nonneg h 0) (hP.pos y hy)
    · exact add_pos_of_pos_of_nonneg (form_diagP_pos hh hu) (hP.nonneg _)
  · have e := complete hP.symm hU y 0
    rw [sub_zero, show form (diagP h) 0 = 0 by simp [form]] at e
    linarith [hS.nonneg (0 - centreM h P₂ *ᵥ y)]

/-! ## A hard and a soft part -/

theorem conv_apply (p p' : PMF (ι → ℤ)) (z : ι → ℤ) : conv p p' z = ∑' a, p a * p' (z - a) := by
  simp only [conv, bind_pure_comp]
  change (p.bind fun a => (p'.map fun b => a + b)) z = _
  rw [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  rw [PMF.map_apply, tsum_eq_single (z - a)]
  · simp
  · intro b hb
    rw [if_neg]
    intro e; exact hb (by rw [e]; abel)

theorem good_diagP {h : ι → ℝ} (hh : ∀ i, 1 ≤ h i) : Good (diagP h) h :=
  ⟨⟨diagP_symm h, fun _ hx => form_diagP_pos (fun i => (lt_of_lt_of_le one_pos (hh i)).ne') hx⟩,
    fun x => (form_diagP h x).le, hh⟩


/-- **The split.** Let `P₂` be positive definite, let each hard width `hᵢ ≥ 1`, and let the precision of the hard
part given the sum, `diag(1/h²) + P₂`, lie below `diag(1/w²)` with each `wᵢ ≥ 1`. Then the discrete Gaussian of
precision `(diag(h²) + P₂⁻¹)⁻¹` and any centre `c` has at each point at most `loss w` times the mass of the sum of
two independent parts: a hard part of independent coordinates of widths `hᵢ` and centre 0, and a soft part of
precision `P₂` and centre `c`. -/
theorem split {h w : ι → ℝ} {P₂ : Matrix ι ι ℝ} (hh : ∀ i, 1 ≤ h i) (hP : PD P₂)
    (hB : Below (sumP h P₂) w) (hw : ∀ i, 1 ≤ w i) (c : ι → ℝ) :
    RatioLe (.ofReal (loss w)) (gaussMat (oldP h P₂) c) (conv (gaussMat (diagP h) 0) (gaussMat P₂ c)) := by
  have h0 : ∀ i, h i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (hh i)).ne'
  have hS := sumP_pd h0 hP
  have hU := hS.isUnit_det
  obtain ⟨hO, hOle⟩ := oldP_pd h0 hP
  have GD := good_diagP hh
  have G2 : Good P₂ w := ⟨hP, fun x => (show form P₂ x ≤ form (sumP h P₂) x by
    rw [form_sumP]; linarith [form_diagP_nonneg h x]).trans (hB x), hw⟩
  have GO : Good (oldP h P₂) w := ⟨hO, fun x => (hOle x).trans (G2.below x), hw⟩
  obtain ⟨K, hK, hKc⟩ := lattice_near (⟨hS, hB, hw⟩ : Good (sumP h P₂) w)
  set lo := K * ∏ i, (1 - delta (w i)) with hlo
  set hi := K * ∏ i, (1 + delta (w i)) with hhi
  have hlo0 : 0 < lo := mul_pos hK (prod_pos fun i _ => by linarith [delta_lt_one (hw i)])
  have hhi0 : 0 < hi := mul_pos hK (prod_pos fun i _ => by linarith [delta_nonneg (w i)])
  have hL0 : 0 ≤ loss w := by
    unfold loss
    refine prod_nonneg fun i _ => div_nonneg ?_ ?_
    · linarith [delta_nonneg (w i)]
    · linarith [delta_lt_one (hw i)]
  have hF : ENNReal.ofReal (loss w) * .ofReal lo = .ofReal hi := by
    rw [← ENNReal.ofReal_mul hL0]
    congr 1
    rw [hlo, hhi, loss, mul_left_comm, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by
      have hne : 1 - delta (w i) ≠ 0 := (by linarith [delta_lt_one (hw i)] : (0 : ℝ) < 1 - delta (w i)).ne'
      field_simp
  set m : (ι → ℤ) → (ι → ℝ) := fun z => centreM h P₂ *ᵥ fun i => (z i : ℝ) - c i with hm
  -- the pointwise identity
  have PW : ∀ z a : ι → ℤ, wt (diagP h) 0 a * wt P₂ c (z - a) = wt (oldP h P₂) c z * wt (sumP h P₂) (m z) a := by
    intro z a
    have e := complete hP.symm hU (fun i => (z i : ℝ) - c i) (fun i => (a i : ℝ))
    simp only [wt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    have e1 : (fun i => ((a i : ℤ) : ℝ) - (0 : ι → ℝ) i) = fun i => (a i : ℝ) := by funext i; simp
    have e2 : (fun i => (((z - a) i : ℤ) : ℝ) - c i) = (fun i => (z i : ℝ) - c i) - fun i => (a i : ℝ) := by
      funext i; simp; ring
    have e3 : (fun i => ((a i : ℤ) : ℝ) - m z i) = (fun i => (a i : ℝ)) - centreM h P₂ *ᵥ fun i => (z i : ℝ) - c i := by
      funext i; simp [hm]
    rw [e1, e2, e3]
    linarith
  have LD := And.intro (lattice_ne_zero (diagP h) 0) (GD.finite 0)
  have L2 := G2.finite c
  have LO := GO.finite c
  -- the total mass
  have E2 : lattice (diagP h) 0 * lattice P₂ c = ∑' z, wt (oldP h P₂) c z * lattice (sumP h P₂) (m z) := by
    calc lattice (diagP h) 0 * lattice P₂ c = ∑' a, wt (diagP h) 0 a * ∑' z, wt P₂ c (z - a) := by
          rw [lattice_eq, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun a => ?_
          rw [lattice_eq]; congr 1
          exact ((Equiv.subRight a).tsum_eq (wt P₂ c)).symm
      _ = ∑' z, ∑' a, wt (diagP h) 0 a * wt P₂ c (z - a) := by
          rw [ENNReal.tsum_comm]; exact tsum_congr fun a => ENNReal.tsum_mul_left.symm
      _ = _ := tsum_congr fun z => by
          rw [lattice_eq, ← ENNReal.tsum_mul_left]; exact tsum_congr fun a => PW z a
  have E2le : lattice (diagP h) 0 * lattice P₂ c ≤ .ofReal hi * lattice (oldP h P₂) c := by
    rw [E2, lattice_eq, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun z => (mul_le_mul' le_rfl (hKc _).2).trans_eq (mul_comm _ _)
  intro z
  have E1 : conv (gaussMat (diagP h) 0) (gaussMat P₂ c) z =
      wt (oldP h P₂) c z * lattice (sumP h P₂) (m z) / (lattice (diagP h) 0 * lattice P₂ c) := by
    rw [conv_apply]
    simp only [gaussMat_apply LD.2, gaussMat_apply L2, div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl LD.1) (Or.inl LD.2), lattice_eq (sumP h P₂), ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← PW z a]; ring
  rw [gaussMat_apply LO, E1]
  have hhiT : ENNReal.ofReal hi ≠ 0 := (ENNReal.ofReal_pos.mpr hhi0).ne'
  calc wt (oldP h P₂) c z / lattice (oldP h P₂) c
      = ENNReal.ofReal hi * wt (oldP h P₂) c z / (.ofReal hi * lattice (oldP h P₂) c) := by
        rw [ENNReal.mul_div_mul_left _ _ hhiT ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (loss w) * (wt (oldP h P₂) c z * lattice (sumP h P₂) (m z)) /
          (.ofReal hi * lattice (oldP h P₂) c) := by
        refine ENNReal.div_le_div_right ?_ _
        rw [← hF, mul_assoc, mul_comm (ENNReal.ofReal lo)]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hKc _).1)
    _ ≤ ENNReal.ofReal (loss w) * (wt (oldP h P₂) c z * lattice (sumP h P₂) (m z)) /
          (lattice (diagP h) 0 * lattice P₂ c) := ENNReal.div_le_div_left E2le _
    _ = _ := by rw [mul_div_assoc]

/-! ## The split on cosets -/

/-- Every integer point is `r + N u` for exactly one `r ∈ R` and one integer `u`: the set `R` holds one point of each
coset of `N ℤⁿ`. -/
structure Tiling (N : Matrix ι ι ℤ) (R : Finset (ι → ℤ)) : Prop where
  nonempty : R.Nonempty
  unique : ∀ z, ∃! p : (ι → ℤ) × (ι → ℤ), p.1 ∈ R ∧ z = p.1 + N *ᵥ p.2

/-- The real matrix of `N`. -/
def real (N : Matrix ι ι ℤ) : Matrix ι ι ℝ := N.map (Int.castRingHom ℝ)

theorem cast_mulVec (N : Matrix ι ι ℤ) (u : ι → ℤ) :
    (fun i => ((N *ᵥ u) i : ℝ)) = real N *ᵥ fun i => (u i : ℝ) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom ℝ) N u i

theorem form_mulVec (P : Matrix κ κ ℝ) (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    form P (A *ᵥ v) = form (Aᵀ * P * A) v := by
  unfold form
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

/-- The law of the new draw on cosets: a uniform point `r` of `R`, then `r + N u`, where `u` is the sum of a hard part
of widths `h` and a soft part of precision `P₂` at the centre `N⁻¹ (c - r)`. -/
def cosetSplit (N : Matrix ι ι ℤ) (R : Finset (ι → ℤ)) (hR : R.Nonempty) (h : ι → ℝ)
    (P₂ : Matrix ι ι ℝ) (c : ι → ℝ) : PMF (ι → ℤ) :=
  (PMF.uniformOfFinset R hR).bind fun r =>
    (conv (gaussMat (diagP h) 0) (gaussMat P₂ ((real N)⁻¹ *ᵥ (c - fun i => (r i : ℝ))))).map fun u => r + N *ᵥ u

/-- **The split on cosets.** Let `R` tile `ℤⁿ` by cosets of `N ℤⁿ` with `N` invertible over the reals. Let the
precision `P` read in the coordinates `u`, `Nᵀ P N`, be the old precision of a split as in `split`, and lie
below `diag(1/v²)` with each `vᵢ ≥ 1`. Then the discrete Gaussian of precision `P` and centre `c` has at each point
at most `∏ (1 + delta vᵢ)/(1 - delta vᵢ)` times `loss w` times the mass of `cosetSplit`: the coset is then
uniform, and within it the hard and soft parts are independent. -/
theorem coset_split {N : Matrix ι ι ℤ} {R : Finset (ι → ℤ)} (hT : Tiling N R)
    (hN : IsUnit (real N).det) {P : Matrix ι ι ℝ} {h w v : ι → ℝ} {P₂ : Matrix ι ι ℝ}
    (hP0 : (real N)ᵀ * P * real N = oldP h P₂) (hv : Below ((real N)ᵀ * P * real N) v) (hv1 : ∀ i, 1 ≤ v i)
    (hh : ∀ i, 1 ≤ h i) (hP₂ : PD P₂) (hB : Below (sumP h P₂) w) (hw : ∀ i, 1 ≤ w i) (c : ι → ℝ) :
    RatioLe (.ofReal (loss v * loss w)) (gaussMat P c) (cosetSplit N R hT.nonempty h P₂ c) := by
  classical
  set NR := real N with hNR
  set P0 := NRᵀ * P * NR with hP0'
  set c0 : (ι → ℤ) → (ι → ℝ) := fun r => NR⁻¹ *ᵥ (c - fun i => (r i : ℝ)) with hc0
  have h0 : ∀ i, h i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (hh i)).ne'
  obtain ⟨hO, -⟩ := oldP_pd h0 hP₂
  have G0 : Good P0 v := ⟨hP0 ▸ hO, hv, hv1⟩
  obtain ⟨K, hK, hKc⟩ := lattice_near G0
  -- the weight in coset coordinates
  have W : ∀ r u : ι → ℤ, wt P c (r + N *ᵥ u) = wt P0 (c0 r) u := by
    intro r u
    simp only [wt]
    congr 3
    have e : (fun i => (((r + N *ᵥ u) i : ℤ) : ℝ) - c i) = NR *ᵥ ((fun i => (u i : ℝ)) - c0 r) := by
      rw [mulVec_sub, hc0, mulVec_mulVec, mul_nonsing_inv _ hN, one_mulVec]
      have := cast_mulVec N u
      funext i
      have hi := congrFun this i
      simp only [Pi.add_apply, Int.cast_add, Pi.sub_apply] at hi ⊢
      rw [hi]; ring
    rw [e, form_mulVec]
    rfl
  -- the bijection with R × ℤⁿ
  have hbij : Function.Bijective fun p : R × (ι → ℤ) => (p.1 : ι → ℤ) + N *ᵥ p.2 := by
    constructor
    · rintro ⟨⟨r, hr⟩, u⟩ ⟨⟨r', hr'⟩, u'⟩ e
      obtain ⟨p, -, hp⟩ := hT.unique (r + N *ᵥ u)
      have a := hp (r, u) ⟨hr, rfl⟩
      have b := hp (r', u') ⟨hr', by simpa using e⟩
      have := a.trans b.symm
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · intro z
      obtain ⟨⟨r, u⟩, ⟨hr, hz⟩, -⟩ := hT.unique z
      exact ⟨(⟨r, hr⟩, u), hz.symm⟩
  set E := Equiv.ofBijective _ hbij
  have LS : lattice P c = ∑ r ∈ R, lattice P0 (c0 r) := by
    rw [lattice_eq, ← E.tsum_eq, ENNReal.tsum_prod']
    show ∑' (a : R) (b : ι → ℤ), wt P c ((a : ι → ℤ) + N *ᵥ b) = _
    rw [Finset.tsum_subtype R (fun r => ∑' u, wt P c (r + N *ᵥ u))]
    exact sum_congr rfl fun r _ => by rw [lattice_eq]; exact tsum_congr fun u => W r u
  have hcard : (0 : ℝ≥0∞) < R.card := by exact_mod_cast hT.nonempty.card_pos
  set lo := K * ∏ i, (1 - delta (v i))
  set hi := K * ∏ i, (1 + delta (v i))
  have hlo0 : 0 < lo := mul_pos hK (prod_pos fun i _ => by linarith [delta_lt_one (hv1 i)])
  have hhi0 : 0 < hi := mul_pos hK (prod_pos fun i _ => by linarith [delta_nonneg (v i)])
  have Llo : (R.card : ℝ≥0∞) * .ofReal lo ≤ lattice P c := by
    rw [LS, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun r _ => (hKc _).1
  have Lhi : lattice P c ≤ (R.card : ℝ≥0∞) * .ofReal hi := by
    rw [LS, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun r _ => (hKc _).2
  have hf : lattice P c ≠ 0 ∧ lattice P c ≠ ⊤ :=
    ⟨(lt_of_lt_of_le (ENNReal.mul_pos hcard.ne' (ENNReal.ofReal_pos.mpr hlo0).ne') Llo).ne',
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) Lhi⟩
  have hv0 : 0 ≤ loss v := prod_nonneg fun i _ => div_nonneg (by linarith [delta_nonneg (v i)])
    (by linarith [delta_lt_one (hv1 i)])
  have hw0 : 0 ≤ loss w := prod_nonneg fun i _ => div_nonneg (by linarith [delta_nonneg (w i)])
    (by linarith [delta_lt_one (hw i)])
  have hFv : ENNReal.ofReal (loss v) * .ofReal lo = .ofReal hi := by
    rw [← ENNReal.ofReal_mul hv0]
    congr 1
    simp only [lo, hi, loss]
    rw [mul_left_comm, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by
      have hne : 1 - delta (v i) ≠ 0 := (by linarith [delta_lt_one (hv1 i)] : (0 : ℝ) < 1 - delta (v i)).ne'
      field_simp
  intro z
  obtain ⟨⟨r, u⟩, ⟨hr, hz⟩, huniq⟩ := hT.unique z
  simp only at hr hz
  -- the new mass
  have NEW : cosetSplit N R hT.nonempty h P₂ c z =
      (R.card : ℝ≥0∞)⁻¹ * conv (gaussMat (diagP h) 0) (gaussMat P₂ (c0 r)) u := by
    rw [cosetSplit, PMF.bind_apply, tsum_eq_single r]
    · rw [PMF.uniformOfFinset_apply_of_mem hT.nonempty hr, PMF.map_apply, tsum_eq_single u]
      · rw [if_pos hz]
      · intro u' hu'
        rw [if_neg]
        intro e
        have := huniq (r, u') ⟨hr, e⟩
        simp only [Prod.mk.injEq] at this
        exact hu' this.2
    · intro r' hr'
      by_cases hm : r' ∈ R
      · rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
        intro u'
        rw [if_neg]
        intro e
        have := huniq (r', u') ⟨hm, e⟩
        simp only [Prod.mk.injEq] at this
        exact hr' this.1
      · rw [PMF.uniformOfFinset_apply_of_notMem hT.nonempty hm, zero_mul]
  have SP := split hh hP₂ hB hw (c0 r) u
  rw [← hP0] at SP
  rw [gaussMat_apply (G0.finite _)] at SP
  rw [gaussMat_apply hf.2, NEW, hz, W]
  have hP0le : wt P0 (c0 r) u / .ofReal hi ≤ wt P0 (c0 r) u / lattice P0 (c0 r) := ENNReal.div_le_div_left (hKc _).2 _
  have hcardT : (R.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hhiT : ENNReal.ofReal hi ≠ 0 := (ENNReal.ofReal_pos.mpr hhi0).ne'
  set cv := conv (gaussMat (diagP h) 0) (gaussMat P₂ (c0 r)) u
  have A1 : wt P0 (c0 r) u ≤ .ofReal hi * (.ofReal (loss w) * cv) := by
    have := hP0le.trans SP
    rwa [ENNReal.div_le_iff hhiT ENNReal.ofReal_ne_top, mul_comm] at this
  rw [ENNReal.div_le_iff hf.1 hf.2]
  calc wt P0 (c0 r) u ≤ .ofReal hi * (.ofReal (loss w) * cv) := A1
    _ = .ofReal (loss v * loss w) * ((R.card : ℝ≥0∞)⁻¹ * cv) * ((R.card : ℝ≥0∞) * .ofReal lo) := by
        rw [← hFv, ENNReal.ofReal_mul hv0]
        have hc : (R.card : ℝ≥0∞)⁻¹ * R.card = 1 := ENNReal.inv_mul_cancel hcard.ne' hcardT
        calc ENNReal.ofReal (loss v) * .ofReal lo * (.ofReal (loss w) * cv)
            = ENNReal.ofReal (loss v) * .ofReal (loss w) * cv * .ofReal lo * 1 := by ring
          _ = _ := by rw [← hc]; ring
    _ ≤ _ := mul_le_mul' le_rfl Llo

/-- The real matrix of a rectangular integer matrix. -/
def real' (B : Matrix κ ι ℤ) : Matrix κ ι ℝ := B.map (Int.castRingHom ℝ)

/-! ## The law given linear hints -/

/-- The posterior precision of free coordinates `f` when independent coordinates of widths `σ` equal `B f + g`. -/
def postP (σ : κ → ℝ) (B : Matrix κ ι ℝ) : Matrix ι ι ℝ := Bᵀ * diagP σ * B

theorem postP_symm (σ : κ → ℝ) (B : Matrix κ ι ℝ) : (postP σ B).IsSymm := by
  unfold postP IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, (diagP_symm σ).eq, Matrix.mul_assoc]

theorem form_postP (σ : κ → ℝ) (B : Matrix κ ι ℝ) (f : ι → ℝ) :
    form (postP σ B) f = form (diagP σ) (B *ᵥ f) := by
  rw [postP, form_mulVec]

/-- Completing the square in the free coordinates: the weight of `B f + g` is a constant times a Gaussian in `f` with
the posterior precision. -/
theorem fibre_square (σ : κ → ℝ) (B : Matrix κ ι ℝ) (hU : IsUnit (postP σ B).det)
    (g : κ → ℝ) : ∃ c : ι → ℝ, ∃ k : ℝ, ∀ f : ι → ℝ,
      form (diagP σ) (B *ᵥ f + g) = form (postP σ B) (f - c) + k := by
  set P := postP σ B
  set D := diagP σ
  set b := Bᵀ *ᵥ (D *ᵥ g)
  refine ⟨-(P⁻¹ *ᵥ b), form D g - form P (P⁻¹ *ᵥ b), fun f => ?_⟩
  have hD := diagP_symm σ
  have hP := postP_symm σ B
  have hPc : P *ᵥ (P⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have cross : (B *ᵥ f) ⬝ᵥ D *ᵥ g = f ⬝ᵥ b := by
    rw [dotProduct_mulVec f Bᵀ, vecMul_transpose]
  have e1 : form D (B *ᵥ f + g) = form P f + 2 * (f ⬝ᵥ b) + form D g := by
    unfold form
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dot_symm hD g, cross,
      show (B *ᵥ f) ⬝ᵥ D *ᵥ (B *ᵥ f) = form P f from (form_postP σ B f).symm]
    unfold form; ring
  have e2 : form P (f - -(P⁻¹ *ᵥ b)) = form P f + 2 * (f ⬝ᵥ b) + form P (P⁻¹ *ᵥ b) := by
    rw [sub_neg_eq_add]
    unfold form
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hPc, dot_symm hP (P⁻¹ *ᵥ b) f, hPc]
    ring
  rw [e1, e2]; ring

/-- Reading a law through its fibres. Let each outcome `a` be `mk (pr a) (obs a)`, one to one. If each mass of `p` is
at most `F` times the mass of the hint `obs a` times that of `pr a` under the law `q` of the hint, then `p` has at
most `F` times the mass of the law that draws the hint as `p` does and then the rest from `q`. -/
theorem ratio_of_fibres {α β γ : Type} (p : PMF α) (obs : α → β) (pr : α → γ) (mk : γ → β → α)
    (hmk : ∀ a, mk (pr a) (obs a) = a) (hpr : ∀ x H, pr (mk x H) = x ∧ obs (mk x H) = H) (q : β → PMF γ)
    (F : ℝ≥0∞) (hq : ∀ a, p a ≤ F * (p.map obs (obs a) * q (obs a) (pr a))) :
    RatioLe F p ((p.map obs).bind fun H => (q H).map fun x => mk x H) := by
  intro a
  refine (hq a).trans (le_of_eq ?_)
  congr 1
  rw [PMF.bind_apply, tsum_eq_single (obs a)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (pr a)]
    · rw [hmk, if_pos rfl]
    · intro x hx
      rw [if_neg]
      intro e; exact hx (by rw [e, (hpr x (obs a)).1])
  · intro H hH
    have z : ((q H).map fun x => mk x H) a = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr]
      intro x
      rw [if_neg]
      intro e; exact hH (by rw [e, (hpr x H).2])
    rw [z, mul_zero]

/-- **The exact posterior.** Let the outcomes be integer vectors of independent coordinates of widths `σ` and centres
`μ`, and let each outcome be `B f + g H` for one free part `f` and one hint `H`, one to one. Then the mass of each
outcome is the mass of its hint times the mass of its free part under the discrete Gaussian of the posterior
precision `Bᵀ diag(1/σ²) B` at a centre that the hint fixes. -/
theorem posterior {β : Type} (σ μ : κ → ℝ) {d : κ → ℝ} (hG : Good (diagP σ) d)
    (B : Matrix κ ι ℤ) (hU : IsUnit (postP σ (real' B)).det) (obs : (κ → ℤ) → β)
    (pr : (κ → ℤ) → (ι → ℤ)) (g : β → κ → ℤ)
    (hmk : ∀ a, B *ᵥ pr a + g (obs a) = a) (hpr : ∀ x H, pr (B *ᵥ x + g H) = x ∧ obs (B *ᵥ x + g H) = H) :
    ∃ c : β → ι → ℝ, ∀ a, gaussMat (diagP σ) μ a =
      (gaussMat (diagP σ) μ).map obs (obs a) * gaussMat (postP σ (real' B)) (c (obs a)) (pr a) := by
  classical
  let gR : β → κ → ℝ := fun H i => (g H i : ℝ) - μ i
  choose c k hck using fun H => fibre_square σ (real' B) hU (gR H)
  generalize postP σ (real' B) = P at hck ⊢
  refine ⟨c, fun a => ?_⟩
  have castB : ∀ x : ι → ℤ, (fun i => (((B *ᵥ x) i : ℤ) : ℝ)) = real' B *ᵥ fun i => (x i : ℝ) := fun x => by
    funext i; exact RingHom.map_mulVec (Int.castRingHom ℝ) B x i
  -- the weight on a fibre
  have WF : ∀ (H : β) (x : ι → ℤ), wt (diagP σ) μ (B *ᵥ x + g H) = .ofReal (Real.exp (-k H / 2)) * wt P (c H) x := by
    intro H x
    simp only [wt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have e : (fun i => (((B *ᵥ x + g H) i : ℤ) : ℝ) - μ i) = real' B *ᵥ (fun i => (x i : ℝ)) + gR H := by
      rw [← castB]; funext i; simp [gR]; ring
    rw [e, hck H]
    have : (fun i => (x i : ℝ)) - c H = fun i => (x i : ℝ) - c H i := rfl
    rw [this]; ring
  have LD := And.intro (lattice_ne_zero (diagP σ) μ) (hG.finite μ)
  -- the fibre sum
  have FS : ∀ H : β, ∑' x : ι → ℤ, wt (diagP σ) μ (B *ᵥ x + g H) = .ofReal (Real.exp (-k H / 2)) * lattice P (c H) := by
    intro H; rw [lattice_eq, ← ENNReal.tsum_mul_left]; exact tsum_congr fun x => WF H x
  have inj : ∀ H : β, Function.Injective fun x : ι → ℤ => B *ᵥ x + g H := fun H x y e => by
    rw [← (hpr x H).1, ← (hpr y H).1]; exact congrArg pr e
  have hk : ∀ H, ENNReal.ofReal (Real.exp (-k H / 2)) ≠ 0 := fun H => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have LP : ∀ H, lattice P (c H) ≠ 0 ∧ lattice P (c H) ≠ ⊤ := by
    intro H
    refine ⟨?_, ?_⟩
    · exact lattice_ne_zero _ _
    · have le : ENNReal.ofReal (Real.exp (-k H / 2)) * lattice P (c H) ≤ lattice (diagP σ) μ := by
        rw [← FS, lattice_eq]; exact ENNReal.tsum_comp_le_tsum_of_injective (inj H) _
      intro htop
      rw [htop, ENNReal.mul_top (hk H)] at le
      exact LD.2 (top_le_iff.mp le)
  -- the mass of the hint
  have MH : ∀ H : β, (gaussMat (diagP σ) μ).map obs H =
      .ofReal (Real.exp (-k H / 2)) * lattice P (c H) / lattice (diagP σ) μ := by
    intro H
    rw [PMF.map_apply, ← FS, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    have e1 : (∑' a', @ite _ (H = obs a') (Classical.propDecidable _) (gaussMat (diagP σ) μ a') 0) =
        ∑' a' : {a' // obs a' = H}, gaussMat (diagP σ) μ a' := by
      refine Eq.trans ?_ (tsum_subtype {a' | obs a' = H} fun a' => gaussMat (diagP σ) μ a').symm
      exact tsum_congr fun a' => by
        by_cases h : obs a' = H
        · rw [if_pos h.symm, Set.indicator_of_mem (show a' ∈ {a' | obs a' = H} from h)]
        · rw [if_neg (Ne.symm h), Set.indicator_of_notMem (show a' ∉ {a' | obs a' = H} from h)]
    rw [e1]
    let E : (ι → ℤ) ≃ {a' // obs a' = H} :=
      { toFun := fun x => ⟨B *ᵥ x + g H, (hpr x H).2⟩
        invFun := fun a' => pr a'
        left_inv := fun x => (hpr x H).1
        right_inv := fun a' => Subtype.ext (by obtain ⟨a', rfl⟩ := a'; exact hmk a') }
    rw [← E.tsum_eq]
    exact tsum_congr fun x => gaussMat_apply LD.2 _
  rw [gaussMat_apply LD.2, gaussMat_apply (LP (obs a)).2, MH]
  conv_lhs => rw [← hmk a, WF]
  simp only [ENNReal.div_eq_inv_mul]
  have c1 : lattice P (c (obs a)) * (lattice P (c (obs a)))⁻¹ = 1 := ENNReal.mul_inv_cancel (LP _).1 (LP _).2
  calc _ = (lattice (diagP σ) μ)⁻¹ * (ENNReal.ofReal (Real.exp (-k (obs a) / 2)) * wt P (c (obs a)) (pr a)) * 1 :=
        (mul_one _).symm
    _ = _ := by rw [← c1]; ring

end Common.Lattice
