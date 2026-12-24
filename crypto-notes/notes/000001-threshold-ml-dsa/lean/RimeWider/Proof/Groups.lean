import RimeWider.Statement
/-! # Lemma 1: the piece of the corrupt set given the other pieces and the group estimates

The joint draw has a product of Gaussian masses at each point. Fixing every piece but that of `C` and all estimates,
setting the piece of `C` to `z` moves exactly the noises of the draws that miss `C`, each by `z`. So Bayes' rule gives a
Gaussian in `z` times one factor for each such draw, and completing the square gives one Gaussian. -/
noncomputable section
namespace RimeWider.Proof
open Finset RimeWider Common Common.Gauss

variable {N T : ℕ} {ι : Type} [Fintype ι]

/-- Setting the piece of `C` to `e` adds `e` to what the groups that miss `C` hold, and nothing to the others. -/
lemma held_update {M : Type} [AddCommMonoid M] (s : PieceSet N T → M) (C : PieceSet N T) (e : M)
    (G : Finset (Fin N)) :
    held (Function.update s C e) G = held (Function.update s C 0) G + if Disjoint C.1 G then e else 0 := by
  unfold held
  split_ifs with h
  · have hC : C ∈ univ.filter (fun U : PieceSet N T => Disjoint U.1 G) := mem_filter.2 ⟨mem_univ _, h⟩
    rw [← add_sum_erase _ _ hC, ← add_sum_erase _ _ hC]
    simp only [Function.update_self, zero_add]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hU), Function.update_of_ne (ne_of_mem_erase hU)]
  · rw [add_zero]
    refine sum_congr rfl fun U hU => ?_
    have : U ≠ C := by
      rintro rfl
      exact h (mem_filter.1 hU).2
    rw [Function.update_of_ne this, Function.update_of_ne this]

/-- Part 1 of `GroupPosterior`. -/
lemma bare_eq (s : PieceSet N T → ℤ) (ζ : ℤ) (C : PieceSet N T) (G : Finset (Fin N)) :
    estimate s ζ G - held (Function.update s C 0) G = (if Disjoint C.1 G then s C else 0) + ζ := by
  unfold estimate
  conv_lhs => rw [← Function.update_eq_self C s, held_update s C (s C) G]
  rw [Function.update_idem]
  ring

/-- The noise that the estimate `y j` implies when the piece of `C` is `z`: the bare estimate less `z` if the group
misses `C`. -/
lemma noise_at (s : PieceSet N T → ℤ) (y : ι → ℤ) (G : ι → Finset (Fin N)) (C : PieceSet N T) (z : ℤ) (j : ι) :
    ((y j - held (Function.update s C z) (G j) : ℤ) : ℝ) =
      (bare s y G C j : ℝ) - if Disjoint C.1 (G j) then (z : ℝ) else 0 := by
  rw [held_update s C z (G j)]
  unfold bare
  split_ifs <;> push_cast <;> ring

/-- The mass of the joint draw at one point: the pieces' masses times the masses of the noises that the estimates
imply. -/
lemma draw_apply (γ ρ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) (s : PieceSet N T → ℤ) (y : ι → ℤ) :
    draw γ ρ σ G (s, y) =
      (∏ U, gauss (√γ * ρ) 0 (s U)) * ∏ j, gauss (σ j * ρ) 0 (y j - held s (G j)) := by
  unfold draw
  rw [PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single (fun j => y j - held s (G j))]
    · rw [if_pos (by ext <;> simp), Subgaussian.pi_apply, Subgaussian.pi_apply]
    · intro ζ hζ
      rw [if_neg]
      intro h
      apply hζ
      funext j
      have := congrFun (congrArg Prod.snd h) j
      simp only at this
      show ζ j = y j - held s (G j)
      omega
  · intro s' hs'
    rw [PMF.map_apply]
    have : ∀ ζ : ι → ℤ, ¬ (s, y) = (s', fun j => held s' (G j) + ζ j) := fun ζ h => hs' (congrArg Prod.fst h).symm
    simp [this]

/-- The event of a point. -/
lemma mass_point (γ ρ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) (s : PieceSet N T → ℤ) (y : ι → ℤ)
    (C : PieceSet N T) (x : ℤ) :
    (draw γ ρ σ G).toOuterMeasure {p | p.1 = Function.update s C x ∧ p.2 = y} =
      draw γ ρ σ G (Function.update s C x, y) := by
  have : {p : (PieceSet N T → ℤ) × (ι → ℤ) | p.1 = Function.update s C x ∧ p.2 = y} =
      {(Function.update s C x, y)} := by
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  rw [this, PMF.toOuterMeasure_apply_singleton]

/-- The event that fixes every piece but that of `C`, and all estimates, is the union of the points over the values of
that piece. -/
lemma mass_given (γ ρ : ℝ) (σ : ι → ℝ) (G : ι → Finset (Fin N)) (s : PieceSet N T → ℤ) (y : ι → ℤ)
    (C : PieceSet N T) :
    (draw γ ρ σ G).toOuterMeasure {p | (∀ U, U ≠ C → p.1 U = s U) ∧ p.2 = y} =
      ∑' z : ℤ, draw γ ρ σ G (Function.update s C z, y) := by
  set B := {p : (PieceSet N T → ℤ) × (ι → ℤ) | (∀ U, U ≠ C → p.1 U = s U) ∧ p.2 = y}
  set g : ℤ → (PieceSet N T → ℤ) × (ι → ℤ) := fun z => (Function.update s C z, y)
  have hg : Function.Injective g := by
    intro a b h
    have := congrFun (congrArg Prod.fst h) C
    simpa [g] using this
  have hB : ∀ z, g z ∈ B := by
    intro z
    refine ⟨fun U hU => ?_, rfl⟩
    simp [g, Function.update_of_ne hU]
  rw [PMF.toOuterMeasure_apply]
  have hsupp : Function.support (B.indicator (draw γ ρ σ G)) ⊆ Set.range g := by
    intro p hp
    have hpB : p ∈ B := by
      by_contra h
      exact hp (Set.indicator_of_notMem h _)
    refine ⟨p.1 C, ?_⟩
    obtain ⟨h1, h2⟩ := hpB
    ext U
    · by_cases hU : U = C
      · subst hU
        simp [g]
      · simp [g, Function.update_of_ne hU, h1 U hU]
    · simp [g, h2]
  rw [← hg.tsum_eq hsupp]
  exact tsum_congr fun z => Set.indicator_of_mem (hB z) _

/-- The real mass of the draw at a point whose other pieces are those of `s`: a constant times the weight of `z`. -/
lemma draw_real {γ ρ : ℝ} {σ : ι → ℝ} (hw : GroupWidths γ ρ σ) (G : ι → Finset (Fin N)) (s : PieceSet N T → ℤ)
    (y : ι → ℤ) (C : PieceSet N T) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ, (draw γ ρ σ G (Function.update s C z, y)).toReal =
      c * (rho (√γ * ρ) z * ∏ j, rho (σ j * ρ) ((bare s y G C j : ℝ) - if Disjoint C.1 (G j) then (z : ℝ) else 0)) := by
  have hp : √γ * ρ ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 hw.piece).ne' hw.width
  have hn : ∀ j, σ j * ρ ≠ 0 := fun j => mul_ne_zero (hw.noise j) hw.width
  set c := (∏ U ∈ univ.erase C, (gauss (√γ * ρ) 0 (s U)).toReal) / theta (√γ * ρ) 0 *
    ∏ j, (theta (σ j * ρ) 0)⁻¹ with hc
  refine ⟨c, ?_, fun z => ?_⟩
  · refine mul_pos (div_pos (prod_pos fun U _ => ?_) (theta_pos' hp 0)) (prod_pos fun j _ => inv_pos.2 (theta_pos' (hn j) 0))
    rw [gauss_apply_real hp]
    exact div_pos (rho_pos _ _) (theta_pos' hp 0)
  rw [draw_apply, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← mul_prod_erase univ _ (mem_univ C)]
  have he : ∀ U ∈ univ.erase C, (gauss (√γ * ρ) 0 (Function.update s C z U)).toReal = (gauss (√γ * ρ) 0 (s U)).toReal :=
    fun U hU => by rw [Function.update_of_ne (ne_of_mem_erase hU)]
  rw [prod_congr rfl he, Function.update_self, gauss_apply_real hp]
  have hj : ∀ j, (gauss (σ j * ρ) 0 (y j - held (Function.update s C z) (G j))).toReal =
      rho (σ j * ρ) ((bare s y G C j : ℝ) - if Disjoint C.1 (G j) then (z : ℝ) else 0) * (theta (σ j * ρ) 0)⁻¹ := by
    intro j
    rw [gauss_apply_real (hn j), sub_zero, noise_at, div_eq_mul_inv]
  rw [prod_congr rfl fun j _ => hj j, prod_mul_distrib, sub_zero, hc]
  ring

/-- The weight of `e` is a Gaussian in `e` of the stated precision around the stated centre, times a factor free of
`e`. -/
lemma weight_eq {γ ρ : ℝ} {σ : ι → ℝ} (hw : GroupWidths γ ρ σ) (G : ι → Finset (Fin N))
    (s : PieceSet N T → ℤ) (y : ι → ℤ) (C : PieceSet N T) :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ,
      rho (√γ * ρ) e * ∏ j, rho (σ j * ρ) ((bare s y G C j : ℝ) - if Disjoint C.1 (G j) then e else 0) =
        K * rho (1 / √(groupPrecision γ ρ σ G C)) (e - groupCentre γ σ G s y C) := by
  have hγ := hw.piece
  have hρ := hw.width
  set b : ι → ℝ := fun j => (bare s y G C j : ℝ) with hb
  set M := missing G C
  set I := info σ G C with hIdef
  set A := 1 / γ + I with hAdef
  have hI : 0 ≤ I := sum_nonneg fun j _ => inv_nonneg.2 (sq_nonneg _)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hA : 0 < A := by have := one_div_pos.2 hγ; linarith
  have hw2 : (1 / √(groupPrecision γ ρ σ G C)) ^ 2 = ρ ^ 2 / A := by
    unfold groupPrecision
    rw [div_pow, one_pow, Real.sq_sqrt (div_pos hA hρ2).le]
    field_simp
  set B := ∑ j ∈ M, b j / σ j ^ 2
  set Q := ∑ j ∈ M, b j ^ 2 / σ j ^ 2
  set m := groupCentre γ σ G s y C
  have hm : m = B / A := rfl
  set R := ∏ j ∈ univ.filter (fun j => ¬ Disjoint C.1 (G j)), rho (σ j * ρ) (b j)
  have hR : 0 < R := prod_pos fun j _ => rho_pos _ _
  set κ := (B ^ 2 / A - Q) / (2 * ρ ^ 2)
  refine ⟨Real.exp κ * R, mul_pos (Real.exp_pos _) hR, fun e => ?_⟩
  rw [← prod_filter_mul_prod_filter_not univ (fun j => Disjoint C.1 (G j))]
  have h1 : ∏ j ∈ univ.filter (fun j => Disjoint C.1 (G j)), rho (σ j * ρ) (b j - if Disjoint C.1 (G j) then e else 0) =
      ∏ j ∈ M, rho (σ j * ρ) (b j - e) :=
    prod_congr rfl fun j hj => by rw [if_pos (mem_filter.1 hj).2]
  have h2 : ∏ j ∈ univ.filter (fun j => ¬ Disjoint C.1 (G j)), rho (σ j * ρ) (b j - if Disjoint C.1 (G j) then e else 0)
      = R :=
    prod_congr rfl fun j hj => by rw [if_neg (mem_filter.1 hj).2, sub_zero]
  rw [h1, h2]
  unfold rho
  rw [← Real.exp_sum]
  have hterm : ∀ j ∈ M, -(b j - e) ^ 2 / (2 * (σ j * ρ) ^ 2) =
      (-1 / (2 * ρ ^ 2)) * (b j ^ 2 / σ j ^ 2) + (e / ρ ^ 2) * (b j / σ j ^ 2) + (-e ^ 2 / (2 * ρ ^ 2)) * (σ j ^ 2)⁻¹ := by
    intro j _
    have := hw.noise j
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hexp : -e ^ 2 / (2 * (√γ * ρ) ^ 2) +
      ((-1 / (2 * ρ ^ 2)) * Q + (e / ρ ^ 2) * B + (-e ^ 2 / (2 * ρ ^ 2)) * I) =
      κ + -(e - m) ^ 2 / (2 * (ρ ^ 2 / A)) := by
    rw [mul_pow, Real.sq_sqrt hγ.le, hm]
    have hA' : A ≠ 0 := hA.ne'
    simp only [κ, hAdef] at hA' ⊢
    field_simp
    ring
  rw [hw2]
  calc Real.exp (-e ^ 2 / (2 * (√γ * ρ) ^ 2)) *
        (Real.exp ((-1 / (2 * ρ ^ 2)) * Q + (e / ρ ^ 2) * B + (-e ^ 2 / (2 * ρ ^ 2)) * I) * R)
      = Real.exp (-e ^ 2 / (2 * (√γ * ρ) ^ 2) +
          ((-1 / (2 * ρ ^ 2)) * Q + (e / ρ ^ 2) * B + (-e ^ 2 / (2 * ρ ^ 2)) * I)) * R := by
        rw [← mul_assoc, ← Real.exp_add]
    _ = _ := by rw [hexp, Real.exp_add]; ring

/-- Part 2 of `GroupPosterior`: Bayes' rule gives the discrete Gaussian. -/
lemma posterior_eq {γ ρ : ℝ} {σ : ι → ℝ} (hw : GroupWidths γ ρ σ) (G : ι → Finset (Fin N))
    (s : PieceSet N T → ℤ) (y : ι → ℤ) (C : PieceSet N T) (x : ℤ) :
    posterior γ ρ σ G s y C x =
      (gauss (1 / √(groupPrecision γ ρ σ G C)) (groupCentre γ σ G s y C) x).toReal := by
  obtain ⟨c, hc, hd⟩ := draw_real hw G s y C
  obtain ⟨K, hK, hk⟩ := weight_eq hw G s y C
  have hA : 0 < groupPrecision γ ρ σ G C := by
    unfold groupPrecision
    have : 0 ≤ info σ G C := sum_nonneg fun j _ => inv_nonneg.2 (sq_nonneg _)
    have := one_div_pos.2 hw.piece
    have : 0 < ρ ^ 2 := by have := hw.width; positivity
    exact div_pos (by linarith) this
  have hs : 1 / √(groupPrecision γ ρ σ G C) ≠ 0 := (one_div_pos.2 (Real.sqrt_pos.2 hA)).ne'
  set w := 1 / √(groupPrecision γ ρ σ G C)
  set m := groupCentre γ σ G s y C
  have hz : ∀ z : ℤ, (draw γ ρ σ G (Function.update s C z, y)).toReal = c * K * rho w ((z : ℝ) - m) := by
    intro z
    rw [hd, hk]
    ring
  unfold posterior
  rw [mass_point, mass_given, ENNReal.tsum_toReal_eq fun z => PMF.apply_ne_top _ _, hz]
  simp_rw [hz]
  rw [tsum_mul_left, gauss_apply_real hs]
  unfold theta
  have : 0 < c * K := mul_pos hc hK
  field_simp

/-- What the draws that miss `C` add, bounded class by class. -/
lemma info_le {σ : ι → ℝ} (G : ι → Finset (Fin N)) {K : Type} [Fintype K] [DecidableEq K] (cls : ι → K)
    (w : K → ℝ) (hw0 : ∀ c, w c ≠ 0) (hσ : ∀ j, w (cls j) ^ 2 ≤ σ j ^ 2) (C : PieceSet N T) :
    info σ G C ≤ ∑ c, (largestCountOf N T G cls c : ℝ) / w c ^ 2 := by
  unfold info
  calc ∑ j ∈ missing G C, (σ j ^ 2)⁻¹
      ≤ ∑ j ∈ missing G C, (w (cls j) ^ 2)⁻¹ :=
        sum_le_sum fun j _ => inv_anti₀ (by have := hw0 (cls j); positivity) (hσ j)
    _ = ∑ c, ∑ j ∈ (missing G C).filter (cls · = c), (w (cls j) ^ 2)⁻¹ := (sum_fiberwise _ _ _).symm
    _ = ∑ c, (((missing G C).filter (cls · = c)).card : ℝ) / w c ^ 2 := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ c, (largestCountOf N T G cls c : ℝ) / w c ^ 2 := by
        refine sum_le_sum fun c _ => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast Finset.le_sup (f := fun C : PieceSet N T => ((missing G C).filter (cls · = c)).card)
          (mem_univ C)

/-- Part 3 of `GroupPosterior`. -/
lemma precision_le {γ ρ : ℝ} {σ : ι → ℝ} (hw : GroupWidths γ ρ σ) (G : ι → Finset (Fin N)) {K : Type} [Fintype K]
    [DecidableEq K] (cls : ι → K) (w : K → ℝ) (hw0 : ∀ c, w c ≠ 0) (hσ : ∀ j, w (cls j) ^ 2 ≤ σ j ^ 2)
    (h : 1 / γ + ∑ c, (largestCountOf N T G cls c : ℝ) / w c ^ 2 ≤ 1) (C : PieceSet N T) :
    groupPrecision γ ρ σ G C ≤ 1 / ρ ^ 2 := by
  unfold groupPrecision
  have hρ2 : 0 < ρ ^ 2 := by have := hw.width; positivity
  have hI := info_le G cls w hw0 hσ C
  exact div_le_div_of_nonneg_right (by linarith) hρ2.le

/-- With one class, `N_c` is `N_G`. -/
lemma largestCountOf_unit (G : ι → Finset (Fin N)) :
    largestCountOf N T G (fun _ => ()) () = largestCount N T G := by
  unfold largestCountOf largestCount nStar
  simp only [filter_true_of_mem (fun _ _ => trivial)]

/-- Part 4 of `GroupPosterior`, as part 3 with one class. -/
lemma precision_le_one_width {γ ρ : ℝ} {σ : ι → ℝ} (hw : GroupWidths γ ρ σ) (G : ι → Finset (Fin N)) {σ₀ : ℝ}
    (h0 : σ₀ ≠ 0) (hσ : ∀ j, σ₀ ^ 2 ≤ σ j ^ 2) (h : 1 / γ + largestCount N T G / σ₀ ^ 2 ≤ 1) (C : PieceSet N T) :
    groupPrecision γ ρ σ G C ≤ 1 / ρ ^ 2 := by
  refine precision_le hw G (fun _ => ()) (fun _ => σ₀) (fun _ => h0) hσ ?_ C
  rwa [Fintype.sum_unique, show (default : Unit) = () from rfl, largestCountOf_unit]

theorem groupPosterior : GroupPosterior := fun _ _ _ _ G =>
  ⟨bare_eq, fun _ _ _ hw => ⟨fun s y C x => posterior_eq hw G s y C x,
    fun _ _ _ cls w hw0 hσ h C => precision_le hw G cls w hw0 hσ h C,
    fun _ h0 hσ h C => precision_le_one_width hw G h0 hσ h C⟩⟩

end RimeWider.Proof
