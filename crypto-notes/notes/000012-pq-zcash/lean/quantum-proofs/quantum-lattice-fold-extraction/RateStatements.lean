import LatticeFold.Rate
/-! The statements on mass, rates and freshness tests. P_y is a projector on the cell y, given by a matrix m
whose rows sum to 1, such as the uniform state of a sub-register. The whole cell gives avg univ. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- The mass bound. -/
theorem mass_lemma (j y) {m : Matrix 𝕊.Val 𝕊.Val ℂ} (hm : Proj (cell y m : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)) (rows : ∀ v, ∑ v', m v v' = 1)
    {u : 𝔯.S0} (hu : 𝔯.accAt j y u = u) :
    ‖⟪u, 𝔯.𝒜.φ⟫_ℂ‖ ^ 2 ≤ 4 * (𝔯.𝒜.q + 1) * ev (𝔯.rate j y m) u * 𝔯.mass y := 𝔯.mass_bound j y hm rows hu

/-- The masses add up to exactly q + R. -/
theorem mass_total : ∑ y, 𝔯.mass y = 𝔯.𝒜.q + (𝕊.r + 1) := by
  rw [sum_congr rfl fun y _ => mass.eq_1 𝔯 y, sum_add_distrib, sum_comm]
  refine congrArg₂ _ ((sum_congr rfl (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (by simp)) ?_
  · simp only [fr_norm (𝔯.rest_uni t)]
    rw [← (pj_orth fun _ _ _ a b => a.symm.trans b).norm_sum, pj_sum _ fun _ _ _ _ _ a b => a.symm.trans b,
      pj_true fun b => ⟨_, mem_univ _, rfl⟩]
    exact (𝔯.rest_uni t).adj.norm _ |>.trans 𝔯.𝒜.φ_norm
  · simp only [pj_norm]
    rw [sum_comm, show (𝕊.r + 1 : ℝ) = (𝕊.r + 1) * ‖𝔯.𝒜.φ‖ ^ 2 by rw [𝔯.𝒜.φ_norm, mul_one], reg_norm, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, show univ.filter _ = univ.image fun j => pt j (𝔯.out b.1).1 by ext; simp,
      card_image_of_injective _ (f := fun j => pt j (𝔯.out b.1).1) fun _ _ e => congrArg Prod.fst e]
    simp

theorem rate_positive (j y) {m : Matrix 𝕊.Val 𝕊.Val ℂ} (hm : Proj (cell y m : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)) : Pos (𝔯.rate j y m) := by
  rw [rate, show ((𝔯.𝒜.q + 1 : ℂ))⁻¹ = (((𝔯.𝒜.q + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  exact ((Pos.sum _ fun i _ => (fr_proj (𝔯.rest_uni _) hm).pos).smul (by positivity)).sandwich (𝔯.accAt_proj j y).sym

/-- The inverse moment. el are the eigenvalues of Λ_y and co the weights of Π_y φ on its eigenvectors. The second part,
at τ = 0, says that the eigenvalue 0 has no weight. -/
theorem inverse_moment (m : 𝕊.Pt → Matrix 𝕊.Val 𝕊.Val ℂ) (hm : ∀ y, Proj (cell y (m y) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0))
    (rows : ∀ y v, ∑ v', m y v v' = 1) :
    ∑ j, ∑ y, ∑ n, co (𝔯.rate_positive j y (hm y)).sym (𝔯.accAt j y 𝔯.𝒜.φ) n / el (𝔯.rate_positive j y (hm y)).sym n ≤ 𝔯.a ∧
    ∀ τ, 0 ≤ τ → ∑ j, ∑ y, ∑ n, (if el (𝔯.rate_positive j y (hm y)).sym n ≤ τ then 1 else 0)
      * co (𝔯.rate_positive j y (hm y)).sym (𝔯.accAt j y 𝔯.𝒜.φ) n ≤ 𝔯.a * τ := by
  have c : ∀ j y, 𝔯.accAt j y * 𝔯.rate j y (m y) = 𝔯.rate j y (m y) * 𝔯.accAt j y := fun j y => by
    rw [rate, ← mul_assoc, ← mul_assoc, (𝔯.accAt_proj j y).idem, mul_assoc _ (𝔯.accAt j y), (𝔯.accAt_proj j y).idem]
  have n : ∀ y, 0 ≤ 4 * (𝔯.𝒜.q + 1) * 𝔯.mass y := fun y => by have := 𝔯.mass_nn y; positivity
  have k : ∀ j y u, 𝔯.accAt j y u = u → ‖⟪u, 𝔯.𝒜.φ⟫_ℂ‖ ^ 2 ≤ 4 * (𝔯.𝒜.q + 1) * 𝔯.mass y * ev (𝔯.rate j y (m y)) u :=
    fun j y u hu => (𝔯.mass_bound j y (hm y) (rows y) hu).trans_eq (by ring)
  refine ⟨𝔯.points_sum (by positivity) (fun j y => inverse_core (𝔯.rate_positive j y (hm y)) (𝔯.accAt_proj j y) (c j y)
      (n y) (k j y)) fun j y e => ?_,
    fun τ t => le_of_le_of_eq (𝔯.points_sum (c := 4 * (𝔯.𝒜.q + 1) * τ) (by positivity) (fun j y =>
      (below_core (𝔯.rate_positive j y (hm y)) (𝔯.accAt_proj j y) (c j y) (n y) (k j y) t).trans_eq (by ring))
      fun j y e => ?_) (by rw [a]; ring)⟩ <;> simp [𝔯.accAt_zero e, co]

/-- Commutation and sparse sets: Λ_y is diagonal in the other cells, and Z Λ_y Z ≤ ϵ. -/
theorem rate_lemma (j y) : (∀ m y' v, y' ≠ y → cv y' v * 𝔯.rate j y m = 𝔯.rate j y m * cv y' v) ∧
    ∀ (Z : Finset 𝕊.Val) (e : ℝ), (Z.card : ℝ) ≤ e * Fintype.card 𝕊.Val →
      pj (fun b : 𝔯.Bs => b.2 y ∈ Z) * 𝔯.rate j y (avg univ) * pj (fun b : 𝔯.Bs => b.2 y ∈ Z) ≼ (e : ℂ) • 1 :=
  ⟨fun m y' v n => 𝔯.rate_tab j y m (fun g => g y' = v) fun g w => by rw [Function.update_of_ne n],
    fun Z e h x => by rw [ev_sandwich (pj_proj _).sym, ev_smul, ev_one]; exact 𝔯.rate_sparse j y Z h x⟩

/-- The freshness tests. (a) The circuit stale j is an effect, equal to Σ_y (Π_y − 𝖺(Λ_y)), and its L = 2·pairs + 1
runs are at most κ. (b) The accepting state seldom fails. (c) The test commutes with every measurement that depends on
y_j and on the other cells. (d) Sparse sets. -/
theorem freshness (h : 𝔯.Sane) :
    (∀ j, Pos (𝔯.stale j) ∧ 𝔯.stale j ≼ 1 ∧ ∃ T : 𝕊.Pt → 𝔯.S0 →ₗ[ℂ] 𝔯.S0,
      (∀ y, IsFn (𝔯.rate j.castSucc y (avg univ)) (fun x => (ampFn 𝔯.τ0 𝔯.β0 x : ℂ)) (T y)) ∧
        𝔯.stale j = ∑ y, (𝔯.accAt j.castSucc y - T y)) ∧
    (2 * (angles 𝔯.τ0 𝔯.β0).length + 1 : ℝ) ≤ kappa 𝔯.τ0 𝔯.β0 ∧
    ∑ j, ev (𝔯.stale j) (pj 𝔯.good 𝔯.𝒜.φ) ≤ 𝔯.a * 𝔯.τ0 + 𝕊.r * 𝔯.β0 ∧
    (∀ j (p : 𝕊.Pt → (𝕊.Pt → 𝕊.Val) → Prop), (∀ y g v, p y (Function.update g y v) ↔ p y g) →
      Commute (𝔯.stale j) (pj fun b => p (pt j.castSucc (𝔯.out b.1).1) b.2)) ∧
    ∀ (j : Fin 𝕊.r) y u, 𝔯.accAt j.castSucc y u = u → ∀ (Z : Finset 𝕊.Val) (e : ℝ), (Z.card : ℝ) ≤ e * Fintype.card 𝕊.Val →
      ‖pj (fun b : 𝔯.Bs => b.2 y ∈ Z) u‖ ^ 2 ≤ 2 * ev (𝔯.stale j) u + 2 * kappa 𝔯.τ0 𝔯.β0 ^ 2 * e * ‖u‖ ^ 2 := by
  refine ⟨fun j => ⟨stale_pos h j, stale_le h j, _, lift_fn h j, stale_split j⟩, ?_, le_of_eq_of_le (sum_congr rfl fun j _ => ?_)
    (stale_sum h), stale_comm h, fun j y u hu Z e => stale_sparse h j y hu Z⟩
  · rw [(amp_spec h.τ0 h.β0 h.β0').1]; exact pairs_le h.τ0 h.β0 h.β0'
  · have e := congrArg LinearMap.adjoint (stale_good (𝔯 := 𝔯) j)
    rw [adj_mul, sym_adj (stale_pos h j).sym, sym_adj (pj_proj _).sym] at e
    rw [← ev_sandwich (pj_proj _).sym, e, stale_good]

/-- A prover with no query, accepted at y exactly when the cell lies in Z: the accepting state has the density of Z as
its weight, and is an eigenvector of the rate with that eigenvalue. So the bound on sparse sets is attained. -/
theorem no_query (q0 : 𝔯.𝒜.q = 0) (j y) (Z : Finset 𝕊.Val) (h : ∀ b, 𝔯.good b ∧ pt j (𝔯.out b.1).1 = y ↔ b.2 y ∈ Z) :
    ‖𝔯.accAt j y 𝔯.𝒜.φ‖ ^ 2 = Z.card / Fintype.card 𝕊.Val ∧
      𝔯.rate j y (avg univ) (𝔯.accAt j y 𝔯.𝒜.φ) = ((Z.card / Fintype.card 𝕊.Val : ℝ) : ℂ) • 𝔯.accAt j y 𝔯.𝒜.φ := by
  have P : Proj (cell y (avg univ) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0) := avg_proj y univ_nonempty
  have r1 : ∀ i, 𝔯.rest i = 1 := fun i => by simp [rest, At, q0, run]
  have f : cell y (avg univ) 𝔯.𝒜.φ = 𝔯.𝒜.φ := by
    rw [show 𝔯.𝒜.φ = 𝔯.rest 0 (𝔯.𝒜.U 0 𝔯.𝒜.init) from rfl, r1, Module.End.one_apply, ← Module.End.mul_apply,
      show cell y (avg univ) * 𝔯.𝒜.U 0 = 𝔯.𝒜.U 0 * cell y (avg univ) from cell_ctrl _ _ _, Module.End.mul_apply,
      𝔯.𝒜.init_unif]
  have d : cell y (avg univ) (𝔯.accAt j y 𝔯.𝒜.φ) = ((Z.card / Fintype.card 𝕊.Val : ℝ) : ℂ) • 𝔯.𝒜.φ := by
    conv_lhs => rw [← f]
    rw [accAt, pj_congr h, pj_cell, ← Module.End.mul_apply, ← Module.End.mul_apply, cell_mul, cell_mul, avg_diag, cell_smul,
      LinearMap.smul_apply, f]
    simp
  constructor
  · rw [← (𝔯.accAt_proj j y).ev_eq, ev]
    nth_rw 1 [← f]
    rw [P.sym, d, re_smul_right, nsq, 𝔯.𝒜.φ_norm, mul_one]
  · have : ((𝔯.𝒜.q + 1 : ℂ))⁻¹ • ∑ i : Fin (𝔯.𝒜.q + 1), fr (𝔯.rest i) (cell y (avg univ) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)
        = cell y (avg univ) := by
      simp only [r1, fr, adj_one, one_mul, mul_one, sum_const, card_univ, Fintype.card_fin, q0]; simp
    rw [rate, this, Module.End.mul_apply, Module.End.mul_apply, (𝔯.accAt_proj j y).ap, d, map_smul]
end Run
end LatticeFold
