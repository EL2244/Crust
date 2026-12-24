import LatticeFold.FoldModel
import LatticeFold.RateCore
/-! Mass, rates and the freshness tests. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- a = 4(q + 1)(q + R). -/
def a : ℝ := 4 * (𝔯.𝒜.q + 1) * (𝔯.𝒜.q + (𝕊.r + 1))
/-- ln(2/√β)/√τ + 2. -/
def _root_.LatticeFold.kappa (τ β : ℝ) : ℝ := Real.log (2 / √β) / √τ + 2
/-- The thresholds are positive and the errors lie in (0, 1). -/
structure Sane : Prop where
  (τ0 : 0 < 𝔯.τ0) (β0 : 0 < 𝔯.β0) (β0' : 𝔯.β0 < 1) (τ1 : 0 < 𝔯.τ1) (β1 : 0 < 𝔯.β1) (β1' : 𝔯.β1 < 1)
/-- The mass of the point y. -/
def mass (y : 𝕊.Pt) : ℝ := ∑ i ∈ range 𝔯.𝒜.q, ‖fr (𝔯.rest i) (pj fun b => 𝔯.𝒜.addr i b.1 = y) 𝔯.𝒜.φ‖ ^ 2
  + ‖pj (fun b : 𝔯.Bs => ∃ j, pt j (𝔯.out b.1).1 = y) 𝔯.𝒜.φ‖ ^ 2
/-- Λ_y, where m is the projector P_y as a matrix on the cell. -/
def rate (j : Fin (𝕊.r + 1)) (y : 𝕊.Pt) (m : Matrix 𝕊.Val 𝕊.Val ℂ) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0 :=
  𝔯.accAt j y * (((𝔯.𝒜.q + 1 : ℂ))⁻¹ • ∑ i : Fin (𝔯.𝒜.q + 1), fr (𝔯.rest i) (cell y m)) * 𝔯.accAt j y

theorem mass_nn (y) : 0 ≤ 𝔯.mass y := by unfold mass; positivity
theorem rest_uni (i : ℕ) : Uni (𝔯.rest i) := run_uni 𝔯.𝒜.uniU 𝔯.𝒜.uniO _ _
theorem rest_tab (i : ℕ) (p : (𝕊.Pt → 𝕊.Val) → Prop) :
    pj (fun b : 𝔯.Bs => p b.2) * 𝔯.rest i = 𝔯.rest i * pj (fun b : 𝔯.Bs => p b.2) :=
  run_comm (fun _ => pj_ctrl p _) (fun _ => pj_ctrl p _) _ _
theorem mass_sum : ∑ y, 𝔯.mass y ≤ 𝔯.𝒜.q + (𝕊.r + 1) := by
  rw [sum_congr rfl fun y _ => mass.eq_1 𝔯 y, sum_add_distrib, sum_comm]
  refine add_le_add ((sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (by simp)) ?_
  · simp only [fr_norm (𝔯.rest_uni t)]
    exact ((pj_orth fun _ _ _ a b => a.symm.trans b).sum_le _ _).trans_eq ((𝔯.rest_uni t).adj.norm _ |>.trans 𝔯.𝒜.φ_norm)
  · refine (pj_count (c := 𝕊.r + 1) _ (fun b => ?_) _).trans_eq (by rw [𝔯.𝒜.φ_norm, mul_one])
    have := (card_le_card (s := univ.filter fun y => ∃ j, pt j (𝔯.out b.1).1 = y)
      (t := univ.image fun j => pt j (𝔯.out b.1).1) fun y h => by simpa using h).trans card_image_le
    rw [card_univ, Fintype.card_fin] at this
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this
    convert this
theorem accAt_proj (j y) : Proj (𝔯.accAt j y) := pj_proj _
theorem rate_ev (j y) {m : Matrix 𝕊.Val 𝕊.Val ℂ} (hm : Proj (cell y m : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)) (u : 𝔯.S0) :
    (𝔯.𝒜.q + 1) * ev (𝔯.rate j y m) u = ∑ t ∈ range (𝔯.𝒜.q + 1), ‖fr (𝔯.rest t) (cell y m) (𝔯.accAt j y u)‖ ^ 2 := by
  rw [rate, ev_sandwich (𝔯.accAt_proj j y).sym, show ((𝔯.𝒜.q + 1 : ℂ))⁻¹ = (((𝔯.𝒜.q + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ev_smul, ev_sum, mul_inv_cancel_left₀ (by positivity),
    ← Fin.sum_univ_eq_sum_range fun t => ‖fr (𝔯.rest t) (cell y m) (𝔯.accAt j y u)‖ ^ 2]
  exact sum_congr rfl fun i _ => (fr_proj (𝔯.rest_uni i) hm).ev_eq _
theorem mass_bound (j y) {m : Matrix 𝕊.Val 𝕊.Val ℂ} (hm : Proj (cell y m : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)) (rows : ∀ v, ∑ v', m v v' = 1)
    {u : 𝔯.S0} (hu : 𝔯.accAt j y u = u) :
    ‖⟪u, 𝔯.𝒜.φ⟫_ℂ‖ ^ 2 ≤ 4 * (𝔯.𝒜.q + 1) * ev (𝔯.rate j y m) u * 𝔯.mass y := by
  rw [mul_assoc 4, 𝔯.rate_ev j y hm, hu]
  refine mass_core (U := 𝔯.𝒜.U) (O := 𝔯.𝒜.O) 𝔯.𝒜.uniU 𝔯.𝒜.uniO 𝔯.𝒜.q (fun t => pj fun b => 𝔯.𝒜.addr t b.1 = y) hm
    (pj_proj fun b : 𝔯.Bs => ∃ j, pt j (𝔯.out b.1).1 = y) (fun t => cell_ctrl _ _ _) (fun t => 𝔯.𝒜.query_cell t _ _)
    (pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl) ?_ ?_
  · ext b
    rw [cell_ap]
    simp only [fun v => 𝔯.𝒜.unif b.1 (Function.update b.2 y v) b.2, ← sum_mul, rows, one_mul]
  · rw [← hu, accAt, ← Module.End.mul_apply, pj_mul_of' fun b h => ⟨j, h.2⟩]

theorem avg_rows (v : 𝕊.Val) : ∑ v', avg univ v v' = 1 := by simp [avg_ap]
theorem flatAt_proj (y) : Proj (𝔯.flatAt y) := blk_proj fun i => fr_proj (𝔯.rest_uni i) (avg_proj y univ_nonempty)
theorem idx_conj (X : Fin (𝔯.𝒜.q + 1) → 𝔯.S0 →ₗ[ℂ] 𝔯.S0) :
    𝔯.idx† ∘ₗ blk X ∘ₗ 𝔯.idx = ((𝔯.𝒜.q + 1 : ℂ))⁻¹ • ∑ i, X i := by
  have s : (((√(𝔯.𝒜.q + 1))⁻¹ : ℝ) : ℂ) * (((√(𝔯.𝒜.q + 1))⁻¹ : ℝ) : ℂ) = ((𝔯.𝒜.q + 1 : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [idx, adj_col, blk_col, row_col, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sym_adj (sym_rsmul sym_one _), ← s]
  ext1 x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_smul]
theorem idx_iso : 𝔯.idx† ∘ₗ 𝔯.idx = 1 := by
  have := 𝔯.idx_conj fun _ => 1
  rw [blk_one, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_succ,
    inv_mul_cancel₀ (Nat.cast_add_one_ne_zero _), one_smul] at this
  exact this
theorem rate_eq (j y) : 𝔯.rate j y (avg univ) = 𝔯.accAt j y * (𝔯.idx† ∘ₗ 𝔯.flatAt y ∘ₗ 𝔯.idx) * 𝔯.accAt j y := by
  rw [flatAt, idx_conj, rate]
/-- The amplified run of the test at the point y. -/
def lift (j : Fin 𝕊.r) (y : 𝕊.Pt) := lifted 𝔯.τ0 𝔯.β0 𝔯.idx (𝔯.accAt j.castSucc y) (𝔯.flatAt y)
theorem stale_eq (j) : 𝔯.stale j = ∑ y, (𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y := rfl
theorem accAt_orth (j) : Orth (𝔯.accAt j) := pj_orth fun _ _ _ a b => a.2.symm.trans b.2
theorem rate_tab (j y) (m : Matrix 𝕊.Val 𝕊.Val ℂ) (p : (𝕊.Pt → 𝕊.Val) → Prop) (hp : ∀ g v, p (Function.update g y v) ↔ p g) :
    pj (fun b : 𝔯.Bs => p b.2) * 𝔯.rate j y m = 𝔯.rate j y m * pj (fun b : 𝔯.Bs => p b.2) :=
  have a : Commute (pj fun b : 𝔯.Bs => p b.2) (𝔯.accAt j y) := pj_comm _ _
  ((a.mul_right (Commute.smul_right (Commute.sum_right _ _ _ fun (i : Fin _) _ =>
    fr_comm (𝔯.rest_uni i) (𝔯.rest_tab i p) (pj_cell_comm _ _ _ fun _ g v => hp g v)) _)).mul_right a).eq
theorem rate_sparse (j y) (Z : Finset 𝕊.Val) {e : ℝ} (hZ : (Z.card : ℝ) ≤ e * Fintype.card 𝕊.Val) (x : 𝔯.S0) :
    ev (𝔯.rate j y (avg univ)) (pj (fun b : 𝔯.Bs => b.2 y ∈ Z) x) ≤ e * ‖x‖ ^ 2 := by
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hZ) (Nat.cast_pos.2 Fintype.card_pos)
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 𝔯.𝒜.q + 1 by positivity)
  rw [𝔯.rate_ev j y (avg_proj y univ_nonempty)]
  refine (sum_le_sum (g := fun _ => e * ‖x‖ ^ 2) fun t _ => ?_).trans_eq (by simp)
  have c := comm_adj (pj_proj _).sym (𝔯.rest_tab t fun g => g y ∈ Z)
  rw [fr_norm (𝔯.rest_uni t), accAt, ← Module.End.mul_apply (pj _) (pj _), pj_comm, Module.End.mul_apply,
    ← Module.End.mul_apply _ (pj _), ← c, Module.End.mul_apply]
  refine (swap_bound (pj_proj _) (avg_proj y univ_nonempty) e0 (dens_bound y univ_nonempty Z (by simpa using hZ)) _).trans ?_
  rw [(𝔯.rest_uni t).adj.norm]
  exact mul_le_mul_of_nonneg_left ((pj_proj _).le x) e0
theorem points_sum {f : Fin (𝕊.r + 1) → 𝕊.Pt → ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ j y, f j y ≤ c * 𝔯.mass y)
    (z : ∀ j y, y.1 ≠ j → f j y = 0) : ∑ j, ∑ y, f j y ≤ c * (𝔯.𝒜.q + (𝕊.r + 1)) := by
  rw [sum_comm]
  refine (sum_le_sum fun y _ => ?_).trans ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left 𝔯.mass_sum c0))
  rw [sum_eq_single y.1 (fun j _ n => z j y n.symm) (by simp)]; exact h _ _
theorem accAt_zero {j y} (h : y.1 ≠ j) : 𝔯.accAt j y = 0 := pj_false fun _ k => h (k.2 ▸ rfl)
theorem lemma_one (j y) (u : 𝔯.S0) (hu : 𝔯.accAt j y u = u) :
    ‖⟪u, 𝔯.𝒜.φ⟫_ℂ‖ ^ 2 ≤ 4 * (𝔯.𝒜.q + 1) * 𝔯.mass y * ev (𝔯.rate j y (avg univ)) u :=
  (𝔯.mass_bound j y (avg_proj y univ_nonempty) avg_rows hu).trans_eq (by ring)

variable {𝔯}
theorem stale_pos (h : 𝔯.Sane) (j) : Pos (𝔯.stale j) := Pos.sum _ fun y _ => (𝔯.flatAt_proj y).compl.pos.conj _
theorem stale_le (h : 𝔯.Sane) (j) : 𝔯.stale j ≼ 1 := fun x => by
  rw [stale_eq, ev_sum, ev_one]
  exact (sum_le_sum fun y _ => fail_ev 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y) x).trans ((𝔯.accAt_orth _).sum_le _ x)
theorem parts_le {ι : Type} [Fintype ι] {p : ι → 𝔯.Bs → Prop} (d : ∀ i j b, p i b → p j b → i = j)
    (s : ∀ i b, p i b → 𝔯.good b) (x : 𝔯.S0) : ∑ i, ‖pj (p i) x‖ ^ 2 ≤ ‖pj 𝔯.good x‖ ^ 2 :=
  le_of_eq_of_le (sum_congr rfl fun i _ => by rw [← Module.End.mul_apply, pj_mul_of (s i)])
    ((pj_orth d).sum_le univ (pj 𝔯.good x))
theorem stale_weight (h : 𝔯.Sane) :
    ∑ j, ev (𝔯.stale j) 𝔯.𝒜.φ ≤ 𝔯.a * 𝔯.τ0 + 𝕊.r * (𝔯.β0 * ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2) := by
  have t0 := h.τ0
  have k : ∀ j : Fin 𝕊.r, ev (𝔯.stale j) 𝔯.𝒜.φ
      ≤ ∑ y : 𝕊.Pt, (if y.1 = j.castSucc then 4 * (𝔯.𝒜.q + 1) * 𝔯.τ0 * 𝔯.mass y else 0)
        + 𝔯.β0 * ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2 := fun j => by
    rw [stale_eq, ev_sum]
    refine (sum_le_sum (g := fun y => (if y.1 = j.castSucc then 4 * (𝔯.𝒜.q + 1) * 𝔯.τ0 * 𝔯.mass y else 0)
      + 𝔯.β0 * ‖𝔯.accAt j.castSucc y 𝔯.𝒜.φ‖ ^ 2) fun y _ => ?_).trans ?_
    · split_ifs with e
      · have := 𝔯.mass_nn y
        refine (fail_small 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y) h.τ0 h.β0 h.β0'
          (C := 4 * (𝔯.𝒜.q + 1) * 𝔯.mass y) (by positivity) fun u hu => ?_).trans_eq (by ring)
        rw [← rate_eq]; exact 𝔯.lemma_one _ y u hu
      · refine (fail_ev 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y) _).trans_eq ?_
        simp [𝔯.accAt_zero e]
    · rw [sum_add_distrib, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (parts_le (fun _ _ _ a b => a.2.symm.trans b.2) (fun _ _ a => a.1) _) h.β0.le)
  refine (sum_le_sum fun j _ => k j).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  have nn : ∀ j y, 0 ≤ if y.1 = j then 4 * (𝔯.𝒜.q + 1) * 𝔯.τ0 * 𝔯.mass y else 0 := fun j y => by
    have := 𝔯.mass_nn y; split_ifs <;> positivity
  have := 𝔯.points_sum (f := fun j y => if y.1 = j then 4 * (𝔯.𝒜.q + 1) * 𝔯.τ0 * 𝔯.mass y else 0)
    (c := 4 * (𝔯.𝒜.q + 1) * 𝔯.τ0) (by positivity)
    (fun j y => by have := 𝔯.mass_nn y; split_ifs; exacts [le_rfl, by positivity]) fun j y n => if_neg n
  rw [Fin.sum_univ_castSucc] at this
  exact ((le_add_of_nonneg_right (sum_nonneg fun y _ => nn _ y)).trans this).trans_eq (by rw [a]; ring)
theorem good_le : ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2 ≤ 1 := ((pj_proj _).le _).trans_eq 𝔯.𝒜.φ_norm
theorem stale_sum (h : 𝔯.Sane) : ∑ j, ev (𝔯.stale j) 𝔯.𝒜.φ ≤ 𝔯.a * 𝔯.τ0 + 𝕊.r * 𝔯.β0 :=
  (stale_weight h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h.β0.le good_le) (Nat.cast_nonneg _)))
theorem lift_fn (h : 𝔯.Sane) (j y) : IsFn (𝔯.rate j.castSucc y (avg univ)) (fun x => (ampFn 𝔯.τ0 𝔯.β0 x : ℂ))
    ((𝔯.lift j y)† ∘ₗ 𝔯.flatAt y ∘ₗ 𝔯.lift j y) := by
  rw [rate_eq]; exact lifted_fn 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y) h.τ0 h.β0 h.β0'
theorem rate_pos (j y) : Pos (𝔯.rate j y (avg univ)) := by
  rw [rate_eq]; exact core_pos (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y)
theorem stale_split (j) : 𝔯.stale j = ∑ y, (𝔯.accAt j.castSucc y - (𝔯.lift j y)† ∘ₗ 𝔯.flatAt y ∘ₗ 𝔯.lift j y) :=
  sum_congr rfl fun y _ => lifted_split 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y)
theorem lift_acc (j y) : 𝔯.lift j y ∘ₗ 𝔯.accAt j.castSucc y = 𝔯.lift j y := lifted_abs (𝔯.accAt_proj _ y)
theorem stale_comm (h : 𝔯.Sane) (j) (p : 𝕊.Pt → (𝕊.Pt → 𝕊.Val) → Prop) (hp : ∀ y g v, p y (Function.update g y v) ↔ p y g) :
    𝔯.stale j * pj (fun b => p (pt j.castSucc (𝔯.out b.1).1) b.2)
      = pj (fun b => p (pt j.castSucc (𝔯.out b.1).1) b.2) * 𝔯.stale j := by
  rw [stale_eq, sum_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have s := (𝔯.flatAt_proj y).compl.pos.conj (𝔯.lift j y)
  have c : pj (fun b : 𝔯.Bs => p y b.2) * ((𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y)
      = ((𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y) * pj (fun b : 𝔯.Bs => p y b.2) := by
    rw [show (𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y = _ from
      lifted_split 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y)]
    exact Commute.sub_right (pj_comm _ _) (fn_comm (rate_pos _ y).sym (lift_fn h j y) (𝔯.rate_tab _ y _ (p y) (hp y)))
  have r : ((𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y) * 𝔯.accAt j.castSucc y
      = (𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y := by
    conv_rhs => rw [← lift_acc]
    conv_lhs => rw [← lift_acc]
    ext1 x; simp only [Module.End.mul_apply, LinearMap.comp_apply, (𝔯.accAt_proj _ y).ap]
  generalize (𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y = G at *
  have l : 𝔯.accAt j.castSucc y * G = G := by
    have := congrArg LinearMap.adjoint r
    rwa [adj_mul, sym_adj s.sym, sym_adj (𝔯.accAt_proj _ y).sym] at this
  have e : 𝔯.accAt j.castSucc y * pj (fun b => p (pt j.castSucc (𝔯.out b.1).1) b.2)
      = 𝔯.accAt j.castSucc y * pj (fun b : 𝔯.Bs => p y b.2) := by
    rw [accAt, pj_mul, pj_mul]
    exact pj_congr fun b => and_congr_right fun k => by rw [k.2]
  have e' : pj (fun b => p (pt j.castSucc (𝔯.out b.1).1) b.2) * 𝔯.accAt j.castSucc y
      = pj (fun b : 𝔯.Bs => p y b.2) * 𝔯.accAt j.castSucc y := (pj_comm _ _).trans (e.trans (pj_comm _ _))
  calc G * _ = G * 𝔯.accAt j.castSucc y * _ := by rw [r]
    _ = pj (fun b : 𝔯.Bs => p y b.2) * G := by rw [mul_assoc, e, ← mul_assoc, r, c]
    _ = _ := by rw [← l, ← mul_assoc, ← mul_assoc, e']
theorem stale_good (j) : 𝔯.stale j * pj 𝔯.good = 𝔯.stale j := by
  rw [stale_eq, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have e : 𝔯.accAt j.castSucc y * pj 𝔯.good = 𝔯.accAt j.castSucc y := pj_mul_of fun _ k => k.1
  ext1 x
  have : 𝔯.lift j y (pj 𝔯.good x) = 𝔯.lift j y x := by
    rw [← lift_acc, LinearMap.comp_apply, LinearMap.comp_apply, ← Module.End.mul_apply, e]
  simp only [Module.End.mul_apply, LinearMap.comp_apply, this]
theorem stale_sparse (h : 𝔯.Sane) (j y) {u : 𝔯.S0} (hu : 𝔯.accAt j.castSucc y u = u) (Z : Finset 𝕊.Val) {e : ℝ}
    (hZ : (Z.card : ℝ) ≤ e * Fintype.card 𝕊.Val) :
    ‖pj (fun b : 𝔯.Bs => b.2 y ∈ Z) u‖ ^ 2 ≤ 2 * ev (𝔯.stale j) u + 2 * kappa 𝔯.τ0 𝔯.β0 ^ 2 * e * ‖u‖ ^ 2 := by
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hZ) (Nat.cast_pos.2 Fintype.card_pos)
  refine (fail_sparse 𝔯.idx_iso (𝔯.accAt_proj _ y) (𝔯.flatAt_proj y) h.τ0 h.β0 h.β0' (pj_proj _) e0
    (fun x => by rw [← rate_eq]; exact 𝔯.rate_sparse _ y Z hZ x) hu).trans (add_le_add ?_ ?_)
  · rw [stale_eq, ev_sum]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun y => ev ((𝔯.lift j y)† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ 𝔯.lift j y) u)
      (fun y _ => ((𝔯.flatAt_proj y).compl.pos.conj _).nonneg u) (mem_univ y)) two_pos.le
  · rw [mul_assoc, mul_assoc, mul_assoc]
    gcongr
    exact pairs_le h.τ0 h.β0 h.β0'
end Run
end LatticeFold
