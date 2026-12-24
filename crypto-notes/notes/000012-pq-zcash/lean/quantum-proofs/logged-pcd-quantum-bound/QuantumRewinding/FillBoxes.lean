import QuantumRewinding.TestSearch
/-! Tools for the bound on Fill: boxes and the Rate step. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section amp
variable {ι : Type} [Fintype ι]
/-- K ⊗ 1. -/
def amp (K : E →ₗ[ℂ] F) : Reg ι E →ₗ[ℂ] Reg ι F where
  toFun ξ := WithLp.toLp 2 fun i => K (ξ i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
@[simp] theorem amp_ap (K : E →ₗ[ℂ] F) (ξ : Reg ι E) (i : ι) : amp K ξ i = K (ξ i) := rfl
theorem adj_amp (K : E →ₗ[ℂ] F) : (amp K : Reg ι E →ₗ[ℂ] _)† = amp K† := by
  symm; rw [eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, amp_ap, adjoint_inner_left]
theorem ev_amp (X : E →ₗ[ℂ] E) (ξ : Reg ι E) : ev (amp X) ξ = ∑ i, ev X (ξ i) := ev_blk (fun _ => X) ξ
theorem amp_sym {X : E →ₗ[ℂ] E} (h : X.IsSymmetric) : (amp X : Reg ι E →ₗ[ℂ] _).IsSymmetric :=
  blk_sym (X := fun _ => X) fun _ => h
theorem amp_orth {κ : Type} {V : κ → E →ₗ[ℂ] E} (h : Orth V) : Orth fun m => (amp (V m) : Reg ι E →ₗ[ℂ] _) :=
  ⟨fun m => blk_proj (X := fun _ => V m) fun _ => h.proj m, fun m m' ne => by
    ext x i; exact LinearMap.congr_fun (h.orth m m' ne) (x i)⟩
theorem amp_sum {κ : Type} (s : Finset κ) (V : κ → E →ₗ[ℂ] F) :
    ∑ m ∈ s, (amp (V m) : Reg ι E →ₗ[ℂ] _) = amp (∑ m ∈ s, V m) := by
  ext x i; simp [LinearMap.sum_apply]
/-- The component at i. -/
def cmp (i : ι) : Reg ι E →ₗ[ℂ] E where
  toFun ξ := ξ i
  map_add' x y := by simp
  map_smul' c x := by simp
end amp

section mv
variable {Pl O : Type} [Fintype Pl] [DecidableEq Pl] [Fintype O] [DecidableEq O]
/-- |a⟩⟨b| on the box at p. -/
def mv (p : Pl) (a b : O) : Reg (Pl → O) E →ₗ[ℂ] Reg (Pl → O) E where
  toFun ξ := WithLp.toLp 2 fun β => if β p = a then ξ (Function.update β p b) else 0
  map_add' x y := by ext β; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext β; simp only [PiLp.smul_apply]; split_ifs <;> simp
theorem mv_ap (p : Pl) (a b : O) (ξ : Reg (Pl → O) E) (β : Pl → O) :
    mv p a b ξ β = if β p = a then ξ (Function.update β p b) else 0 := rfl
theorem mv_mv (p : Pl) (a b c d : O) (ξ : Reg (Pl → O) E) :
    mv p a b (mv p c d ξ) = if b = c then mv p a d ξ else 0 := by
  ext β; by_cases h : b = c <;> simp [mv_ap, h]
theorem mv_comm {p p' : Pl} (ne : p ≠ p') (a b c d : O) :
    (mv p a b * mv p' c d : Reg (Pl → O) E →ₗ[ℂ] _) = mv p' c d * mv p a b := by
  ext ξ β
  simp only [Module.End.mul_apply, mv_ap, Function.update_of_ne ne, Function.update_of_ne ne.symm,
    Function.update_comm ne]
  split_ifs <;> rfl
theorem mv_amp (p : Pl) (a b : O) (K : E →ₗ[ℂ] F) (ξ : Reg (Pl → O) E) :
    mv p a b (amp K ξ) = amp K (mv p a b ξ) := by
  ext β; simp only [mv_ap, amp_ap]; split_ifs <;> simp
theorem mv_inner (p : Pl) (a b : O) (x y : Reg (Pl → O) E) : ⟪mv p a b x, y⟫_ℂ = ⟪x, mv p b a y⟫_ℂ := by
  let s : (Pl → O) → (Pl → O) := fun β => Function.update β p (Equiv.swap a b (β p))
  have hs : Function.Involutive s := fun β => by simp [s]
  simp only [PiLp.inner_apply, mv_ap]
  rw [← Equiv.sum_comp hs.toPerm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : β p = b
  · subst h; simp [s]
  · have : Equiv.swap a b (β p) ≠ a := fun e => h (by rw [Equiv.swap_apply_eq_iff] at e; simpa using e)
    simp [s, h, this]
theorem mv_norm (p : Pl) (a : O) (x : Reg (Pl → O) E) : ∑ b, ‖mv p a b x‖ ^ 2 = ‖x‖ ^ 2 := by
  have e : ∑ b, mv p b b x = x := by ext β; simp [mv_ap]
  simp only [← nsq, mv_inner, mv_mv, if_true]
  rw [← Complex.re_sum, ← inner_sum, e]
theorem mv_norm_self (p : Pl) (a : O) (x : Reg (Pl → O) E) :
    ‖mv p a a x‖ ^ 2 = ∑ β, if β p = a then ‖x β‖ ^ 2 else 0 := by
  rw [reg_norm]; refine Finset.sum_congr rfl fun β _ => ?_
  rw [mv_ap]; split_ifs with h
  · rw [← h, Function.update_eq_self]
  · simp
end mv

theorem Orth.norm_mix {κ : Type} [Fintype κ] {Θ : κ → E →ₗ[ℂ] E} (h : Orth Θ) (x : κ → E) :
    ‖∑ m, Θ m (x m)‖ ^ 2 = ∑ m, ‖Θ m (x m)‖ ^ 2 := by
  simp only [← nsq, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(h.proj m).sym, (h.proj m).sym, map_sum, Finset.sum_eq_single (f := fun j => Θ m (Θ j (x j))) m
    (fun j _ ne => LinearMap.congr_fun (h.orth m j ne.symm) _) (by simp)]
theorem Orth.absorb {κ : Type} [Fintype κ] {Θ : κ → E →ₗ[ℂ] E} (h : Orth Θ) (m : κ) :
    (∑ j, Θ j) * Θ m = Θ m := by
  classical
  simpa using h.mul_sum univ {m}

/-! ### The Rate step -/
abbrev Pr (E F : Type) := WithLp 2 (E × F)
def pr (x : E) (y : F) : Pr E F := WithLp.toLp 2 (x, y)
theorem pr_norm (x : E) (y : F) : ‖pr x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
theorem pr_inner (x : E) (y : F) (z : Pr E F) : ⟪pr x y, z⟫_ℂ = ⟪x, z.fst⟫_ℂ + ⟪y, z.snd⟫_ℂ := rfl
theorem pr_sub (x x' : E) (y y' : F) : pr x y - pr x' y' = pr (x - x') (y - y') := rfl
theorem pr_add (x x' : E) (y y' : F) : pr x y + pr x' y' = pr (x + x') (y + y') := rfl
theorem pr_smul (c : ℂ) (x : E) (y : F) : c • pr x y = pr (c • x) (c • y) := rfl
@[simp] theorem pr_fst (x : E) (y : F) : (pr x y).fst = x := rfl
@[simp] theorem pr_snd (x : E) (y : F) : (pr x y).snd = y := rfl

/-- S(ξ₁, ξ₂) = (g ξ₁, g Θ J ξ₂, −μ' J†Θ ξ₁ − Δ ξ₂)/ν''. -/
def rateS (g μ' ν'' : ℝ) (J : E →ₗ[ℂ] F) (Θ : F →ₗ[ℂ] F) (Δ : E →ₗ[ℂ] E) : Pr F E →ₗ[ℂ] Pr F (Pr F E) where
  toFun ξ := ((ν''⁻¹ : ℝ) : ℂ) • pr ((g : ℂ) • ξ.fst)
    (pr ((g : ℂ) • Θ (J ξ.snd)) (-((μ' : ℂ) • J† (Θ ξ.fst)) - Δ ξ.snd))
  map_add' x y := by
    rw [← smul_add, pr_add, pr_add]
    simp only [WithLp.add_fst, WithLp.add_snd, map_add, smul_add]
    congr 3; abel
  map_smul' c x := by
    rw [RingHom.id_apply, smul_comm c, pr_smul c, pr_smul c]
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_sub, smul_neg, smul_comm c]
theorem rateS_ap (g μ' ν'' : ℝ) (J : E →ₗ[ℂ] F) (Θ : F →ₗ[ℂ] F) (Δ : E →ₗ[ℂ] E) (ξ : Pr F E) :
    rateS g μ' ν'' J Θ Δ ξ = ((ν''⁻¹ : ℝ) : ℂ) • pr ((g : ℂ) • ξ.fst)
      (pr ((g : ℂ) • Θ (J ξ.snd)) (-((μ' : ℂ) • J† (Θ ξ.fst)) - Δ ξ.snd)) := rfl

section rate
variable {μ' s ν'' : ℝ} {J : E →ₗ[ℂ] F} {Θ : F →ₗ[ℂ] F} {Δ : E →ₗ[ℂ] E}
/-- Lower bound of the Rate step; s = √ϑ. -/
theorem rate_lower (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') (hΘ : Proj Θ) (hΔ : Δ.IsSymmetric)
    {χ0 ϱ0 : E} {ψ' : F} (h' : Θ ψ' = ψ') (row : Δ χ0 = (μ' : ℂ) • J† ψ' + ϱ0) :
    ‖Θ (J χ0)‖ ^ 2 - ‖ψ'‖ ^ 2 - s ^ 2 * ‖χ0‖ ^ 2 - ‖ϱ0‖ ^ 2 / (μ' * s) ^ 2 ≤
      ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) (rateS (μ' * s) μ' ν'' J Θ Δ ∘ₗ (rateS (μ' * s) μ' ν'' J Θ Δ)†))
        (pr (Θ (J χ0)) 0) := by
  have e : (rateS (μ' * s) μ' ν'' J Θ Δ)† (pr (Θ (J χ0)) (pr ψ' ((s : ℂ) • χ0)))
      = pr 0 (((-(s / ν'') : ℝ) : ℂ) • ϱ0) := by
    refine ext_inner_right ℂ fun ξ => ?_
    have a1 : ⟪χ0, J† (Θ ξ.fst)⟫_ℂ = ⟪Θ (J χ0), ξ.fst⟫_ℂ := by rw [adjoint_inner_right, hΘ.sym]
    have a2 : ⟪ψ', Θ (J ξ.snd)⟫_ℂ = ⟪J† ψ', ξ.snd⟫_ℂ := by rw [adjoint_inner_left, ← hΘ.sym, h']
    have a3 : ⟪χ0, Δ ξ.snd⟫_ℂ = μ' * ⟪J† ψ', ξ.snd⟫_ℂ + ⟪ϱ0, ξ.snd⟫_ℂ := by
      rw [← hΔ, row, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    rw [adjoint_inner_left, rateS_ap, inner_smul_right]
    simp only [pr_inner, pr_fst, pr_snd, inner_smul_right, inner_smul_left, inner_sub_right, inner_neg_right,
      Complex.conj_ofReal, a1, a2, a3, inner_zero_left]
    push_cast; ring
  have h := ridge_dual (Pos.gram (rateS (μ' * s) μ' ν'' J Θ Δ)) (τ := (μ' * s ^ 2 / ν'') ^ 2) (by positivity)
    (pr (Θ (J χ0)) 0) (pr (Θ (J χ0)) (pr ψ' ((s : ℂ) • χ0)))
  rw [ev_gram, e, pr_inner, pr_norm, pr_norm, pr_norm, nsmul, nsmul, pr_fst, pr_snd, inner_zero_right, add_zero,
    nsq, norm_zero] at h
  refine le_trans (le_of_eq ?_) h
  field_simp; ring
/-- Upper bound of the Rate step, for u = Θ_m ψ. -/
theorem rate_upper (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') {χ ϱ : E} {u : F} (hu : Θ u = u)
    (row : Δ χ = (μ' : ℂ) • J† u + ϱ) :
    ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) (rateS (μ' * s) μ' ν'' J Θ Δ ∘ₗ (rateS (μ' * s) μ' ν'' J Θ Δ)†)) (pr u 0)
      ≤ ‖Θ (J χ)‖ ^ 2 + s ^ 2 * (‖u‖ ^ 2 + ‖χ‖ ^ 2) + ‖ϱ‖ ^ 2 / (μ' * s) ^ 2 := by
  have c1 : (μ' : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have c2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have c3 : (ν'' : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have e : pr u 0 - rateS (μ' * s) μ' ν'' J Θ Δ (((ν'' / (μ' * s) : ℝ) : ℂ) • pr u (-χ))
      = pr 0 (pr (Θ (J χ)) (((-(μ' * s)⁻¹ : ℝ) : ℂ) • ϱ)) := by
    rw [map_smul, rateS_ap, show (0 : Pr F E) = pr 0 0 from rfl]
    simp only [pr_smul, pr_sub, pr_fst, pr_snd, map_neg, hu, row]
    push_cast
    congr 1
    · match_scalars; field_simp; ring
    · congr 1 <;> match_scalars <;> field_simp <;> ring
  have h := ridge_le (Pos.gram (rateS (μ' * s) μ' ν'' J Θ Δ)) (τ := (μ' * s ^ 2 / ν'') ^ 2) (by positivity) _
    (fun _ => le_rfl) (pr u 0) (((ν'' / (μ' * s) : ℝ) : ℂ) • pr u (-χ))
  rw [e, nsmul, pr_norm, pr_norm, pr_norm, nsmul, norm_zero, norm_neg] at h
  refine h.trans (le_of_eq ?_)
  field_simp; ring
end rate

end QuantumRewinding
