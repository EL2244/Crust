import QuantumRewinding.OracleRead
/-! The read inequality. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The effect ι†(Y ⊗ 1)ι, where ι = Σ_h K_h ⊗ |h⟩ keeps the history of p in a register. -/
def Prog.pull {α : Type} (p : Prog E F α) (Y : F →ₗ[ℂ] F) : E →ₗ[ℂ] E :=
  (col p.K)† ∘ₗ blk (fun _ => Y) ∘ₗ col p.K
theorem Prog.ev_pull {α : Type} (p : Prog E F α) (Y : F →ₗ[ℂ] F) (χ : E) :
    ev (p.pull Y) χ = p.ex (fun _ x => ev Y x) χ := by rw [Prog.pull, ev_conj, ev_blk]; rfl
theorem Prog.pull_pos {α : Type} (p : Prog E F α) {Y : F →ₗ[ℂ] F} (h : Proj Y) : Pos (p.pull Y) :=
  (blk_proj fun _ => h).pos.conj _
theorem Prog.pull_comm {α : Type} (p : Prog E F α) {Y D' : F →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric)
    (hD' : D'.IsSymmetric) (i : ∀ h, D' ∘ₗ p.K h = p.K h ∘ₗ D) (c : D' * Y = Y * D') :
    D * p.pull Y = p.pull Y * D :=
  QuantumRewinding.pull_comm (D' := blk fun _ => D') hD (blk_sym fun _ => hD') (by rw [blk_col, col_comp]; simp only [i])
    (blk_comm fun _ => c)

section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ}
variable {f : Frames T (Sp A Pt (Vl K k Rs))} {ψ : AddChar K ℂ}

/-- η = (3/4)^C + 2/(|K|−2). -/
def eta (K : Type) [Fintype K] (C : ℕ) : ℝ := (3 / 4) ^ C + 2 / (Fintype.card K - 2)

theorem ph_sum (hψ : ψ ≠ 1) (y y' : (Bas A Pt (Vl K k Rs)) → K) :
    ∑ γ : Nz K, ph ψ (fun b => γ * (y b + y' b))
      = (((Fintype.card K - 1) + 1 : ℝ) : ℂ) • pj (fun b => y b = y' b) - 1 := by
  simp only [ph, dg_sum, char_sum hψ]
  ext x b
  simp only [dg_ap, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, PiLp.sub_apply,
    PiLp.smul_apply, pj_ap, CharTwo.add_eq_zero, smul_eq_mul]
  push_cast
  split_ifs <;> ring

theorem read_dom (hf : f.Diag) (hψ : ψ ≠ 1) (y : (Bas A Pt (Vl K k Rs)) → K) {p q : (Bas A Pt (Vl K k Rs)) → Prop} (hpq : ∀ b, p b → q b) (z : Pt)
    {S : Finset (Vl K k Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S)
    {valid : Finset (Fin k → K)} {Ω : Fin k → K} (hΩ : Ω ∈ valid) (η : (Sp A Pt (Vl K k Rs))) :
    ((Fintype.card K : ℝ) - 1)⁻¹ * ∑ γ : Nz K,
      ‖(f.S (pj q) (cell z (avg S)))† (pj p (ph ψ (fun b => γ * (y b + (b.2 z).1 ⬝ᵥ Ω)) η))‖ ^ 2
      ≤ ev ((iota f ψ y p)† ∘ₗ (∑ Ω ∈ valid, Qop f ψ z Ω) ∘ₗ iota f ψ y p) η := by
  have o := Qop_orth hf hψ z
  have k0 := kappa_pos (K := K)
  rw [ev_conj, ev_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun Ω _ => (o.proj Ω).pos.nonneg _) hΩ)
  rw [Qop, ev_blk, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [f.adjS_norm (pj_proj _) (avg_proj z hS), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have pa := fr_proj (f.uni t) (avgA_proj (A := A) (W := Fin k → K) (Rs := Rs) z)
  have e : ph ψ (fun b : (Bas A Pt (Vl K k Rs)) => γ * ((b.2 z).1 ⬝ᵥ Ω)) * (ph ψ (fun b => γ * y b) * pj p)
      = pj q * (pj p * ph ψ (fun b => γ * (y b + (b.2 z).1 ⬝ᵥ Ω))) := by
    rw [← mul_assoc, ← mul_assoc, pj_mul_of' hpq, ph_mul, ph, ph, pj_dg_comm]
    simp only [mul_add, add_comm]
  have e' := LinearMap.congr_fun e η
  simp only [Module.End.mul_apply] at e'
  rw [ev_sandwich (ph_sym _), pa.ev_eq]
  simp only [iota, col_ap, LinearMap.smul_apply, map_smul, nsmul, Module.End.mul_apply, e',
    Real.sq_sqrt (div_pos (f.pos _) k0).le]
  have l := (fr_proj (f.uni t) (avg_proj z hS)).le_of pa (by rw [fr_mul (f.uni t), cell_mul, avgA_avg S hSa])
    (pj q (pj p (ph ψ (fun b => γ * (y b + (b.2 z).1 ⬝ᵥ Ω)) η)))
  rw [← mul_assoc, mul_comm _ (f.w t), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left l (div_pos (f.pos _) k0).le

/-- The read inequality. -/
theorem read_ineq (hf : f.Diag) (hψ : ψ ≠ 1) (hK : 3 ≤ Fintype.card K) (y : (Bas A Pt (Vl K k Rs)) → K) {p q : (Bas A Pt (Vl K k Rs)) → Prop}
    (hpq : ∀ b, p b → q b) (z : Pt) {S : Finset (Vl K k Rs)} (hS : S.Nonempty)
    (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) {valid : Finset (Fin k → K)} {Ω : Fin k → K} (hΩ : Ω ∈ valid)
    {τ : ℝ} (hτ : 0 < τ) {n C : ℕ} (hn : 2 ≤ (n : ℝ) ^ 2 * C * τ) :
    pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω) * pj p ≼
      (readP f ψ y p z valid n C).pull (∑ Ω ∈ valid, Qop f ψ z Ω)
        + pj p * f.filt (pj q) (cell z (avg S)) τ * pj p + (eta K C : ℂ) • pj p := by
  intro φ
  have hY := (Qop_orth hf hψ z).sum valid
  have npos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; norm_num at hn
    · exact e
  have k3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have hχ : pj p (pj p φ) = pj p φ := (pj_proj p).ap φ
  have hq : pj q (pj p φ) = pj p φ := LinearMap.congr_fun (pj_mul_of' hpq) φ
  have hM := pj_proj fun b : (Bas A Pt (Vl K k Rs)) => y b = (b.2 z).1 ⬝ᵥ Ω
  have c := read_core (f.S (pj q) (cell z (avg S))) (fun γ : Nz K => ph ψ fun b => γ * (y b + (b.2 z).1 ⬝ᵥ Ω))
    card_nz.symm (by linarith) hτ (X_pos hY) (pj_proj p) hM (fun _ => ph_sym _) (ph_sum hψ _ _)
    (read_dom hf hψ y hpq z hS hSa hΩ) _ hχ
  have s := search_fail (iota_piso (f := f) (ψ := ψ) y p) hY hτ hn (pj p φ)
  have w := readP_wt (C := C) y p z valid hf hψ npos φ
  have e : ev ((readP f ψ y p z valid n C).pull (∑ Ω ∈ valid, Qop f ψ z Ω)) φ
      + fail (Rot (iota f ψ y p) (∑ Ω ∈ valid, Qop f ψ z Ω)) (∑ Ω ∈ valid, Qop f ψ z Ω) n C
        (iota f ψ y p (pj p φ)) = ‖pj p φ‖ ^ 2 := by
    rw [← w, Prog.ev_pull, ← comp_apply (iota f ψ y p), iota_pj]
    simp only [readP, Prog.wt, Prog.ex_bind, Prog.ex_one, fail, ← Prog.ex_plus, hY.ev_eq, hY.pyth]
  rw [ev_add, ev_add, ev_smul, ev_sandwich (pj_proj p).sym, f.ev_filt (pj_proj q) (avg_proj z hS) hτ, hq,
    (pj_proj p).ev_eq, (hM.mul (pj_proj p) (pj_comm _ _)).ev_eq, Module.End.mul_apply, eta]
  have py := hM.pyth (pj p φ)
  have le := hM.compl.le (pj p φ)
  have e2 : ((Fintype.card K : ℝ) - 1 + 1) / (Fintype.card K - 1 - 1) = 1 + 2 / (Fintype.card K - 2) := by
    have : (Fintype.card K : ℝ) - 2 ≠ 0 := by linarith
    rw [show (Fintype.card K : ℝ) - 1 - 1 = Fintype.card K - 2 by ring]; field_simp; ring
  have g : (0 : ℝ) ≤ 2 / (Fintype.card K - 2) := div_nonneg two_pos.le (by linarith)
  rw [e2] at c
  nlinarith [mul_le_mul_of_nonneg_left le g]
end read

end QuantumRewinding
