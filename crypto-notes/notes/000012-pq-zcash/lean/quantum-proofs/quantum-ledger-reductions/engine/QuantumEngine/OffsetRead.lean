import QuantumRewinding.ReadInequality
/-! The read with an offset. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ}
variable {f : Frames T (Sp A Pt (Vl K k Rs))} {ψ : AddChar K ℂ}

theorem dg_avgA (g : (Pt → Vl K k Rs) → ℂ) (z : Pt) (h : ∀ c a, g (Function.update c z (a, (c z).2)) = g c) :
    dg (fun b : Bas A Pt (Vl K k Rs) => g b.2) * cell z avgA = cell z avgA * dg (fun b => g b.2) := by
  ext x b
  simp only [Module.End.mul_apply, dg_ap, cell_ap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [avgA_ap]
  split_ifs with e
  · rw [show v = (v.1, (b.2 z).2) by rw [e], h]; ring
  · simp

theorem off_dom (hf : f.Diag) (hψ : ψ ≠ 1) (y : Bas A Pt (Vl K k Rs) → K) {p q : Bas A Pt (Vl K k Rs) → Prop}
    (hpq : ∀ b, p b → q b) (z : Pt) (y0 : (Pt → Vl K k Rs) → K)
    (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c)
    {S : Finset (Vl K k Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S)
    {valid : Finset (Fin k → K)} {Ω : Fin k → K} (hΩ : Ω ∈ valid) (η : Sp A Pt (Vl K k Rs)) :
    ((Fintype.card K : ℝ) - 1)⁻¹ * ∑ γ : Nz K,
      ‖(f.S (pj q) (cell z (avg S)))† (pj p (ph ψ (fun b => γ * (y b + ((b.2 z).1 ⬝ᵥ Ω + y0 b.2))) η))‖ ^ 2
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
  have e : ph ψ (fun b : Bas A Pt (Vl K k Rs) => γ * y0 b.2) *
      (ph ψ (fun b : Bas A Pt (Vl K k Rs) => γ * ((b.2 z).1 ⬝ᵥ Ω)) * (ph ψ (fun b => γ * y b) * pj p))
      = pj q * (pj p * ph ψ (fun b => γ * (y b + ((b.2 z).1 ⬝ᵥ Ω + y0 b.2)))) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, pj_mul_of' hpq, ph_mul, ph_mul, ph, ph, pj_dg_comm]
    congr 2; funext b; congr 1; ring
  have e' := LinearMap.congr_fun e η
  have c : ∀ x, ph ψ (fun b : Bas A Pt (Vl K k Rs) => γ * y0 b.2) (fr (f.A t) (cell z avgA) x)
      = fr (f.A t) (cell z avgA) (ph ψ (fun b : Bas A Pt (Vl K k Rs) => γ * y0 b.2) x) :=
    LinearMap.congr_fun (fr_comm (f.uni t) (hf (fun g => ψ (γ * y0 g)) t)
      (dg_avgA (fun g => ψ (γ * y0 g)) z fun c a => by rw [h0]))
  simp only [Module.End.mul_apply] at e'
  rw [ev_sandwich (ph_sym _), pa.ev_eq, ← (ph_uni (ψ := ψ) fun b : Bas A Pt (Vl K k Rs) => γ * y0 b.2).norm (fr (f.A t) (cell z avgA) _), c]
  simp only [iota, col_ap, LinearMap.smul_apply, map_smul, nsmul, Module.End.mul_apply, e',
    Real.sq_sqrt (div_pos (f.pos _) k0).le]
  have l := (fr_proj (f.uni t) (avg_proj z hS)).le_of pa (by rw [fr_mul (f.uni t), cell_mul, avgA_avg S hSa])
    (pj q (pj p (ph ψ (fun b => γ * (y b + ((b.2 z).1 ⬝ᵥ Ω + y0 b.2))) η)))
  rw [← mul_assoc, mul_comm _ (f.w t), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left l (div_pos (f.pos _) k0).le

/-- The read with an offset y₀ that does not read the a-part of the cell at z.  The read does not know y₀. -/
theorem read_off (hf : f.Diag) (hψ : ψ ≠ 1) (hK : 3 ≤ Fintype.card K) (y : Bas A Pt (Vl K k Rs) → K)
    {p q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b) (z : Pt) (y0 : (Pt → Vl K k Rs) → K)
    (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c) {S : Finset (Vl K k Rs)} (hS : S.Nonempty)
    (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) {valid : Finset (Fin k → K)} {Ω : Fin k → K} (hΩ : Ω ∈ valid)
    {τ : ℝ} (hτ : 0 < τ) {n C : ℕ} (hn : 2 ≤ (n : ℝ) ^ 2 * C * τ) :
    pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) * pj p ≼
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
  have hM := pj_proj fun b : Bas A Pt (Vl K k Rs) => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2
  have c := read_core (f.S (pj q) (cell z (avg S)))
    (fun γ : Nz K => ph ψ fun b => γ * (y b + ((b.2 z).1 ⬝ᵥ Ω + y0 b.2)))
    card_nz.symm (by linarith) hτ (X_pos hY) (pj_proj p) hM (fun _ => ph_sym _) (ph_sum hψ _ _)
    (off_dom hf hψ y hpq z y0 h0 hS hSa hΩ) _ hχ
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

end QueryEngine
