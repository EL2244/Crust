import QuantumRewinding.SymbolRead
/-! The read in the oracle model, and the effect F̃_β given by Test. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section tested
variable {T : Type} [Fintype T] (f : Frames T E) {Pi Pb : E →ₗ[ℂ] E}
/-- χ ↦ χ ⊗ |w⟩ on the image of Π_β. -/
def Frames.iw (Pi : E →ₗ[ℂ] E) : E →ₗ[ℂ] Reg T E := col fun t => ((√(f.w t) : ℝ) : ℂ) • Pi
/-- Y = Σ_t P̄^(t) ⊗ |t⟩⟨t|. -/
def Frames.Yw (Pb : E →ₗ[ℂ] E) : Reg T E →ₗ[ℂ] Reg T E := blk fun t => fr (f.A t) Pb
/-- F̃_β, the effect of Test. -/
def Frames.ft (Pi Pb : E →ₗ[ℂ] E) (μ : ℝ) (n : ℕ) : E →ₗ[ℂ] E := test (f.iw Pi) (f.Yw Pb) μ n
theorem Frames.iw_gram (hPi : Proj Pi) : (f.iw Pi)† ∘ₗ f.iw Pi = Pi := gram_eq hPi fun x => by
  simp only [Frames.iw, col_norm, LinearMap.smul_apply, nsmul, Real.sq_sqrt (f.pos _).le]
  rw [← Finset.sum_mul, f.sum, one_mul]
theorem Frames.iw_Pi (hPi : Proj Pi) : f.iw Pi ∘ₗ Pi = f.iw Pi := by
  ext x t; simp [Frames.iw, hPi.ap]
theorem Frames.Yw_proj (hPb : Proj Pb) : Proj (f.Yw Pb) := blk_proj fun t => fr_proj (f.uni t) hPb
theorem Frames.iw_Yw (hPi : Proj Pi) (hPb : Proj Pb) :
    (f.iw Pi)† ∘ₗ f.Yw Pb ∘ₗ f.iw Pi = f.S Pi Pb ∘ₗ (f.S Pi Pb)† :=
  eq_of_ev (X_pos (f.Yw_proj hPb)).sym (Pos.gram _).sym fun x => by
    rw [ev_conj, ev_gram, f.adjS_norm hPi hPb, Frames.Yw, ev_blk]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Frames.iw, col_ap, LinearMap.smul_apply, map_smul, nsmul, Real.sq_sqrt (f.pos _).le,
      (fr_proj (f.uni t) hPb).ev_eq]
theorem Frames.ft_Pi (hPi : Proj Pi) (μ : ℝ) (n : ℕ) (χ : E) :
    ev (f.ft Pi Pb μ n) (Pi χ) = ev (f.ft Pi Pb μ n) χ := by
  rw [Frames.ft, ev_test, ev_test, ← comp_apply (f.iw Pi), f.iw_Pi hPi]
theorem Frames.ft_pos (μ : ℝ) (n : ℕ) : Pos (f.ft Pi Pb μ n) := test_pos
/-- F_β ≼ F̃_β ≼ 1.03 F_β. -/
theorem Frames.ft_bounds (hPi : Proj Pi) (hPb : Proj Pb) {τ μ : ℝ} {n : ℕ} (hτ : 0 < τ) (p : TestPar τ μ n)
    (χ : E) : ev (f.filt Pi Pb τ) χ ≤ ev (f.ft Pi Pb μ n) χ ∧
      ev (f.ft Pi Pb μ n) χ ≤ 1.03 * ev (f.filt Pi Pb τ) χ := by
  rw [f.ev_filt hPi hPb hτ, ← f.ft_Pi hPi, ← f.iw_Yw hPi hPb]
  exact test_bounds (piso_of (f.iw_gram hPi) (f.iw_Pi hPi)) (f.Yw_proj hPb) hτ p _
    ((LinearMap.congr_fun (f.iw_gram hPi) _).trans (hPi.ap χ))
theorem Frames.ft_comm {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (c1 : D * Pi = Pi * D)
    (c2 : ∀ t, D * f.A t = f.A t * D) (c3 : D * Pb = Pb * D) (μ : ℝ) (n : ℕ) :
    D * f.ft Pi Pb μ n = f.ft Pi Pb μ n * D := by
  refine test_comm (D' := blk fun _ => D) hD (blk_sym fun _ => hD) ?_
    (blk_comm fun t => fr_comm (f.uni t) (c2 t) c3)
  ext x t
  have := LinearMap.congr_fun c1 x
  simp only [Module.End.mul_apply] at this
  simp [Frames.iw, this]
end tested

theorem search_inter {ι : E →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (i : D' ∘ₗ ι = ι ∘ₗ D) {W : Type} (s : Finset W) (Q : W → F →ₗ[ℂ] F) (c : ∀ w, D' * Q w = Q w * D') (n C : ℕ)
    (h : ((Prog.one () ι).bind fun _ => search (Rot ι (∑ w ∈ s, Q w)) (∑ w ∈ s, Q w) n C).H) :
    D' ∘ₗ ((Prog.one () ι).bind fun _ => search (Rot ι (∑ w ∈ s, Q w)) (∑ w ∈ s, Q w) n C).K h
      = ((Prog.one () ι).bind fun _ => search (Rot ι (∑ w ∈ s, Q w)) (∑ w ∈ s, Q w) n C).K h ∘ₗ D := by
  have cY : Commute D' (∑ w ∈ s, Q w) := Commute.sum_right _ _ _ fun w _ => c w
  have c := search_comm (n := n) (rot_comm (hat_comm (X := 1) hD hD' i (Commute.one_right _)) cY) cY C h.2
  show _ ∘ₗ (_ ∘ₗ ι) = (_ ∘ₗ ι) ∘ₗ D
  rw [comp_assoc, ← i, ← comp_assoc, ← comp_assoc]
  exact congrArg (· ∘ₗ ι) c

section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ}
/-- The value of a cell: (a, rest) with a ∈ K^k. -/
abbrev Vl (K : Type) (k : ℕ) (Rs : Type) := (Fin k → K) × Rs
variable (f : Frames T (Sp A Pt (Vl K k Rs))) (ψ : AddChar K ℂ)
/-- ph(g) for a K-valued function g of basis states. -/
def ph (g : (Bas A Pt (Vl K k Rs)) → K) : (Sp A Pt (Vl K k Rs)) →ₗ[ℂ] (Sp A Pt (Vl K k Rs)) := dg fun b => ψ (g b)
/-- ι χ = κ^(-1/2) Σ_γ ph(γ y) χ ⊗ |γ⟩|w⟩ on the image of [p]. -/
def iota (y : (Bas A Pt (Vl K k Rs)) → K) (p : (Bas A Pt (Vl K k Rs)) → Prop) : (Sp A Pt (Vl K k Rs)) →ₗ[ℂ] Reg (Nz K × T) (Sp A Pt (Vl K k Rs)) :=
  col fun x => ((√(f.w x.2 / (Fintype.card K - 1)) : ℝ) : ℂ) • (ph ψ (fun b => x.1 * y b) * pj p)
/-- Q_Ω. -/
def Qop (z : Pt) (Ω : Fin k → K) : Reg (Nz K × T) (Sp A Pt (Vl K k Rs)) →ₗ[ℂ] Reg (Nz K × T) (Sp A Pt (Vl K k Rs)) :=
  blk fun x => ph ψ (fun b => x.1 * ((b.2 z).1 ⬝ᵥ Ω)) * fr (f.A x.2) (cell z avgA)
    * ph ψ (fun b => x.1 * ((b.2 z).1 ⬝ᵥ Ω))
/-- The read: apply ι, then Search for Y = Σ_valid Q_Ω. -/
def readP (y : (Bas A Pt (Vl K k Rs)) → K) (p : (Bas A Pt (Vl K k Rs)) → Prop) (z : Pt) (valid : Finset (Fin k → K)) (n C : ℕ) :
    Prog (Sp A Pt (Vl K k Rs)) (Reg (Nz K × T) (Sp A Pt (Vl K k Rs))) Bool :=
  (Prog.one () (iota f ψ y p)).bind fun _ =>
    search (Rot (iota f ψ y p) (∑ Ω ∈ valid, Qop f ψ z Ω)) (∑ Ω ∈ valid, Qop f ψ z Ω) n C

variable {f ψ}
theorem ph_sym (g : (Bas A Pt (Vl K k Rs)) → K) : (ph ψ g).IsSymmetric := dg_sym fun _ => char_real ψ _
theorem ph_mul (g g' : (Bas A Pt (Vl K k Rs)) → K) : ph ψ g * ph ψ g' = ph ψ fun b => g b + g' b := by
  simp only [ph, dg_mul, AddChar.map_add_eq_mul]
theorem ph_uni (g : (Bas A Pt (Vl K k Rs)) → K) : Uni (ph ψ g) := by
  have : ph ψ g * ph ψ g = 1 := by simp only [ph, dg_mul, char_sq, dg_one]
  exact ⟨by rwa [sym_adj (ph_sym g)], by rwa [sym_adj (ph_sym g)]⟩
theorem kappa_pos : (0 : ℝ) < Fintype.card K - 1 := by
  have : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  linarith
theorem iota_norm (y : (Bas A Pt (Vl K k Rs)) → K) (p : (Bas A Pt (Vl K k Rs)) → Prop) (χ : (Sp A Pt (Vl K k Rs))) : ‖iota f ψ y p χ‖ ^ 2 = ‖pj p χ‖ ^ 2 := by
  have k0 := kappa_pos (K := K)
  simp only [iota, col_norm, LinearMap.smul_apply, nsmul, Module.End.mul_apply, (ph_uni _).norm,
    Real.sq_sqrt (div_pos (f.pos _) k0).le, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.sum_div, f.sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_nz]; field_simp
theorem iota_pj (y : (Bas A Pt (Vl K k Rs)) → K) (p : (Bas A Pt (Vl K k Rs)) → Prop) : iota f ψ y p ∘ₗ pj p = iota f ψ y p := by
  rw [iota, col_comp]; congr; funext x
  ext1 χ; simp only [comp_apply, LinearMap.smul_apply, Module.End.mul_apply, (pj_proj p).ap]
theorem iota_piso (y : (Bas A Pt (Vl K k Rs)) → K) (p : (Bas A Pt (Vl K k Rs)) → Prop) : PIso (iota f ψ y p) :=
  piso_of (gram_eq (pj_proj p) (iota_norm y p)) (iota_pj y p)
theorem iota_inter (y : (Bas A Pt (Vl K k Rs)) → K) (p q : (Bas A Pt (Vl K k Rs)) → Prop) :
    blk (fun _ => pj q) ∘ₗ iota f ψ y p = iota f ψ y p ∘ₗ pj q := by
  rw [iota, col_comp, blk_col]; congr; funext x
  exact Commute.smul_right (Commute.mul_right (pj_dg_comm q _) (pj_comm q p)) _
theorem Qop_orth (hf : f.Diag) (hψ : ψ ≠ 1) (z : Pt) : Orth (Qop f ψ z) := by
  refine ⟨fun Ω => blk_proj fun x => ?_, fun Ω Ω' ne => ?_⟩
  · have := fr_proj (ph_uni (ψ := ψ) fun b : (Bas A Pt (Vl K k Rs)) => x.1 * ((b.2 z).1 ⬝ᵥ Ω)) (fr_proj (f.uni x.2) (avgA_proj z))
    rwa [fr, sym_adj (ph_sym _)] at this
  · rw [Qop, Qop, blk_mul, ← blk_zero]; congr; funext x
    have e := fr_fix (f.uni x.2) (hf (fun g => ψ (x.1 * ((g z).1 ⬝ᵥ Ω)) * ψ (x.1 * ((g z).1 ⬝ᵥ Ω'))) x.2)
    have e2 : ph ψ (fun b : (Bas A Pt (Vl K k Rs)) => x.1 * ((b.2 z).1 ⬝ᵥ Ω)) * ph ψ (fun b : (Bas A Pt (Vl K k Rs)) => x.1 * ((b.2 z).1 ⬝ᵥ Ω'))
        = fr (f.A x.2) (cell z (Matrix.diagonal fun v : Vl K k Rs =>
          ψ (x.1 * (v.1 ⬝ᵥ Ω)) * ψ (x.1 * (v.1 ⬝ᵥ Ω')))) := by
      rw [← cell_diag, e, ph, ph, dg_mul]
    have e3 := avgA_diag (Rs := Rs) fun a : Fin k → K => ψ (x.1 * (a ⬝ᵥ Ω)) * ψ (x.1 * (a ⬝ᵥ Ω'))
    rw [char_dot hψ x.1.2 ne, zero_div] at e3
    have g : ∀ a b c d e : (Sp A Pt (Vl K k Rs)) →ₗ[ℂ] (Sp A Pt (Vl K k Rs)), a * b * c * (d * b * e) = a * (b * (c * d) * b) * e :=
      fun a b c d e => by noncomm_ring
    rw [g, e2, fr_mul (f.uni _), fr_mul (f.uni _), cell_mul, cell_mul, e3, cell_smul]
    simp [fr]
theorem Qop_comm (hf : f.Diag) {z z' : Pt} (ne : z' ≠ z) (v : Vl K k Rs) (Ω : Fin k → K) :
    blk (fun _ => cv z' v) * Qop f ψ z Ω = Qop f ψ z Ω * blk (fun _ => cv z' v) :=
  blk_comm fun x => Commute.mul_right (Commute.mul_right (pj_dg_comm _ _)
    (fr_comm (f.uni _) (hf.cv z' v _) (cv_cell ne v _))) (pj_dg_comm _ _)

variable (y : (Bas A Pt (Vl K k Rs)) → K) (p : (Bas A Pt (Vl K k Rs)) → Prop) (z : Pt) (valid : Finset (Fin k → K)) {n C : ℕ}
theorem readP_pj (h : (readP f ψ y p z valid n C).H) :
    (readP f ψ y p z valid n C).K h ∘ₗ pj p = (readP f ψ y p z valid n C).K h := by
  show (_ ∘ₗ iota f ψ y p) ∘ₗ pj p = _ ∘ₗ iota f ψ y p
  rw [comp_assoc, iota_pj]
theorem readP_wt (hf : f.Diag) (hψ : ψ ≠ 1) (hn : 0 < n) (χ : (Sp A Pt (Vl K k Rs))) :
    (readP f ψ y p z valid n C).wt χ = ‖pj p χ‖ ^ 2 := by
  have hY := (Qop_orth hf hψ z).sum valid
  rw [← iota_norm (f := f) (ψ := ψ) y p, ← search_wt (rot_uni (iota_piso (f := f) (ψ := ψ) y p) hY) hY hn C]
  simp only [readP, Prog.wt, Prog.ex_bind, Prog.ex_one]
theorem readP_inter (hf : f.Diag) {z' : Pt} (ne : z' ≠ z) (v : Vl K k Rs) (h : (readP f ψ y p z valid n C).H) :
    blk (fun _ => cv z' v) ∘ₗ (readP f ψ y p z valid n C).K h = (readP f ψ y p z valid n C).K h ∘ₗ cv z' v := by
  exact search_inter (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym) (iota_inter y p fun b => b.2 z' = v)
    valid _ (fun Ω => Qop_comm hf ne v Ω) n C h
end read

end QuantumRewinding
