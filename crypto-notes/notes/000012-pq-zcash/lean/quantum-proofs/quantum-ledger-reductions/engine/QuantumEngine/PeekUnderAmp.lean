import QuantumEngine.LinearAmpTheorem
/-! A hit is a word that itself gives a collision (Section S4). Peek measures the word that the read would test,
and here it runs under amplitude amplification. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
namespace Std
variable {M : Data σ} (S : Std M) (n : ℕ) (φ : σ.Hs) (hit : M.U × (Fin σ.k → σ.K) → Prop)
/-- n^(-1/2) Σ |u⟩ ι Π_u M_Z φ, and the flag: the Fourier value is a hit. -/
def pkV : Reg M.U (Reg (Nz σ.K × S.T) σ.Hs) := WithLp.toLp 2 fun u => (((√n)⁻¹ : ℝ) : ℂ) •
  iota (S.f u.1) S.ψ (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) (pj (M.occ u) φ)
def pkY : Reg M.U (Reg (Nz σ.K × S.T) σ.Hs) →ₗ[ℂ] Reg M.U (Reg (Nz σ.K × S.T) σ.Hs) :=
  blk fun u => ∑ Ω ∈ univ.filter fun Ω => hit (u, Ω), Qop (S.f u.1) S.ψ u.1 Ω
/-- One try of Amp on Peek with the label unmeasured; then measure label and word. -/
def peekA (m : ℕ) : Prog ℂ (Reg (Nz σ.K × S.T) σ.Hs) (M.U × (Fin σ.k → σ.K)) :=
  (ampP (pr (S.pkV n φ) ((√(1 - ‖S.pkV n φ‖ ^ 2) : ℝ) : ℂ)) (pin ∘ₗ S.pkY hit) m 1).bind fun _ =>
    Prog.meas (fun x => x) fun x => Qop (S.f x.1.1) S.ψ x.1.1 x.2 ∘ₗ QuantumRewinding.cmp x.1
variable {S n φ} (hd : ∀ z, (S.f z).Diag) (hψ : S.ψ ≠ 1)
include hd hψ
theorem pkY_proj : Proj (S.pkY hit) := blk_proj fun u => (Qop_orth (hd _) hψ _).sum _
theorem pkY_norm (x) : ‖S.pkY hit x‖ ^ 2 = ∑ y : M.U × (Fin σ.k → σ.K),
    if hit y then ‖Qop (S.f y.1.1) S.ψ y.1.1 y.2 (x y.1)‖ ^ 2 else 0 := by
  rw [Fintype.sum_prod_type, reg_norm]
  exact sum_congr rfl fun u _ => by rw [pkY, blk_ap, (Qop_orth (hd _) hψ _).norm_sum, sum_filter]
theorem pk_peek : ‖S.pkY hit (S.pkV n φ)‖ ^ 2 = (S.peek n).pr hit φ := by
  rw [pkY_norm hit hd hψ, Fintype.sum_prod_type]
  simp only [peek, pick, Prog.pr, Prog.ex_bind, Prog.ex_meas, LinearMap.smul_apply, comp_apply, map_smul, pkV]
variable {r t lb m : ℕ} (h : M.Hyp r n t lb) (u1 : ‖φ‖ ^ 2 = 1) (hm : 0 < m)
include h u1 hm
theorem peekA_spec : (∀ c, (S.peekA n φ hit m).wt c ≤ ‖c‖ ^ 2) ∧ ∀ a y : ℝ, 0 < y → a = (4 * m ^ 2 - 1) / (3 * y) → a ≤ 1 / 4 →
    a * (1 - 1.1 * a) * min 1 (y * (S.peek n).pr hit φ) ≤ (S.peekA n φ hit m).pr hit 1 := by
  have P := pkY_proj hit hd hψ
  have v1 : ‖S.pkV n φ‖ ^ 2 ≤ 1 := by
    refine le_trans ?_ ((pick_wt (Nat.cast_nonneg n) (p := M.occ) (fun b => by convert Ops.occ_count h b) φ).trans_eq u1)
    rw [reg_norm]
    simp only [pick, Prog.wt, Prog.ex_meas, pkV, LinearMap.smul_apply, ← map_smul]
    exact sum_le_sum fun u _ => (iota_norm _ _ _).trans_le ((pj_proj _).le _)
  have hs : ‖pr (S.pkV n φ) ((√(1 - ‖S.pkV n φ‖ ^ 2) : ℝ) : ℂ)‖ = 1 := unit_of (by
    rw [pr_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 v1)]; ring)
  have hκ : PIso ((pin : _ →ₗ[ℂ] Pr _ ℂ) ∘ₗ S.pkY hit) := piso_of (Θ := S.pkY hit) (gram_eq P fun x => by
    show ‖pr (S.pkY hit x) (0 : ℂ)‖ ^ 2 = _
    simp [pr_norm]) (by rw [comp_assoc]; exact congrArg _ P.idem)
  have s1 := (P.le (S.pkV n φ)).trans v1
  have e : ∀ (q : M.U × (Fin σ.k → σ.K) → Prop) c, (S.peekA n φ hit m).pr q c
      = ‖c‖ ^ 2 * (g1 m (‖S.pkY hit (S.pkV n φ)‖ ^ 2) * ‖S.pkY q (S.pkY hit (S.pkV n φ))‖ ^ 2) := fun q c => by
    have := ampP_ex hs hκ hm (fun x => ‖S.pkY q x‖ ^ 2) (fun a x => by rw [map_smul, norm_smul, mul_pow]) 1 c
    rw [adjoint_comp, comp_apply, pin_adj, sym_adj P.sym, gain, gain, mul_zero, add_zero] at this
    rw [← this]
    simp only [peekA, Prog.pr, Prog.ex_bind, Prog.ex_meas, pkY_norm q hd hψ]; rfl
  refine ⟨fun c => ?_, fun a y y0 ea a1 => ?_⟩
  · have := e (fun _ => True) c
    simp only [Prog.pr, if_true] at this
    exact this.le.trans (mul_le_of_le_one_right (sq_nonneg _) ((mul_le_mul_of_nonneg_left ((pkY_proj _ hd hψ).le _)
      (g1_nonneg _ _)).trans (g1_one hm (sq_nonneg _) s1)))
  · rw [e, P.ap, norm_one, one_pow, one_mul, ← pk_peek hit hd hψ]
    exact (amp_try_scalar hm (sq_nonneg _) s1 y0 (by rw [ea]; field_simp) a1).1
end Std

variable {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : Num} {y : ℝ}
include π0 π1
/-- The main bound with e_Θ cut at e₁. -/
theorem SecondL.cut {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η)
    {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) (h : SecondL π ν y I bad) (a : AdvIn π I ν.cm ν.r ν.n ν.Cd ν.Ch)
    (he : ∑ κ, π κ * min ν.P.e1 ((I κ).P.eT (I κ).φ (Θ κ)) ≤ ν.eT) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 := by
  have e0 := h.par.e0
  have k := h.en π0 π1 o fun κ u => Θ κ u ∧ (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1
  have g := div_le_div_of_nonneg_right (add_le_add (gam_mean o π0 π1 h.n0 f1 a) he) e0.le
  have c : ∀ κ, (I κ).p (Θ κ) + ((I κ).P.eng ν.Φ (I κ).φ).en (fun u => Θ κ u ∧ (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1) / ν.P.e1
      ≤ (I κ).p (fun u => Θ κ u ∧ (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1)
        + ((I κ).P.Gam (I κ).φ + min ν.P.e1 ((I κ).P.eT (I κ).φ (Θ κ))) / ν.P.e1 := fun κ => by
    by_cases d : (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1
    · simp only [d, and_true, min_eq_right d]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right ((o κ).ops.en_le _ _) e0.le)
    · have p1 : (I κ).p (Θ κ) ≤ 1 := ((pj_proj _).le _).trans_eq (o κ).unit
      have g0 : 0 ≤ (I κ).P.Gam (I κ).φ / ν.P.e1 := div_nonneg (sum_nonneg fun u _ => ((o κ).ops.Fs_pos u).nonneg _) e0.le
      have p0 : 0 ≤ (I κ).p fun _ => False := sq_nonneg _
      simp only [d, and_false, min_eq_left (not_le.1 d).le, Eng.en, if_false, sum_const_zero, zero_div, add_div,
        div_self e0.ne']
      linarith
  have s := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (c κ) (π0 κ)
  simp only [mul_add (π _), sum_add_distrib, ← mul_div_assoc, ← sum_div] at s
  rw [Num.main]; linarith
variable {W X Y Pt K Rs Pl : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] {pl : X → Pl} {𝒯 : Key → Two W X Y Pt (Vl K k Rs)}
theorem hits {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad : ∀ κ, (U κ).M.U → Prop}
    (o : ∀ κ, (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) (h : SecondL π ν y (fun κ => (U κ).inst) bad)
    (a : AdvIn π (fun κ => (U κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch) (c : ∀ κ, (U κ).o) {τ1 b Xh : ℝ} (t0 : 0 < τ1)
    (t1 : ∀ κ Z, τ1 ≤ (U κ).τ Z 0) (hit : ∀ κ, (U κ).M.U × (Fin k → K) → Prop)
    (hh : ∀ κ u, Θ κ u → ∀ Ω ∈ (U κ).M.valid u, hit κ (u, Ω)) {m : ℕ} (hm : 0 < m)
    (e : b = (4 * m ^ 2 - 1) / (3 * (ν.n / (τ1 * ν.P.e1)))) (b1 : b ≤ 1 / 4)
    (hX : ∑ κ, π κ * ((U κ).std.peekA ν.n (𝒯 κ).comp.φ (hit κ) m).pr (hit κ) 1 ≤ Xh)
    (eT : ν.eT = ν.P.e1 * (Xh / (b * (1 - 1.1 * b)))) :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 := by
  refine h.cut π0 π1 (fun κ => (o κ).inst) (fun κ => (o κ).F1) a ?_
  have e0 := h.par.e0
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < b := e ▸ div_pos (by nlinarith) (by positivity)
  have b0 : 0 < b * (1 - 1.1 * b) := mul_pos a0 (by linarith)
  rw [eT, ← div_le_iff₀' e0, le_div_iff₀' b0, sum_div, mul_sum]
  refine (sum_le_sum fun κ _ => ?_).trans hX
  rw [mul_div_assoc, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ b0.le) ((Std.peekA_spec (hit κ) (o κ).std.diag
    ((o κ).read (c κ)).1 (o κ).hyp (𝒯 κ).comp.φ_norm hm).2 b _ (by positivity) e b1)) (π0 κ)
  rw [← min_div_div_right e0.le, div_self e0.ne']
  exact min_le_min le_rfl ((div_le_div_of_nonneg_right ((o κ).std.eT_le (o κ).hyp (c κ) h.n0 t0 (t1 κ) (Θ κ) (hit κ)
    (hh κ) _) e0.le).trans_eq (by field_simp; rfl))

end QueryEngine
