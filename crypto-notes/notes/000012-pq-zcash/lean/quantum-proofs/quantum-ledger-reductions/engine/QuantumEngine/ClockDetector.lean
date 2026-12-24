import QuantumRewinding.ClockOracleRead
import QuantumEngine.RootMeanBound
import QuantumEngine.OffsetRead
import QuantumEngine.EntryStep
/-! Test with the clock, and the detector bound. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem tstX_comm {X D : G →ₗ[ℂ] G} (h : Pos X) (k : X ≼ 1) (c : Commute D X) (μ : ℝ) (n : ℕ) : Commute D (tstX X μ n) := by
  obtain ⟨a, b, e⟩ := rlz_spec h k
  have f := gram_fn a b (K := testK (Rot (rlz X).1 (rlz X).2) μ n ∘ₗ (rlz X).1) (x := fun σ =>
    ((((∑ j ∈ range n, μ ^ j)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, ((μ ^ j : ℝ) : ℂ) * (rotc σ (1, 1) j).1,
     (((∑ j ∈ range n, μ ^ j)⁻¹ : ℝ) : ℂ) * ∑ j ∈ range n, ((μ ^ j : ℝ) : ℂ) * (rotc σ (1, 1) j).2)) fun σ v hv => by
    have t : ∀ j, (Rot (rlz X).1 (rlz X).2 ^ j) ((rlz X).1 v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - (rlz X).2) ((rlz X).1 v)
        + ((rotc σ (1, 1) j).2 : ℂ) • (rlz X).2 ((rlz X).1 v) := fun j => by
      rw [← rot_pow (piso_of a rfl) b hv (1, 1) j]; simp
    simp only [comp_apply, testK, LinearMap.smul_apply, LinearMap.sum_apply, t, smul_add, smul_smul,
      Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [e, adjoint_comp] at f
  exact fn_comm h.sym f c

namespace Line
variable {T : Type} [Fintype T] (c : Line T) {ι : E →ₗ[ℂ] F} {Mk : T → F →ₗ[ℂ] F} {τ τβ μ x : ℝ} {n : ℕ}
theorem ft_pos : Pos (c.ft ι Mk τ τβ μ n) := test_pos.conj _
theorem ev_ft (χ : E) : ev (c.ft ι Mk τ τβ μ n) χ
    = ev (tstX (c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ)) μ n) (c.J (ι χ)) := ev_conj _ _ _
theorem ft_ok (t0 : 0 < τ) (p : TestA τ μ x n) (h : c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ) ≼ 1) (χ : E) :
    ev (c.filt ι Mk τ τβ) χ ≤ ev (c.ft ι Mk τ τβ μ n) χ ∧
      ev (c.ft ι Mk τ τβ μ n) χ ≤ ((1 + x) / (1 - x)) ^ 2 * ev (c.filt ι Mk τ τβ) χ ∧
      ev (c.ft ι Mk τ τβ μ n) χ ≤ ‖ι χ‖ ^ 2 := by
  rw [ev_filt, ev_ft, ← c.J_norm]; exact tstX_ok t0 p (pos_gram' _) h _
theorem filt_nomark (hι : PIso ι) (t0 : 0 < τ) (hτ : 0 < τβ) (χ : E) : ‖ι χ‖ ^ 2 ≤ ev (c.filt ι (fun _ => 0) τ τβ) χ := by
  have d := ridge_dual (pos_gram' (c.B (1 - ι ∘ₗ ι†) (fun _ => 0) ((c.n + 1) * τ / τβ))) t0 (c.J (ι χ)) (c.J (ι χ))
  rw [ev_gram', c.B_J (by positivity) (by simp [hι.ap]), nsq, J_norm] at d
  rw [ev_filt]
  exact le_trans (by simp; linarith) d
theorem filt_low (hι : PIso ι) (t0 : 0 < τ) (hτ : 0 < τβ) (χ : E) :
    ‖ι χ‖ ^ 2 - (∑ t, c.w t * ‖Mk t (ι χ)‖ ^ 2) / τβ ≤ ev (c.filt ι Mk τ τβ) χ := by
  have d := ridge_dual (pos_gram' (c.B (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ))) t0 (c.J (ι χ)) (c.J (ι χ))
  rw [ev_gram', c.B_J (by positivity) (by simp [hι.ap]), nsq, J_norm] at d
  rw [ev_filt]
  exact le_trans (le_of_eq (by field_simp; ring)) d
theorem X_comm {D' En : F →ₗ[ℂ] F} (hD' : D'.IsSymmetric) (e : Commute D' En) (m : ∀ t, Commute D' (Mk t)) (g : ℝ) :
    Commute (amp D') (c.X En Mk g) := by
  have i2 : (amp D' : Reg (Fin c.n ⊕ Option T) F →ₗ[ℂ] Reg (Fin c.n ⊕ Option T) F) ∘ₗ c.B En Mk g
      = c.B En Mk g ∘ₗ (amp D' : Reg (Fin (c.n + 1)) F →ₗ[ℂ] Reg (Fin (c.n + 1)) F) := by
    ext1 y; ext1 j
    rcases j with j | _ | t
    · simp only [comp_apply, amp_ap, B_hop, map_smul, map_sub]
    · simp only [comp_apply, amp_ap, B_end, map_smul, LayerBudget.capp e]
    · simp only [comp_apply, amp_ap, B_mark, map_smul, LayerBudget.capp (m t)]
  refine LinearMap.ext fun y => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, X, comp_apply, comp_apply, ← adj_inter (amp_sym hD') (amp_sym hD') i2]
  exact congrArg _ (LinearMap.congr_fun i2 y)
theorem X_pos' (En : F →ₗ[ℂ] F) (g : ℝ) : Pos (c.X En Mk g) := pos_gram' _
theorem ft_comm {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (i : D' ∘ₗ ι = ι ∘ₗ D)
    (m : ∀ t, Commute D' (Mk t)) (h : c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ) ≼ 1) :
    Commute D (c.ft ι Mk τ τβ μ n) := by
  have e : Commute D' (1 - ι ∘ₗ ι†) := (Commute.one_right _).sub_right (hat_comm (X := 1) hD hD' i (Commute.one_right _))
  have i1 : (amp D' : Reg (Fin (c.n + 1)) F →ₗ[ℂ] Reg (Fin (c.n + 1)) F) ∘ₗ (c.J ∘ₗ ι) = (c.J ∘ₗ ι) ∘ₗ D := by
    ext1 y; rw [comp_apply, comp_apply, amp_J, show D' (ι y) = ι (D y) from LinearMap.congr_fun i y]; rfl
  have c2 := tstX_comm (c.X_pos' _ _) h (c.X_comm hD' e m _) μ n
  unfold ft
  generalize tstX (c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ)) μ n = Z at c2 ⊢
  exact pull_comm hD (amp_sym hD') i1 c2.eq
end Line

namespace LayerBudget
open Classical Flags
section cells
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g)
theorem W_arith {τ τβ W k Λ r : ℝ} (t0 : 0 < τ) (hτ : 0 < τβ) (W0 : 0 ≤ W) (r0 : 0 ≤ r) (Λ0 : 0 < Λ)
    (w : 200 * τ * W * (r + k) ≤ Λ * τβ) : W * τ / τβ * ((r + 2 * k) / Λ) ≤ 1 - 4 / 4.05 := by
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg W0 t0.le) r0, mul_pos Λ0 hτ]
theorem At_diag (t : ℕ) : (Frames.one (uA 𝒜 t)).Diag := fun g _ => run_comm (fun _ => dg_ctrl g _) (fun _ => dg_ctrl g _) _ _
theorem pj_piso (p : Bas A Pt Val → Prop) : PIso (pj p) :=
  piso_of (Θ := pj p) (by rw [sym_adj (pj_proj p).sym]; exact (pj_proj p).idem) (pj_proj p).idem
/-- F̃_β with the clock. -/
def cft (p : Bas A Pt Val → Prop) (z : Pt) (S : Finset Val) (τ τβ μ : ℝ) (n : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  (sg.line d hR).ft (pj p) (mark L z S) τ τβ μ n
variable {k : ℕ} (hk : Marks L sg k) {τ τβ : ℝ} (t0 : 0 < τ) (hτ : 0 < τβ)
  (w : 200 * τ * (sg.n + 1) * (√R + k * g) ≤ LamG d R g * τβ)
include hk t0 hτ w
theorem cX_le (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val} (hS : S.Nonempty) :
    (sg.line d hR).X (1 - pj p ∘ₗ (pj p)†) (mark L z S) ((sg.n + 1) * τ / τβ) ≼ 1 := by
  refine (sg.line d hR).X_le (pj_piso p).tgt.compl (by positivity) fun j y => ?_
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((sg.line d hR).pos x).le).trans
    (load_at L sg hR hk z j y)) (by positivity)).trans ?_
  · rw [mark, (mN_fr L z x _).eq]; exact (fr_proj (uA 𝒜 _) (avg_proj z hS)).le _
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (W_arith t0 hτ (by positivity) (Real.sqrt_nonneg _) (hR.lam d) w) (sq_nonneg _)
theorem cft_ok (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val} (hS : S.Nonempty) {μ x : ℝ} {n : ℕ} (t : TestA τ μ x n)
    (χ : Sp A Pt Val) : ev (cfilt L sg hR p z S τ τβ) χ ≤ ev (cft L sg hR p z S τ τβ μ n) χ ∧
      ev (cft L sg hR p z S τ τβ μ n) χ ≤ ((1 + x) / (1 - x)) ^ 2 * ev (cfilt L sg hR p z S τ τβ) χ ∧
      ev (cft L sg hR p z S τ τβ μ n) χ ≤ ‖pj p χ‖ ^ 2 :=
  (sg.line d hR).ft_ok t0 t (cX_le L sg hR hk t0 hτ w p z hS) χ
theorem cft_cv (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val} (hS : S.Nonempty) (μ : ℝ) (n : ℕ) {z' : Pt} (ne : z' ≠ z)
    (v : Val) : Commute (cv z' v) (cft L sg hR p z S τ τβ μ n) :=
  (sg.line d hR).ft_comm (D' := cv z' v) (pj_proj _).sym (pj_proj _).sym (pj_comm _ _) (fun x => (mN_pjc L z x _).symm.mul_right
    (fr_comm (uA 𝒜 _) ((At_diag (mT x)).cv z' v ()) (cv_cell ne v _))) (cX_le L sg hR hk t0 hτ w p z hS)
end cells

section read
variable {A Pt Rs K : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {kk : ℕ} {𝒜 : Lay A Pt (Vl K kk Rs)} {d : ℕ} (L : Flags 𝒜 d)
  (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g) (ψ : AddChar K ℂ) (y : Bas A Pt (Vl K kk Rs) → K) (p : Bas A Pt (Vl K kk Rs) → Prop)
  (z : Pt) (valid : Finset (Fin kk → K))
/-- The marks of the detector: Q = Σ_valid Q_Ω in place of P̄. -/
def markQ (x : Mx 𝒜.q) : Reg (Nz K × Unit) (Sp A Pt (Vl K kk Rs)) →ₗ[ℂ] Reg (Nz K × Unit) (Sp A Pt (Vl K kk Rs)) :=
  (∑ Ω ∈ valid, Qop (Frames.one (uA 𝒜 (mT x))) ψ z Ω) * blk fun _ => mN L z x
/-- E_u = Π_u − F̃'. -/
def cE (τ τβ μ : ℝ) (n : ℕ) : Sp A Pt (Vl K kk Rs) →ₗ[ℂ] Sp A Pt (Vl K kk Rs) :=
  pj p - (sg.line d hR).ft (iota0 ψ y p) (markQ L ψ z valid) τ τβ μ n
variable {ψ}
theorem Q_inter (t : ℕ) (Ω : Fin kk → K) (y0 : (Pt → Vl K kk Rs) → K)
    (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c) :
    Qop (Frames.one (uA 𝒜 t)) ψ z Ω ∘ₗ iota0 ψ (fun b => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True)
      = iota0 ψ (fun b => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True) ∘ₗ fr (At 𝒜.U 𝒜.O 𝒜.q t) (cell z avgA) := by
  rw [Qop, iota0, iota, col_comp, blk_col]; congr; funext x
  have u := (ph_uni (ψ := ψ) fun b : Bas A Pt (Vl K kk Rs) => x.1 * ((b.2 z).1 ⬝ᵥ Ω)).left
  have c : ph ψ (fun b : Bas A Pt (Vl K kk Rs) => x.1 * y0 b.2) * fr (At 𝒜.U 𝒜.O 𝒜.q t) (cell z avgA)
      = fr (At 𝒜.U 𝒜.O 𝒜.q t) (cell z avgA) * ph ψ (fun b : Bas A Pt (Vl K kk Rs) => x.1 * y0 b.2) :=
    fr_comm (uA 𝒜 t) (At_diag t (fun g => ψ (x.1 * y0 g)) ()) (dg_avgA (fun g => ψ (x.1 * y0 g)) z fun c a => by rw [h0])
  rw [sym_adj (ph_sym _)] at u
  simp only [mul_add, ← ph_mul]
  rw [pj_true fun _ => trivial, mul_one, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, mul_smul_comm, smul_mul_assoc,
    mul_assoc, ← mul_assoc (ph ψ _) (ph ψ _) (ph ψ _), u, one_mul, mul_assoc, mul_assoc, c]
  rfl
theorem ev_cE (τ τβ μ : ℝ) (n : ℕ) (χ : Sp A Pt (Vl K kk Rs)) : ev (cE L sg hR ψ y p z valid τ τβ μ n) χ
    = ‖pj p χ‖ ^ 2 - ev ((sg.line d hR).ft (iota0 ψ y p) (markQ L ψ z valid) τ τβ μ n) (pj p χ) := by
  have e : iota0 ψ y p (pj p χ) = iota0 ψ y p χ := LinearMap.congr_fun (iota_pj y p) χ
  rw [cE, ev_sub, (pj_proj p).ev_eq, Line.ev_ft, Line.ev_ft, e]
theorem cE_le (τ τβ μ : ℝ) (n : ℕ) (χ : Sp A Pt (Vl K kk Rs)) : ev (cE L sg hR ψ y p z valid τ τβ μ n) χ ≤ ‖pj p χ‖ ^ 2 := by
  rw [ev_cE]; exact sub_le_self _ ((sg.line d hR).ft_pos.nonneg _)
theorem cE_pj (τ τβ μ : ℝ) (n : ℕ) (χ : Sp A Pt (Vl K kk Rs)) :
    ev (cE L sg hR ψ y p z valid τ τβ μ n) (pj p χ) = ev (cE L sg hR ψ y p z valid τ τβ μ n) χ := by
  rw [ev_cE, ev_cE, (pj_proj p).ap]
theorem iota0_norm (χ : Sp A Pt (Vl K kk Rs)) : ‖iota0 ψ y p χ‖ ^ 2 = ‖pj p χ‖ ^ 2 := iota_norm y p χ
theorem iota0_piso : PIso (iota0 ψ y p) := iota_piso y p
variable (hψ : ψ ≠ 1) {k : ℕ} (hk : Marks L sg k) {τ τβ : ℝ} (t0 : 0 < τ) (hτ : 0 < τβ)
  (w : 200 * τ * (sg.n + 1) * (√R + k * g) ≤ LamG d R g * τβ)
include hψ hk t0 hτ w
theorem cXQ_le : (sg.line d hR).X (1 - iota0 ψ y p ∘ₗ (iota0 ψ y p)†) (markQ L ψ z valid) ((sg.n + 1) * τ / τβ) ≼ 1 := by
  refine (sg.line d hR).X_le (iota0_piso y p).tgt.compl (by positivity) fun j u => ?_
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (((Qop_orth (At_diag (mT x)) hψ z).sum valid).le ((blk fun _ => mN L z x) u)) ((sg.line d hR).pos x).le).trans
    (c := (√R + 2 * (k * g)) / LamG d R g * ‖u‖ ^ 2) ?_) (by positivity)).trans ?_
  · simp only [reg_norm (ι := Nz K × Unit), mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun γ _ => load_at L sg hR hk z j (u γ)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (W_arith t0 hτ (by positivity) (Real.sqrt_nonneg _) (hR.lam d) w) (sq_nonneg _)
theorem cE_cv (μ : ℝ) (n : ℕ) {z' : Pt} (ne : z' ≠ z) (v : Vl K kk Rs) :
    Commute (cv z' v) (cE L sg hR ψ y p z valid τ τβ μ n) :=
  Commute.sub_right (pj_comm _ _) ((sg.line d hR).ft_comm (D' := blk fun _ => cv z' v) (pj_proj _).sym
    (blk_sym fun _ => (pj_proj _).sym) (iota_inter y p fun b => b.2 z' = v) (fun x => Commute.mul_right
      (Commute.sum_right _ _ _ fun Ω _ => Qop_comm (At_diag (mT x)) ne v Ω) (blk_comm fun _ => (mN_pjc L z x _).symm))
    (cXQ_le L sg hR y p z valid hψ hk t0 hτ w))
variable {μ x : ℝ} {n : ℕ} (t : TestA τ μ x n)
include t
theorem cE_pos : Pos (cE L sg hR ψ y p z valid τ τβ μ n) :=
  ⟨(pj_proj p).sym.sub (sg.line d hR).ft_pos.sym, fun χ => by
    have := ((sg.line d hR).ft_ok t0 t (cXQ_le L sg hR y p z valid hψ hk t0 hτ w) (pj p χ)).2.2
    rw [iota0_norm, (pj_proj p).ap] at this
    rw [ev_cE]; exact sub_nonneg.2 this⟩
theorem cE_empty : cE L sg hR ψ y p z ∅ τ τβ μ n = 0 :=
  have o := cE_pos L sg hR y p z ∅ hψ hk t0 hτ w t
  eq_of_ev o.sym IsSymmetric.zero fun χ => by
    refine le_antisymm ?_ (by simpa using o.nonneg χ)
    have a := ((sg.line d hR).ft_ok t0 t (cXQ_le L sg hR y p z ∅ hψ hk t0 hτ w) (pj p χ)).1
    have b := (sg.line d hR).filt_nomark (iota0_piso (ψ := ψ) y p) t0 hτ (pj p χ)
    rw [iota0_norm, (pj_proj p).ap, ← show markQ L ψ z ∅ = fun _ => 0 from funext fun x => by simp [markQ]] at b
    rw [ev_cE, ev_zero]; linarith
theorem cE_peek (χ : Sp A Pt (Vl K kk Rs)) : ev (cE L sg hR ψ y p z valid τ τβ μ n) χ
    ≤ (∑ m, (sg.line d hR).w m * ‖markQ L ψ z valid m (iota0 ψ y p χ)‖ ^ 2) / τβ := by
  have a := ((sg.line d hR).ft_ok t0 t (cXQ_le L sg hR y p z valid hψ hk t0 hτ w) χ).1
  have b := (sg.line d hR).filt_low (Mk := markQ L ψ z valid) (iota0_piso (ψ := ψ) y p) t0 hτ χ
  rw [iota0_norm] at b
  rw [cE, ev_sub, (pj_proj p).ev_eq]; linarith
variable {p valid} in
/-- The detector bound, with σ = 4.05 τ W² and c_ϰ = ((1+x)/(1−x))². -/
theorem detector_bound (hK : 4 ≤ Fintype.card K) (hσ : 4.05 * τ * (sg.n + 1) ^ 2 ≤ 1) {p' : Bas A Pt (Vl K kk Rs) → Prop}
    (hpq : ∀ b, p b → p' b) (y0 : (Pt → Vl K kk Rs) → K) (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c)
    {S : Finset (Vl K kk Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) {Ω : Fin kk → K} (hΩ : Ω ∈ valid) :
    pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) * pj p ≼
      (((((1 + x) / (1 - x)) ^ 2)⁻¹ : ℝ) : ℂ) • cE L sg hR ψ y p z valid τ τβ μ n + pj p * cfilt L sg hR p' z S τ τβ * pj p
      + ((1 - (((1 + x) / (1 - x)) ^ 2)⁻¹ + 5 / (Fintype.card K - 1) + 3 * √(4.05 * τ * (sg.n + 1) ^ 2) : ℝ) : ℂ) • pj p := by
  intro φ
  have hM := pj_proj fun b : Bas A Pt (Vl K kk Rs) => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2
  have k4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have hω : ∀ u, ‖iota0 ψ (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True) u‖ ^ 2 = ‖u‖ ^ 2 :=
    fun u => by rw [iota0_norm, pj_true fun _ => trivial]; rfl
  have s : √(4.05 * τ * (sg.n + 1) ^ 2) = √4.05 * (sg.n + 1) * √τ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  have a := (sg.line d hR).read_filt (Mk := mark L z S) (Mk' := markQ L ψ z valid) (κ := Fintype.card K - 1)
    (by linarith) hτ t0 (s ▸ Real.sqrt_le_one.2 hσ) (iota0_piso y p) hω hM (pj_proj p) (pj_proj p') (pj_comm _ _)
    (pj_mul_of' hpq) (iota0_pair hψ _ _ p) (fun m u => by
      have o := Qop_orth (At_diag (𝒜 := 𝒜) (mT m)) hψ z
      have pa := fr_proj (uA 𝒜 (mT m)) (avgA_proj (A := A) (W := Fin kk → K) (Rs := Rs) z)
      have i : (blk fun _ => mN L z m) ∘ₗ iota0 ψ (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True)
          = iota0 ψ (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True) ∘ₗ mN L z m := by
        obtain ⟨r, e⟩ := mN_pj L z m
        rw [e]; exact iota_inter _ _ _
      rw [mark, (mN_fr L z m _).eq, Module.End.mul_apply]
      refine ((fr_proj (uA 𝒜 _) (avg_proj z hS)).le_of pa (by rw [fr_mul (uA 𝒜 _), cell_mul, avgA_avg S hSa]) _).trans ?_
      rw [← adj_inter (mN_proj L z m).sym (blk_sym fun _ => (mN_proj L z m).sym) i,
        ← adj_inter pa.sym (o.proj Ω).sym (Q_inter z (mT m) Ω y0 h0), markQ, Module.End.mul_apply, o.norm_sum]
      refine (adj_bound one_pos.le (fun x => by rw [hω, one_mul]) _).trans ?_
      rw [one_mul]
      exact Finset.single_le_sum (f := fun Ω => ‖Qop (Frames.one (uA 𝒜 (mT m))) ψ z Ω ((blk fun _ => mN L z m) u)‖ ^ 2)
        (fun _ _ => sq_nonneg _) hΩ) ((pj_proj p).ap φ)
  have b := ((sg.line d hR).ft_ok t0 t (cXQ_le L sg hR y p z valid hψ hk t0 hτ w) (pj p φ)).2.1
  have c0 : 0 < ((1 + x) / (1 - x)) ^ 2 :=
    pow_pos (div_pos (by linarith [t.small, pow_pos t.pos n]) (sub_pos.2 t.x1)) 2
  rw [← inv_mul_le_iff₀ c0] at b
  rw [ev_add, ev_add, ev_smul, ev_smul, ev_sandwich (pj_proj p).sym, (pj_proj p).ev_eq,
    (hM.mul (pj_proj p) (pj_comm _ _)).ev_eq, Module.End.mul_apply, ev_cE, s, cfilt]
  linarith [hM.pyth (pj p φ)]
end read

end LayerBudget

end QueryEngine
