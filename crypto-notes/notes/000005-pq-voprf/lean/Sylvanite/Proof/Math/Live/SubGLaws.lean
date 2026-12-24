import Sylvanite.Proof.Math.Live.SubG
import Sylvanite.Proof.Math.Renyi.Bin1Mgf
import Sylvanite.Proof.Math.Privacy.Blind
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Sample.Gauss
/-! The protocol's distributions are sub-Gaussian. -/
open Matrix Finset ENNReal
namespace Sylvanite.Live
open Privacy Math.Projection Sample

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ex_uniform {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {c : ℝ}
    (h : ∑ ω, f ω ≤ Fintype.card Ω * c) :
    (Ex (PMF.uniformOfFintype Ω) fun ω => ENNReal.ofReal (f ω)) ≤ ENNReal.ofReal c := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [Ex, PMF.uniformOfFintype_apply, tsum_fintype, ← mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hf _, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by rwa [inv_mul_le_iff₀ hc])

theorem tsum_rho_le_zero {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2) ≤ ∑' n : ℤ, rho ((n - (0 : ℝ)) ^ 2 / s ^ 2) := by
  have := Real.pi_pos
  have e (c : ℝ) : theta (Real.pi / s ^ 2) 1 (-c) =
      ∑' n : ℤ, Real.exp (-Real.pi * ((n - c) ^ 2 / s ^ 2)) :=
    tsum_congr fun n => by congr 1; ring
  rw [tsum_rho_eq hs, tsum_rho_eq hs, ← e, ← e, neg_zero]
  exact ENNReal.ofReal_le_ofReal (theta_le_theta_zero (by positivity) one_pos _)

/-- The generating function of a discrete Gaussian about its centre. -/
theorem ex_exp_dGauss {s : ℝ} (hs : 0 < s) (c θ : ℝ) :
    (Ex (dGauss s c) fun x => ENNReal.ofReal (Real.exp (θ * (x - c)))) =
      ENNReal.ofReal (Real.exp (s ^ 2 / (2 * Real.pi) * θ ^ 2 / 2)) *
        ((∑' n : ℤ, rho ((n - (c + θ * s ^ 2 / (2 * Real.pi))) ^ 2 / s ^ 2)) *
          (∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2))⁻¹) := by
  have := Real.pi_pos
  simp only [Ex, dGauss_apply hs]
  rw [← mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [mul_right_comm]; congr 1
  rw [rho, rho, ← ofReal_exp_add, ← ofReal_exp_add]; congr 2; field_simp; ring

/-- A centred discrete Gaussian of width `s` has variance proxy `s² / 2π`. -/
theorem subG1_dGauss {s : ℝ} (hs : 0 < s) :
    SubG1 (dGauss s 0) (fun x => x) (s ^ 2 / (2 * Real.pi)) := fun θ => by
  have h := ex_exp_dGauss hs 0 θ
  simp only [sub_zero] at h
  rw [h]
  refine mul_le_of_le_one_right' ?_
  have h1 := tsum_rho_le_zero hs (0 + θ * s ^ 2 / (2 * Real.pi))
  have h0 := tsum_rho_ne_zero fun n : ℤ => ((n : ℝ) - 0) ^ 2 / s ^ 2
  have ht := tsum_rho_ne_top hs 0
  simp only [sub_zero] at h1 h0 ht
  exact (mul_le_mul_left h1 _).trans_eq (ENNReal.mul_inv_cancel h0 ht)

theorem subG_dGaussVec {s : ℝ} (hs : 0 < s) :
    SubG (dGaussVec (fun _ : ι => s) 0) (fun x i => x i) (s ^ 2 / (2 * Real.pi)) := by
  rw [dGaussVec_eq_piPMF fun _ => hs]
  exact SubG1.pi fun _ => subG1_dGauss hs

/-- A rational bound on the variance proxy of a ladder: `W · 2143.10 / 6.283184`. -/
def ladVar (l : Spec.Sample.Ladder) : ℚ := l.W * (2143100000 / 6283184)

theorem width_var_le {l : Spec.Sample.Ladder} (hl : l.ok = true) :
    width l ^ 2 / (2 * Real.pi) ≤ ladVar l := by
  have h := (width_sq_bounds hl).2
  have hW : (0 : ℝ) < l.W := by exact_mod_cast W_pos (okFrom_of_ok hl)
  have hπ := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity), ladVar]
  push_cast; nlinarith

theorem ladVar_pos {l : Spec.Sample.Ladder} (hl : l.ok = true) : 0 < ladVar l := by
  have hW : (0 : ℚ) < l.W := by exact_mod_cast W_pos (okFrom_of_ok hl)
  unfold ladVar; positivity

theorem subG_ladder {l : Spec.Sample.Ladder} (hl : l.ok = true) :
    SubG (dGaussVec (fun _ : ι => width l) 0) (fun x i => x i) (ladVar l) :=
  (subG_dGaussVec (width_pos hl)).mono (width_var_le hl)

section Proj
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {e : Ω → ℤ} [DecidableEq ι] [DecidableEq κ]

/-- `R s` for a Bin_1 matrix `R` and `‖s‖² ≤ S`. -/
theorem subG_rows (he : IsBin1 e) (s : ι → ℝ) {S : ℝ} (hs : ∑ j, s j ^ 2 ≤ S) :
    SubG (PMF.uniformOfFintype (κ → ι → Ω)) (fun ρ i => ∑ j, e (ρ i j) * s j) (S / 2) := by
  rw [← piPMF_uniform]
  refine SubG1.pi (x := fun _ (r : ι → Ω) => ∑ j, e (r j) * s j) fun _ θ =>
    ex_uniform _ (fun _ => (Real.exp_pos _).le) ((Math.Renyi.sum_exp_row_le he s θ).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg θ)]

theorem subG_binMat (he : IsBin1 e) (s : ι → ℤ) {S : ℝ} (hs : sqNorm s ≤ S) :
    SubG (binMat e κ ι) (fun R i => (R *ᵥ s) i) (S / 2) :=
  SubG.map (by simpa [mulVec, dotProduct] using subG_rows (κ := κ) he (fun j => (s j : ℝ)) hs)

/-- `z = R s + y` for a mask `y` drawn first and a Bin_1 matrix `R`. -/
theorem subG_masked {α : Type} {p : PMF α} {y : α → κ → ℤ} {v : ℝ}
    (hy : SubG p (fun a i => y a i) v) (he : IsBin1 e) (s : ι → ℤ) {S : ℝ} (hs : sqNorm s ≤ S) :
    SubG (p.bind fun a => (binMat e κ ι).map (a, ·)) (fun b i => (b.2 *ᵥ s + y b.1) i)
      (S / 2 + v) := by
  refine ((hy.prod_add (subG_binMat he s hs)).congr fun b _ => ?_).mono (add_comm ..).le
  funext i; simp [add_comm]

end Proj
end Sylvanite.Live
