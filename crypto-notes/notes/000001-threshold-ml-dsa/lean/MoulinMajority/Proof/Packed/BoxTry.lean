import Moulin.Proof.Chain.DitherSplit
import MoulinMajority.Model.IdealSigner
open Shared.Gauss Shared.Gauss.Numbers Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Reduction.Dither
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Moulin.Proof.Box (Caps)
open MoulinMajority.IdealSigner (dev)
open Classical Function Shared.Games Common
open scoped ENNReal
open Shared.Gauss.Numbers (dens)
variable (r : Row)

abbrev exact : PMF Pair := IdealSigner.normal (dev r.d1) (dev r.d2)
def exactBlock (a : Fin 4 → Both Fp) : PMF (Fin 4 → Attempt) :=
  (unif (Proof.Block × (Fin 4 → Coin × Fp))).bind fun x => (each 4 fun _ => exact r).map fun d i =>
    let e := residue r (modP (slice x.1.nonce i) - a i) (d i)
    ⟨slice x.1.nonce i, (x.2 i).1.gn, (x.2 i).2, a i, e, d i + e, .made⟩
theorem gauss_fit {d lift floor} (h : Fit d lift floor) (z : ℤ) :
    gauss (dev d) 0 z ≤ .ofReal chain * (Moulin.P : ℝ≥0∞)⁻¹ * .ofReal (dens (width d) (z / Moulin.P)) := by
  have P : (0 : ℝ) < Moulin.P := by norm_num
  have s : 0 < dev d := (div_pos_iff_of_pos_right P).1 h.width_pos
  have one (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  rw [mul_assoc]
  refine ((gauss_le s z).trans_eq ?_).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one _)) (one_le_pow₀ (one _)))))
  rw [dens_scale s P, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos P, ENNReal.ofReal_natCast]; rfl
variable (x : Pair) (a : Both Fp) (d : Pair) {cls : Proof.Class} {A : Mat}
theorem exact_le : exact cls.row d ≤ .ofReal (chain ^ 2816) * (unif (Both Fp) (residues cls.row x a d) *
    Dither.normal (width cls.row.d1) (width cls.row.d2) (centre cls.row (blank x a (residues cls.row x a d))) (rounded cls.row x a d)) := by
  rw [exact, IdealSigner.normal, pair_apply, each_apply, each_apply, unif_pair, Chain.Dither.normal, ENNReal.ofReal_pow chain_pos.le,
    show 2816 = 5 * 256 + 6 * 256 from rfl, ← regroup]
  have one {n : ℕ} {f g : Fin n → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ k, f k ≤ c * g k) : ∏ k, f k ≤ c ^ n * ∏ k, g k :=
    (Finset.prod_le_prod' fun k _ => h k).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
  exact mul_le_mul' (one fun k => (gauss_fit (fits cls).1 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
    (one fun k => (gauss_fit (fits cls).2 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
theorem exact_try (G : Good cls A) (i : Fin 4) (F : Pair → Pair → ℝ≥0∞) :
    mean (exact cls.row) (fun d => F (residue cls.row (modP x - a) d) (d + residue cls.row (modP x - a) d)) ≤
    .ofReal dithered * mean (unif (Both Fp)) fun e => mean (unif (Vec 6 Fq)) fun w =>
      mean (blur cls.row A i (centre cls.row (blank x a e)) w) fun y => F (blank x a e).e (back cls.row (blank x a e) y) := by
  let H (p : Both Fp × Pair) : ℝ≥0∞ := unif (Both Fp) p.1 * (unif (Vec 6 Fq) (image A p.2) *
    (blur cls.row A i (centre cls.row (blank x a p.1)) (image A p.2) p.2 * F (blank x a p.1).e (back cls.row (blank x a p.1) p.2)))
  calc _ ≤ ∑' d, .ofReal dithered * H (residues cls.row x a d, rounded cls.row x a d) := ENNReal.tsum_le_tsum fun d => by
        simp only [H, back_rounded, blank_e, ← mul_assoc]
        refine mul_le_mul_left ((exact_le x a d).trans ?_) _
        rw [show dithered = chain ^ 2816 * (1 + 1 / 2 ^ 240) from rfl, ENNReal.ofReal_mul (pow_pos chain_pos _).le, mul_assoc,
          mul_assoc, mul_assoc, unif_w]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm, ← ENNReal.mul_le_iff_le_inv count_ne_zero count_ne_top]
        exact le_blur G
    _ ≤ .ofReal dithered * ∑' p, H p := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (pair_injective _ x a) H) _
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun e => ?_
        simp only [H]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        unfold mean
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact ENNReal.tsum_le_tsum fun y => ENNReal.le_tsum (f := fun w => unif (Vec 6 Fq) w *
          (blur cls.row A i (centre cls.row (blank x a e)) w y * F (blank x a e).e (back cls.row (blank x a e) y))) (image A y)
variable (s : Pair)
theorem exact_block (G : Good cls A) (a : Fin 4 → Both Fp) (Ψ : (Fin 4 → Attempt) → ℝ≥0∞) : mean (exactBlock cls.row a) Ψ ≤
    .ofReal dithered ^ 4 * mean (made a) fun τ => mean (each 4 fun k => unseen cls.row s A k (τ k)) Ψ := by
  let one (b : Proof.Block) (i : Fin 4) (u : Coin × Fp) (d : Pair) : Attempt :=
    let e := residue cls.row (modP (slice b.nonce i) - a i) d
    ⟨slice b.nonce i, u.1.gn, u.2, a i, e, d + e, .made⟩
  have l : mean (exactBlock cls.row a) Ψ = mean (unif Proof.Block) fun b =>
      mean (each 4 fun i => (unif (Coin × Fp)).bind fun u => (exact cls.row).map (one b i u)) Ψ := by
    rw [exactBlock, mean_bind, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [Core.Late.mean_each_two, Core.unif_each]
    exact congrArg _ (funext fun u => mean_map ..)
  have e : (mean (made a) fun τ => mean (each 4 fun k => unseen cls.row s A k (τ k)) Ψ) = mean (unif Proof.Block) fun b =>
      mean (each 4 fun i => (unif (Both Fp)).bind fun e => unseen cls.row s A i (blank (slice b.nonce i) (a i) e)) Ψ := by
    rw [made, mean_map, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [Core.each_bind, mean_bind, Core.unif_each]
    rfl
  rw [l, e, ← mean_mul]
  refine mean_mono _ fun b _ => mean_each_le (fun i F => ?_) Ψ
  rw [mean_bind, mean_bind]
  calc _ ≤ mean (unif (Coin × Fp)) fun u => _ := mean_mono _ fun u _ => (mean_map ..).trans_le
        (exact_try (slice b.nonce i) (a i) G i fun e y => F ⟨slice b.nonce i, u.1.gn, u.2, a i, e, y, .made⟩)
    _ = _ := by
      rw [mean_mul, mean_comm]
      refine congrArg _ (congrArg _ (funext fun e => ?_))
      rw [mean_made F rfl, mean_comm]
      rfl
theorem exact_split (G : Good cls A) (C : Caps) (no a) : Dither.Step (unseen cls.row s A) stripped (ditherWeight C)
    (onBlock C no (exactBlock cls.row a)) (onBlock C no (made a)) :=
  step_block (exact_block s G a) (fun _ _ _ h => (unseen_support h).2) (fun _ h k => by rw [stripped, (made_blank h k).1])
    fun n m l => le_of_eq (by
      rw [ditherWeight, ditherWeight, ← pow_add, show 4 + 4 * (C.blocks - (n + 1)) = 4 * (C.blocks - n) by omega])
theorem zero_gauss (s : ℝ) : (0 : ℤ) ∈ (gauss s 0).support := by
  by_cases hs : s = 0
  · subst hs
    have top : (∑' x : ℤ, ENNReal.ofReal (Real.exp (-((x : ℝ) - 0) ^ 2 / (2 * (0 : ℝ) ^ 2)))) = ⊤ := by
      simp
    rw [gauss, dif_neg fun h => h.2 top]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · rw [PMF.mem_support_iff, Gauss.gauss_apply hs]
    have : 0 < Gauss.theta s 0 := by
      have := Gauss.theta_pos (abs_pos.2 hs) 0
      simpa only [Gauss.theta, Gauss.rho_abs] using this
    exact (ENNReal.ofReal_pos.2 (div_pos (Gauss.rho_pos ..) this)).ne'
theorem zero_exact : (0 : Pair) ∈ (exact r).support := by
  rw [PMF.mem_support_iff, exact, IdealSigner.normal, pair_apply, each_apply, each_apply]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => zero_gauss _) (Finset.prod_ne_zero_iff.2 fun _ _ => zero_gauss _)
end MoulinMajority.Reduction.Dither
