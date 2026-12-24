import Graupel.Flat.Proof.Fresh.Defer
import Graupel.Flat.Proof.Plan.Lower
import Graupel.Proof.SignCoreLaw
import Common.Tools.Given
import Common.Tools.Encoding
/-! # Flat Graupel: given the masked w, no input of H is likely to be ranked for the true key -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Smooth phi image_le phi_eq)
open Graupel.Proof.Figures (gaussAt)
open Graupel.Proof.Signer.W.Chain.Dither (total count count_ne_zero count_ne_top unif_w gaussAt_normal tsum_fibres total_near)
open scoped ENNReal
attribute [local irreducible] bestOffset offsetPoint

section
variable {α β : Type} (J : PMF (α × β))
/-- The second part of a pair, given the first. -/
def behind (a : α) : PMF β := (given J (·.1 = a)).map (·.2)
theorem mul_behind (a : α) (φ : β → ℝ≥0∞) :
    J.map (·.1) a * mean (behind J a) φ = mean J fun z => ind (z.1 = a) * φ z.2 := by
  simp only [ind, ite_mul, one_mul, zero_mul]
  rw [behind, mean_map, ← mul_mean_given J (·.1 = a) fun z => φ z.2, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]; rfl
theorem bind_behind : (J.map (·.1)).bind (fun a => (behind J a).map (a, ·)) = J := ext_mean fun φ => by
  rw [mean_bind, mean]
  simp only [mean_map, mul_behind]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single y.1 fun v hv => by rw [ind_neg hv.symm, zero_mul], ind_pos rfl, one_mul]
end

theorem le_image {A : Mat} {dev : ℝ × ℝ} (G : Smooth A) (h : Rejection.WideEnough dev) (μ : RealPair) (w : Vec 6 Fq) :
    unif (Vec 6 Fq) w ≤ .ofReal phi * (gaussAt dev.1 dev.2 μ).map (image A) w := by
  obtain ⟨c, e⟩ := gaussAt_normal h.pos.1 h.pos.2 μ
  have near := total_near (f₁ := 7884) (f₂ := 1314) G (by norm_num) (by norm_num) h.1 h.2 μ
  have inv (x : ℝ≥0∞) : x = count⁻¹ * (count * x) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel count_ne_zero count_ne_top, one_mul]
  have all : ∑' y, Proof.Signer.W.Chain.Dither.normal dev.1 dev.2 μ y ≤ .ofReal (1 + 1 / 2 ^ 240) := calc
    _ = ∑' w, total dev.1 dev.2 A μ w := tsum_fibres (image A) _
    _ ≤ ∑' w, unif (Vec 6 Fq) w * .ofReal (1 + 1 / 2 ^ 240) := ENNReal.tsum_le_tsum fun w => by
      rw [unif_w, inv (total ..)]; exact mul_le_mul_right (near w).2 _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have one : c * ∑' y, Proof.Signer.W.Chain.Dither.normal dev.1 dev.2 μ y = 1 := by
    rw [← ENNReal.tsum_mul_left, ← (gaussAt dev.1 dev.2 μ).tsum_coe]; exact tsum_congr fun y => (e y).symm
  have large : 1 ≤ c * .ofReal (1 + 1 / 2 ^ 240) := one.ge.trans (mul_le_mul_right all c)
  have sum : (gaussAt dev.1 dev.2 μ).map (image A) w = c * total dev.1 dev.2 A μ w := by
    rw [PMF.map_apply, total, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    by_cases u : image A y = w
    · rw [if_pos u, if_pos u.symm, e]
    · rw [if_neg u, if_neg (Ne.symm u), mul_zero]
  have low : 1 ≤ (ENNReal.ofReal (1 - 1 / 2 ^ 240))⁻¹ * (count * total dev.1 dev.2 A μ w) :=
    (ENNReal.inv_mul_cancel (by simp; norm_num) ENNReal.ofReal_ne_top).ge.trans (mul_le_mul_right (near w).1 _)
  rw [sum, inv (total ..), phi_eq, unif_w]
  refine le_trans (le_mul_of_one_le_right' (one_le_mul large low)) (le_of_eq ?_)
  ac_rfl

variable (G : Given) (x : Fix) (b : PlainBlock)
/-- The reply to fix with the data of the attempt. -/
def joint : PMF (Vec 6 Fq × Try) := gateKeys.bind fun gk => (dither G x b gk).map fun y =>
  (image G.A y + wMask G.wMatrix gk, { τ := x.τ, block := b, gk := gk, y := y })
/-- The reply first, with the distribution of the data given the reply. -/
def ahead : PMF (Vec 6 Fq × Slot Try) :=
  ((joint G x b).map (·.1)).map fun w => (w, { τ := x.τ, gk := 0 }, behind (joint G x b) w)
theorem ahead_split : joint G x b = (ahead G x b).bind fun y => y.2.2.map (y.1, ·) := by
  rw [ahead, PMF.bind_map]; exact (bind_behind _).symm
theorem mean_joint (w : Vec 6 Fq) (φ : GateKey → ℝ≥0∞) : mean (joint G x b) (fun z => ind (z.1 = w) * φ z.2.gk) =
    mean gateKeys fun gk => (dither G x b gk).map (image G.A) (w - wMask G.wMatrix gk) * φ gk := by
  rw [joint, mean_bind]
  refine congrArg _ (funext fun gk => ?_)
  rw [mean_map, ← mean_ind_eq, mean_map, ← mean_mul_const]
  refine congrArg _ (funext fun y => ?_)
  simp only [eq_sub_iff_add_eq]
variable {G} (S : Smooth G.A)
include S
theorem behind_le (w : Vec 6 Fq) (φ : GateKey → ℝ≥0∞) :
    mean (behind (joint G x b) w) (fun d => φ d.gk) ≤ .ofReal phi * (.ofReal phi * mean gateKeys φ) := by
  have up : (joint G x b).map (·.1) w * mean (behind (joint G x b) w) (fun d => φ d.gk) ≤
      .ofReal phi * count⁻¹ * mean gateKeys φ := by
    rw [mul_behind, mean_joint, ← mean_mul]
    exact mean_mono _ fun gk _ => mul_le_mul_left ((image_le S x.wide _ _).trans_eq (by rw [unif_w])) _
  have low : count⁻¹ ≤ .ofReal phi * (joint G x b).map (·.1) w := by
    have := mul_behind (joint G x b) w fun _ => 1
    rw [mean_const, mul_one] at this
    rw [this, mean_joint G x b w fun _ => 1, ← mean_mul]
    exact le_mean _ fun gk _ => by rw [mul_one, ← unif_w]; exact le_image S x.wide _ _
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 count_ne_top) (ENNReal.inv_ne_top.2 count_ne_zero)).1 ?_
  refine (mul_le_mul_left low _).trans ((mul_assoc ..).le.trans ((mul_le_mul_right up _).trans (le_of_eq ?_)))
  ac_rfl
omit S
/-- An input of H is ranked for at most one key at each offset. -/
theorem caught (P : Parting G.wMatrix) (μ : Bytes) (W : Rounded) (y : Bytes) :
    {gk | ∃ j, points G μ W gk j = y}.encard ≤ (8192 : ℕ) := by
  let off (gk : GateKey) : Fin 8192 :=
    if h : ∃ j, points G μ W gk j = y then bestOffset G.A (unmasked G.wMatrix W gk) h.choose else 0
  have at' (gk) (h : ∃ j, points G μ W gk j = y) :
      μ ++ w1Encode (roundedHigh (offsetPoint G.A (unmasked G.wMatrix W gk) (off gk))) = y := by
    simp only [off, dif_pos h]; exact h.choose_spec
  refine (Set.encard_le_encard_of_injOn (f := off) (Set.mapsTo_univ _ _) fun gk h gk' h' e => ?_).trans_eq (by simp)
  refine P G.A W (off gk) gk gk' (w1Encode_injective (List.append_cancel_left ((at' gk h).trans ?_)))
  rw [e]; exact (at' gk' h').symm
def eKey : ℝ := 1 / 2 ^ 385
theorem eKey_ge : ENNReal.ofReal phi * (.ofReal phi * ((8192 : ℕ) * .ofReal (2 ^ (-398.5 : ℝ)))) ≤ .ofReal eKey := by
  have p0 := Proof.Sign.phi_nonneg
  have p1 : phi ≤ 1.1 := by rw [phi, div_le_iff₀ (by norm_num)]; norm_num
  have r : (2 : ℝ) ^ (-398.5 : ℝ) ≤ 0.75 / 2 ^ 398 := by
    have : (2 : ℝ) ^ (-398.5 : ℝ) = (2 ^ (-0.5 : ℝ)) / 2 ^ 398 := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul p0, ← ENNReal.ofReal_mul p0]
  refine ENNReal.ofReal_le_ofReal (le_trans (b := (1.1 : ℝ) * (1.1 * (((8192 : ℕ) : ℝ) * (0.75 / 2 ^ 398)))) (by gcongr) ?_)
  rw [eKey, show (2 : ℝ) ^ 398 = 2 ^ 385 * 8192 by rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, ← pow_add]]
  have : (0 : ℝ) < 2 ^ 385 := by positivity
  generalize (2 : ℝ) ^ 385 = N at *
  field_simp; norm_num
/-- No input of H is ranked for the key of the drawn data with chance above eKey. -/
def Roomy (G : Given) (p : PMF Try) : Prop := ∀ μ W y, mean p (fun d => ind (∃ j, points G μ W d.gk j = y)) ≤ .ofReal eKey
theorem roomy_ahead (sp : Spread) (S : Smooth G.A) (P : Parting G.wMatrix) : ∀ r ∈ (ahead G x b).support, Roomy G r.2.2 := by
  intro r hr μ W y
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine (behind_le x b S w fun gk => ind (∃ j, points G μ W gk j = y)).trans (le_trans ?_ eKey_ge)
  exact mul_le_mul_right (mul_le_mul_right (mean_ind_mem_le gateKeys sp _ _ (caught P μ W y)) _) _
end Graupel.Flat.Signer.Anew
