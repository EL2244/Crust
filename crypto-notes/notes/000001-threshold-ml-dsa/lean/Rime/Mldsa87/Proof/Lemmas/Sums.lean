import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Mldsa87.Proof.Lemmas.Part3HintEasyOpen
import Rime.Mldsa87.Proof.Lemmas.Spec
import Rime.Proof.Lemmas.Gaussian.HintEasyConvB
open Rime.Lemmas.GaussianHints Rime.Lemmas.Hints Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Function Rime.Mldsa87
open scoped ENNReal
open Common (Vec Fq)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw mass openW)
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.GaussianHints (Within Flat)
open Rime.Lemmas.Ring (Ix blk)
open Rime.Constants (map_inj_apply map_equiv_apply)

theorem gauss_map {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) : (gauss₂ s₁ s₂).map ix = DG (blk 8 7 s₁ s₂) 0 := by
  have h := gaussAt_map h₁ h₂ 0
  rwa [ix_zero] at h
theorem Within.mono {α : Type} {F F' : ℝ≥0∞} {p q : PMF α} (h : GaussianHints.Within F p q) (hF : F ≤ F') : GaussianHints.Within F' p q :=
  fun a => ⟨(h a).1.trans (by gcongr), (h a).2.trans (by gcongr)⟩
theorem conv_cost : (Fintype.card (Ix 8 7) : ℝ) * (4.01 * delta 2) ≤ 2 ^ (-98.5 : ℝ) := by
  have h := delta_two_le
  have e : (2 : ℝ) ^ (-98.5 : ℝ) = 2 ^ (14.4 : ℝ) * 2 ^ (-(112.9 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h14 : (2 : ℝ) ^ (14 : ℝ) ≤ 2 ^ (14.4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have e14 : (2 : ℝ) ^ (14 : ℝ) = 16384 := by norm_num
  have hp : (0 : ℝ) < 2 ^ (-(112.9 : ℝ)) := by positivity
  rw [Ring.card_Ix, e]
  push_cast
  nlinarith

theorem sums : Sums := by
  intro S₁ S₂ P₁ P₂ hS₁ hS₂ hP₁ hP₂ c₁ c₂
  have s (x : ℝ) (h : 0 < x) : 0 < √x := Real.sqrt_pos.2 h
  have room {S P : ℝ} (hS : 0 < S) (hP : 0 < P) (c : 4 * (S + P) ≤ S * P) : 2 ≤ √S * √P / √(√S ^ 2 + √P ^ 2) := by
    rw [Real.sq_sqrt hS.le, Real.sq_sqrt hP.le, le_div_iff₀ (s _ (by positivity)), ← Real.sqrt_mul hS.le,
      show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt c
  have h := convB_holds (Ix 8 7) (blk 8 7 √S₁ √S₂) (blk 8 7 √P₁ √P₂) 0 0 2 le_rfl
    (fun i => ⟨Ring.blk_pos (s _ hS₁) (s _ hS₂) i, Ring.blk_pos (s _ hP₁) (s _ hP₂) i⟩)
    (fun i => by rcases i with i | i; exacts [room hS₁ hP₁ c₁, room hS₂ hP₂ c₂])
  have w : (fun i => √(blk 8 7 √S₁ √S₂ i ^ 2 + blk 8 7 √P₁ √P₂ i ^ 2)) = blk 8 7 √(S₁ + P₁) √(S₂ + P₂) := by
    funext i
    rcases i with i | i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> rw [Real.sq_sqrt, Real.sq_sqrt] <;> positivity
  have law : ((gauss₂ √S₁ √S₂).bind fun r => (gauss₂ √P₁ √P₂).map (r + ·)).map ix =
      (prodPMF (DG (blk 8 7 √S₁ √S₂) 0) (DG (blk 8 7 √P₁ √P₂) 0)).map fun w => w.1 + w.2 := by
    rw [← gauss_map (s _ hS₁) (s _ hS₂), ← gauss_map (s _ hP₁) (s _ hP₂), prodPMF, PMF.bind_map, PMF.map_bind,
      PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [PMF.map_comp, Function.comp_def, ix_add]
  rw [w, add_zero, ← law, ← gauss_map (s _ (by positivity)) (s _ (by positivity))] at h
  refine Within.mono (fun x => ?_) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 conv_cost))
  have hx := h (ix x)
  rw [map_inj_apply ix.injective, map_inj_apply ix.injective] at hx
  exact ⟨hx.2, hx.1⟩

theorem flat_image {s₁ s₂ t₁ t₂ ε : ℝ} {A : Mat} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (g₁ : s₁ ≤ t₁) (g₂ : s₂ ≤ t₂) (e0 : 0 ≤ ε)
    (e1 : ε < 1) (hA : Smooth s₁ s₂ ε A) :
    Flat (gauss₂ t₁ t₂) (image A) (ENNReal.ofReal (Renyi.Resp.e1 ε)) := by
  have h := flatFacts_holds.1 (Ix 8 7) _ (abar A) (blk 8 7 s₁ s₂) (blk 8 7 t₁ t₂) 0 ε
    (Ring.Abar_surjective (k := 8) (l := 7) A) (fun i => by rcases i with i | i; exacts [⟨h₁, g₁⟩, ⟨h₂, g₂⟩]) e0 e1 hA
  have e (w : Vec 8 Fq) : (gauss₂ t₁ t₂).map (image A) w = (DG (blk 8 7 t₁ t₂) 0).map (abar A) (vq w) := by
    rw [← gauss_map (h₁.trans_le g₁) (h₂.trans_le g₂), PMF.map_comp, ← map_inj_apply vq.injective, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _ _) (funext fun x => vq_image A x)
  intro x x'
  rw [e, e]
  exact h _ _
theorem within_cell {Ω X D : Type} [AddCommGroup X] [Fintype X] {P : PMF Ω} {φ : Ω → X} {e : ℝ≥0∞} (hf : Flat P φ e)
    (Round : X → D) (o : X) : GaussianHints.Within e (P.map fun r => Round (φ r + o)) (cellLaw Round) := fun d => by
  have h := mass_cell (fun _ : Unit => -o) Round hf d ()
  have m : mass P φ (fun _ : Unit => -o) Round d () = (P.map fun r => Round (φ r + o)) d := by
    rw [PMF.map_apply, mass]
    refine tsum_congr fun r => ?_
    simp only [openW, sub_neg_eq_add, eq_comm]
  rwa [m] at h

theorem spreads : Spreads := by
  intro V A o hV hA
  refine within_cell (flat_image (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith)) (by positivity) ?_ hA.1) _ o
  exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
end Rime.Lemmas.OneRound.Lat
