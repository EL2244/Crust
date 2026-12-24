import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Mldsa87.Proof.Commitments.Plan
import Rime.Mldsa87.Proof.Lemmas.TokenInd
import Rime.Mldsa87.Proof.MarkMix
open Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply)

section general
variable {E Ω : Type} [Fintype E]
theorem grows_weighted (p : PMF Ω) (g : Ω → ℝ≥0∞) (f : Ω → (E → Bool) → ℝ≥0∞) (hg : ∀ w, g w ≤ 1)
    (hf : ∀ w b, f w b ≤ 1) {c : ℝ} (h : ∀ w, g w ≠ 0 → Mark.Grows (fun b => (f w b).toReal) c) :
    Mark.Grows (fun b => (Ex p fun w => g w * f w b).toReal) c := by
  have ha : ∑' w, p w * g w ≤ 1 := Ex_le_const p hg
  have hv : ∀ w b, (f w b).toReal ∈ Set.Icc (0 : ℝ) 1 := fun w b =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf w b)⟩
  have e : (fun b => (Ex p fun w => g w * f w b).toReal) = fun b => ∑' w, (p w * g w).toReal * (f w b).toReal := by
    funext b
    rw [Ex, ENNReal.tsum_toReal_eq fun w => ENNReal.mul_ne_top (p.apply_ne_top w) (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hg w)) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf w b)))]
    exact tsum_congr fun w => by rw [← mul_assoc, ENNReal.toReal_mul]
  rw [e]
  exact (Mark.mixes E Ω (fun w => p w * g w) (fun w b => (f w b).toReal) ha hv).1 c
    fun w hw => h w (right_ne_zero_of_mul hw)
theorem grows_Ex (p : PMF Ω) (f : Ω → (E → Bool) → ℝ≥0∞) (hf : ∀ w b, f w b ≤ 1) {c : ℝ}
    (h : ∀ w, Mark.Grows (fun b => (f w b).toReal) c) : Mark.Grows (fun b => (Ex p fun w => f w b).toReal) c := by
  simpa using grows_weighted p (fun _ => 1) f (fun _ => le_rfl) hf fun w _ => h w
theorem bias_toReal {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (b : Bool) : (bias z b).toReal = if b then z else 1 - z := by
  have hz : ENNReal.ofReal z ≤ 1 := ENNReal.ofReal_le_one.2 h1
  cases b
  · simp [bias, coin, min_eq_left hz, ENNReal.toReal_sub_of_le hz, h0]
  · simp [bias, coin, min_eq_left hz, h0]
theorem rate_eq (f : (E → Bool) → ℝ≥0∞) (hf : ∀ b, f b ≤ 1) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    Mark.rate (fun b => (f b).toReal) z = (Ex (piPMF fun _ => bias z) f).toReal := by
  rw [Ex, tsum_fintype, ENNReal.toReal_sum fun b _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ b)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hf b)), Mark.rate]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.toReal_mul, piPMF_apply, ENNReal.toReal_prod, mul_comm]
  simp only [bias_toReal h0 h1]
theorem slope_eq [DecidableEq E] (f : (E → Bool) → ℝ≥0∞) (hf : ∀ b, f b ≤ 1) (h0 : f (fun _ => false) = 0) :
    Mark.slope (fun b => (f b).toReal) = (∑ x, f fun y => decide (y = x)).toReal := by
  rw [ENNReal.toReal_sum fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hf _), Mark.slope]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [h0, ENNReal.toReal_zero, sub_zero]
  congr 2
  funext y
  exact decide_eq_decide.2 Iff.rfl
end general

variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M]
theorem oneHit_le_one {V : Table n M U Y X Hn Dm Dt} (h : ∀ ts, ∑ a, V ts a ≤ 1) (sh w b) : oneHit V sh w b ≤ 1 :=
  (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right' (ind_le_one _)).trans (h _)
theorem oneHit_none (V : Table n M U Y X Hn Dm Dt) (sh w) : oneHit V sh w (fun _ => false) = 0 :=
  Finset.sum_eq_zero fun a _ => by simp [ind, ExistsUnique]

variable [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)
omit [Fintype Dm] [Inhabited X] [Inhabited Gf] in
theorem marked_le_one (hF : H.Fine) (A : 𝒜) (J : Challenge n Rm U Dm Hn) (κ b) : H.marked A J κ b ≤ 1 :=
  Ex_le_const _ fun _ => Ex_le_const _ fun _ => Ex_le_const _ fun _ => Ex_le_const _ fun _ =>
    oneHit_le_one (hF.sound A).mass _ _ _
omit [Fintype Dm] [Inhabited X] [Inhabited Gf] in
theorem marked_none (A : 𝒜) (J : Challenge n Rm U Dm Hn) (κ) : H.marked A J κ (fun _ => false) = 0 := by
  simp only [marked, oneHit_none, Ex_const]
omit [Fintype Dm] [Inhabited X] [Inhabited Gf] in
theorem marked_grows (hF : H.Fine) {c : ℝ} (A : 𝒜) (hM : Marks (H.V A) c) (J : Challenge n Rm U Dm Hn) (κ) :
    Mark.Grows (fun b => (H.marked A J κ b).toReal) c := by
  have h1 := fun sh w b => oneHit_le_one (hF.sound A).mass sh w b
  refine grows_Ex _ _ (fun _ _ => Ex_le_const _ fun _ => Ex_le_const _ fun _ => Ex_le_const _ fun _ => h1 _ _ _)
    fun sh => ?_
  refine grows_Ex _ _ (fun _ _ => Ex_le_const _ fun _ => Ex_le_const _ fun _ => h1 _ _ _) fun q => ?_
  refine grows_Ex _ _ (fun _ _ => Ex_le_const _ fun _ => h1 _ _ _) fun p => ?_
  exact grows_Ex _ _ (fun _ _ => h1 _ _ _) fun w => hM sh w

omit [Fintype Dm] [Inhabited X] [Inhabited Gf] in
theorem rates : H.Rates := by
  intro hF c hM J κ v
  have h1 : ∀ A b, ind (H.Good A) * H.marked A (J A) κ b ≤ 1 := fun A b =>
    (ind_mul_le _ _).trans (H.marked_le_one hF A _ κ b)
  have h0 : (Ex H.ν fun A => ind (H.Good A) * H.marked A (J A) κ fun _ => false) = 0 := by
    simp only [marked_none, mul_zero, Ex_const]
  refine ⟨?_, ?_, ?_, fun z z0 z1 => ?_, fun A z => Ex_le_const _ (H.marked_le_one hF A _ κ), fun A => ?_⟩
  · refine grows_weighted H.ν _ (fun A => H.marked A (J A) κ) (fun _ => ind_le_one _)
      (fun A => H.marked_le_one hF A _ κ) fun A hA => H.marked_grows hF A (hM A ?_) _ κ
    by_contra hG
    exact hA (ind_false hG)
  · simp only [v, h0, ENNReal.toReal_zero]
  · rw [slope_eq (fun b => Ex H.ν fun A => ind (H.Good A) * H.marked A (J A) κ b) (fun b => Ex_le_const _ (h1 · b)) h0,
      ← Ex_sum]
    simp only [singles, Finset.mul_sum]
  · rw [rate_eq (fun b => Ex H.ν fun A => ind (H.Good A) * H.marked A (J A) κ b) (fun b => Ex_le_const _ (h1 · b)) z0 z1,
      Ex_comm]
    simp only [testA, Ex_mul_left]
  · have h : H.singles A (J A) κ ≤ Fintype.card (Fin n × M) :=
      (Finset.sum_le_sum fun _ _ => H.marked_le_one hF A _ κ _).trans (by simp)
    exact ⟨ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h, h⟩
end Hop
end Rime.Lemmas.OneRound.Tok
