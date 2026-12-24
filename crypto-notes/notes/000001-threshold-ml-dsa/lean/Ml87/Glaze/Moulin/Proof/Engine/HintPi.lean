import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.HintPi`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Common (gauss)
variable {κ ι α β γ : Type} [Fintype κ] [Fintype ι] {B C : κ → Type}

theorem mean_pi_apart (P : κ → PMF β) (j : κ) (f : β → ℝ≥0∞) (g : (κ → β) → ℝ≥0∞)
    (hg : ∀ y b, g (Function.update y j b) = g y) :
    mean (Subgaussian.pi P) (fun y => f (y j) * g y) = mean (P j) f * mean (Subgaussian.pi P) g := by
  have key (f : β → ℝ≥0∞) : mean (Subgaussian.pi P) (fun y => f (y j) * g y) = mean (P j) f *
      ∑' z : {k // k ≠ j} → β, (∏ k : {k // k ≠ j}, P k (z k)) *
        ⨆ b, g ((Equiv.funSplitAt j β).symm (b, z)) := by
    unfold mean
    rw [← (Equiv.funSplitAt j β).symm.tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    have h1 (b' : β) : g ((Equiv.funSplitAt j β).symm (b', z)) = g ((Equiv.funSplitAt j β).symm (b, z)) := by
      rw [← hg _ b]
      congr 1
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have : Nonempty β := ⟨b⟩
    have h2 : ∏ k : {k // k ≠ j}, P k ((Equiv.funSplitAt j β).symm (b, z) k) = ∏ k : {k // k ≠ j}, P k (z k) :=
      prod_congr rfl fun k _ => by simp [k.2]
    rw [pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, h2]
    simp only [h1, iSup_const]
    simp [mul_assoc, mul_left_comm]
  have h := key fun _ => 1
  simp only [one_mul, Base.mean_const] at h
  rw [key, h]
theorem mean_again (P : PMF α) (Q : α → PMF β) (back : β → PMF α) (h : ∀ c, ∃ K, ∀ x, P x * Q x c = K * back c x)
    (g : α → β → ℝ≥0∞) :
    mean P (fun x => mean (Q x) (g x)) = mean P fun x => mean (Q x) fun c => mean (back c) fun x' => g x' c := by
  choose K hK using h
  have key (g : α → β → ℝ≥0∞) : mean P (fun x => mean (Q x) (g x)) = ∑' c, K c * mean (back c) (g · c) := by
    simp only [mean, ← ENNReal.tsum_mul_left, ← mul_assoc, hK]
    exact ENNReal.tsum_comm
  rw [key, key]
  simp only [Base.mean_const]

def Under (c : ℝ≥0∞) (P Q : PMF β) : Prop := ∀ y, P y ≤ c * Q y
def Close (c : ℝ≥0∞) (P Q : PMF β) : Prop := Under c P Q ∧ Under c Q P
variable {c c' : ℝ≥0∞} {P Q : PMF β}
theorem Under.mean (h : Under c P Q) (g : β → ℝ≥0∞) : Common.mean P g ≤ c * Common.mean Q g := by
  simp only [Common.mean, ← ENNReal.tsum_mul_left, ← mul_assoc]
  exact ENNReal.tsum_le_tsum fun y => mul_le_mul_left (h y) _
theorem Under.map (h : Under c P Q) (f : β → γ) : Under c (P.map f) (Q.map f) := fun y => by
  rw [← mean_point, ← mean_point (Q.map f), Base.mean_map, Base.mean_map]
  exact h.mean _
theorem Under.pi {P Q : ∀ k, PMF (B k)} (h : ∀ k, Under c (P k) (Q k)) :
    Under (c ^ Fintype.card κ) (Subgaussian.pi P) (Subgaussian.pi Q) := fun y => by
  rw [pi_apply, pi_apply, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod' fun k _ => h k _
theorem Close.map (h : Close c P Q) (f : β → γ) : Close c (P.map f) (Q.map f) := ⟨h.1.map f, h.2.map f⟩
theorem Close.pi {P Q : ∀ k, PMF (B k)} (h : ∀ k, Close c (P k) (Q k)) :
    Close (c ^ Fintype.card κ) (Subgaussian.pi P) (Subgaussian.pi Q) := ⟨.pi fun k => (h k).1, .pi fun k => (h k).2⟩
theorem close_of_shape {lo hi : ℝ} (hlo : 0 < lo) (K : ℝ≥0∞)
    (h : ∀ y, .ofReal lo * (K * Q y) ≤ P y ∧ P y ≤ .ofReal hi * (K * Q y)) : Close (.ofReal (hi / lo)) P Q := by
  have h0 : ENNReal.ofReal lo ≠ 0 := by simpa using hlo
  have h1 : ENNReal.ofReal lo * K ≤ 1 := by
    simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using ENNReal.tsum_le_tsum fun y => (h y).1
  have h2 : 1 ≤ ENNReal.ofReal hi * K := by
    simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using ENNReal.tsum_le_tsum fun y => (h y).2
  have h3 : ENNReal.ofReal hi = .ofReal (hi / lo) * .ofReal lo := by
    rw [ENNReal.ofReal_div_of_pos hlo, ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top]
  refine ⟨fun y => (h y).2.trans ?_, fun y => ?_⟩
  · rw [h3, mul_assoc, ← mul_assoc _ K]
    exact mul_le_mul_right (mul_le_of_le_one_left' h1) _
  · calc Q y ≤ ENNReal.ofReal hi * K * Q y := le_mul_of_one_le_left' h2
      _ = .ofReal (hi / lo) * (.ofReal lo * (K * Q y)) := by rw [h3]; ring
      _ ≤ _ := mul_le_mul_right (h y).1 _

def fine (s : ℝ) : PMF ℝ := (gauss (2 ^ 160 * s) 0).map fun z : ℤ => (z : ℝ) / 2 ^ 160
def upto (a : ℕ) : PMF ℤ := (PMF.uniformOfFintype (Fin (a - 1 + 1))).map fun i => (i.val : ℤ)
def spreadOf (s : ℝ) : ℝ := (1 + Gauss.delta s) / (1 - Gauss.delta s)
end Moulin.Engine.Hint
