import Common.Tools.Prog
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.CommitmentBox.Spec
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ}
theorem odds_le_one (p : Prog Empty Nothing Bool) : ENNReal.ofReal (odds p) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
theorem sum_gap_le (G : Given) {ι : Type} (I : Finset ι) (x : ι → ℝ) (V₁ V₂ : ℝ) (test : ι → Mat → Vec 8 Fq → ℝ≥0∞)
    (h1 : ∀ i A y, test i A y ≤ 1) (B' : Mat × Vec 8 Fq → Closed Bool)
    (hB : (∑ i ∈ I, |x i|) ≠ 0 → ∀ A y, ENNReal.ofReal (odds (B' (A, y))) = Lat.joined I x test A y) :
    |∑ i ∈ I, x i * Lat.gapOne (unif Mat) (gauss₂ √V₁ √V₂) image (test i)| ≤ (∑ i ∈ I, |x i|) * mlwe V₁ V₂ B' := by
  by_cases hs : ∑ i ∈ I, |x i| = 0
  · have z : ∀ i ∈ I, x i = 0 := fun i hi => abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).1 hs i hi)
    rw [sum_eq_zero fun i hi => by rw [z i hi, zero_mul], abs_zero, hs, zero_mul]
  rw [G.joins _ _ _ _ _ _ _ I x test h1, abs_mul, abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg (x i)), G.named]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sum_nonneg fun i _ => abs_nonneg (x i))
  congr 2; funext A y; exact (hB hs A y).symm
theorem flip_map {γ : Type} (p : PMF γ) (f : γ → Cast ρ n) (hf : ∀ a, (f a).flip = false) :
    ∀ c ∈ (p.map f).support, c.flip = false := fun c hc => by
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc; exact hf a
theorem flip_bind {γ : Type} (p : PMF γ) (k : γ → PMF (Cast ρ n)) (hk : ∀ a, ∀ c ∈ (k a).support, c.flip = false) :
    ∀ c ∈ (p.bind k).support, c.flip = false := fun c hc => by
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hc; exact hk a c h
end Rime.Mldsa87.Tokens
