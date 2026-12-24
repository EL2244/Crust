import Rime.Mldsa87.Proof.Lemmas.Part3HintFresh
import Rime.Mldsa87.Proof.Lemmas.RareRows
import Rime.Mldsa87.Proof.Lemmas.Spec
import Rime.Proof.Lemmas.Gaussian.HintGoodNum
open Rime.Lemmas.GaussianHints Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Rime.Mldsa87
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind Ex_add Ex_mono)
open Rime.Lemmas.OneRound.Tok (unif)

theorem unif_eq {α : Type} (i j : Fintype α) [Nonempty α] :
    @PMF.uniformOfFintype α i _ = @PMF.uniformOfFintype α j _ := by cases Subsingleton.elim i j; rfl
theorem prA_eq (E : Mat → Prop) : Ex (unif Mat) (fun A => ind (E A)) = prA 8 7 E :=
  congrArg (Ex · fun A => ind (E A)) (unif_eq _ _)
theorem smooth_rare {V : ℝ} (hV : 7000000 ≤ V) :
    Ex (unif Mat) (fun A => ind (¬ Smooth √(32 * V / 2) √(V / 2) (2 ^ (-400 : ℤ)) A)) ≤ 2⁻¹ ^ 3800 := by
  have e1 : √(112000000 : ℝ) ^ 2 = ((112000000 : ℚ) : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have e2 : √(3500000 : ℝ) ^ 2 = ((3500000 : ℚ) : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h := Good.share_of_cert (k := 8) (l := 7) (s1 := √(32 * V / 2)) (s2 := √(V / 2)) (by positivity)
    (by positivity) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith)) e1 e2 rows₁_ok rows₂_ok rows_total
    (a := 3800) (b := 400) (by norm_num)
  exact (prA_eq _).trans_le h
theorem rare_from {V : ℝ} (hV : 7000000 ≤ V) : Ex (unif Mat) (fun A => ind (¬ Good V A)) ≤ 2⁻¹ ^ 3799 := by
  have h2 : Ex (unif Mat) (fun A => ind (¬ FreshA A)) ≤ 2⁻¹ ^ 3800 :=
    (prA_eq _).trans_le fresh_holds.1
  calc _ ≤ Ex (unif Mat) fun A => ind (¬ Smooth √(32 * V / 2) √(V / 2) (2 ^ (-400 : ℤ)) A) +
        ind (¬ FreshA A) := Ex_mono _ fun A => by
          unfold Good ind
          by_cases a : Smooth √(32 * V / 2) √(V / 2) (2 ^ (-400 : ℤ)) A <;> by_cases b : FreshA A <;>
            simp [*]
    _ ≤ 2⁻¹ ^ 3800 + 2⁻¹ ^ 3800 := by rw [Ex_add]; exact add_le_add (smooth_rare hV) h2
    _ = 2⁻¹ ^ 3799 := by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
theorem rare : Rare := fun _ hV => rare_from hV
end Rime.Lemmas.OneRound.Lat
