import Common.Tools.Prog
import Moulin.Proof.Chain.Plan
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
open Common Common.Hop
noncomputable section
namespace Moulin.Proof.Trees
open Classical MeasureTheory ProbabilityTheory Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
open scoped ENNReal

inductive Tree (M O : Type) [MeasurableSpace O] : Type
  | leaf (b : Bool)
  | node (m : M) (κ : O → PMF ℕ) (hκ : ∀ n, Measurable fun o => κ o n) (k : ℕ → Tree M O)

namespace Tree
variable {M O : Type} [MeasurableSpace O] (ϱ : M → Measure O)

def val : Tree M O → ℝ≥0∞
  | leaf b => indB b
  | node m κ _ k => ∫⁻ o, ∑' n, κ o n * val (k n) ∂ϱ m
def won : Tree M O → ℝ≥0∞
  | leaf b => indB b
  | node .. => 0
def valT : ℕ → Tree M O → ℝ≥0∞
  | 0, t => t.won
  | _ + 1, leaf b => indB b
  | T + 1, node m κ _ k => ∫⁻ o, ∑' n, κ o n * valT T (k n) ∂ϱ m

variable {ϱ}
theorem valT_leaf (T : ℕ) (b : Bool) : valT ϱ T (leaf b : Tree M O) = indB b := by
  cases T <;> rfl
theorem meas_sum {N : Type} [Countable N] {κ : O → PMF N} (hκ : ∀ n, Measurable fun o => κ o n) (c : N → ℝ≥0∞) :
    Measurable fun o => ∑' n, κ o n * c n :=
  Measurable.tsum fun n => (hκ n).mul_const _
theorem valT_succ_le (t : Tree M O) (T : ℕ) : valT ϱ T t ≤ valT ϱ (T + 1) t := by
  induction T generalizing t with
  | zero =>
    cases t with
    | leaf b => exact le_rfl
    | node m κ hκ k => exact zero_le
  | succ T ih =>
    cases t with
    | leaf b => rw [valT_leaf, valT_leaf]
    | node m κ hκ k => exact lintegral_mono fun o => ENNReal.tsum_le_tsum fun n => mul_le_mul_right (ih (k n)) _
theorem valT_mono (t : Tree M O) : Monotone fun T => valT ϱ T t :=
  monotone_nat_of_le_succ (valT_succ_le t)
theorem tsum_iSup {N : Type} {g : ℕ → N → ℝ≥0∞} (hg : ∀ n, Monotone fun T => g T n) :
    ∑' n, ⨆ T, g T n = ⨆ T, ∑' n, g T n := by
  let : MeasurableSpace N := ⊤
  have : DiscreteMeasurableSpace N := ⟨fun _ => trivial⟩
  calc ∑' n, ⨆ T, g T n = ∫⁻ n, ⨆ T, g T n ∂Measure.count := (lintegral_count _).symm
    _ = ⨆ T, ∫⁻ n, g T n ∂Measure.count :=
        lintegral_iSup (fun T => Measurable.of_discrete) (fun a b h n => hg n h)
    _ = ⨆ T, ∑' n, g T n := by simp only [lintegral_count]
theorem val_eq (t : Tree M O) : val ϱ t = ⨆ T, valT ϱ T t := by
  induction t with
  | leaf b => simp only [valT_leaf, iSup_const]; rfl
  | node m κ hκ k ih =>
    have h1 : val ϱ (node m κ hκ k) = ∫⁻ o, ⨆ T, ∑' n, κ o n * valT ϱ T (k n) ∂ϱ m := by
      refine lintegral_congr fun o => ?_
      simp only [ih, ENNReal.mul_iSup]
      exact tsum_iSup fun n a b h => mul_le_mul_right (valT_mono (k n) h) _
    rw [h1, lintegral_iSup (fun T => meas_sum hκ _)
      (fun a b h o => ENNReal.tsum_le_tsum fun n => mul_le_mul_right (valT_mono (k n) h) _)]
    refine le_antisymm (iSup_le fun T => le_iSup_of_le (T + 1) le_rfl) (iSup_le fun T => ?_)
    cases T with
    | zero => exact zero_le
    | succ T => exact le_iSup_of_le T le_rfl
theorem valT_le_val (t : Tree M O) (T : ℕ) : valT ϱ T t ≤ val ϱ t := by
  rw [val_eq t]; exact le_iSup (fun T => valT ϱ T t) T
end Tree

variable {β J V ι : Type} [DecidableEq β] [DecidableEq J]
def grow (m : Move β J V) (U : Finset (β × J)) : Finset (β × J) :=
  match (m : Option (β × J × V)) with
  | none => U
  | some x => insert (x.1, x.2.1) U
def Fit (M : ℕ) : Finset (β × J) → Tree (Move β J V) (Obs ι) → Prop
  | U, .leaf _ => U.card ≤ M
  | U, .node m _ _ k => U.card ≤ M ∧ (∀ B j a, m = (some (B, j, a) : Option (β × J × V)) → (B, j) ∉ U) ∧
      ∀ n, Fit M (grow m U) (k n)

variable {Y N : Type} [MeasurableSpace Y] [Inhabited N] [Countable N] (ν : Measure Y) [IsProbabilityMeasure ν]
  {K : Y → PMF N}
theorem mix_apply (hK : ∀ b, Measurable fun y => K y b) (b : N) : Chain.mix ν K b = ∫⁻ y, K y b ∂ν := by
  have h : ∑' b, ∫⁻ y, K y b ∂ν = 1 := by
    rw [← lintegral_tsum fun b => (hK b).aemeasurable]; simp [PMF.tsum_coe]
  exact congrArg (fun p : PMF N => p b) (dif_pos h)
theorem avg_mix (hK : ∀ b, Measurable fun y => K y b) (φ : N → ℝ≥0∞) :
    Common.avg (Chain.mix ν K) φ = ∫⁻ y, Common.avg (K y) φ ∂ν := by
  simp only [Common.avg, mix_apply ν hK]
  rw [lintegral_tsum fun b => ((hK b).mul_const _).aemeasurable]
  exact tsum_congr fun b => (lintegral_mul_const _ (hK b)).symm
end Moulin.Proof.Trees
