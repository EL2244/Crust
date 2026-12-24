import Rime.Counted.Proof.Protocol.Four
import Rime.Counted.Proof.Protocol.Spill
import Rime.Counted.Proof.Protocol.Three
import Rime.Counted.Proof.Protocol.Two
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem step_made' (x : Caps) : Made 292000 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) (a : Run x.G)
    (r : Rime.Reply x.G) u b, named θ φ p u → InstOk a → (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, a, r)))
      (a.step p seed i r).run (maybe (both message (maybe inst))) c ((stepPrice x).at φ + 5 * b) := by
  refine ⟨byTags (.comp .fst (.comp .fst (.comp .snd (.comp .snd .snd)))) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd))))
    [.num 0, (one_made x).code, (two_made x).code, (three_made x).code, (four_made x).code] (.num 0),
    fun E φ L θ δ p seed i y r u b g₀ g₁ g => ?_, Sized.out.trans (by decide +kernel)⟩
  have e : 1 + 150 ≤ (stepPrice x).at φ ∧ onePrice.at φ + 150 ≤ (stepPrice x).at φ ∧ (twoPrice x).at φ + 150 ≤ (stepPrice x).at φ ∧
      (threePrice x).at φ + 150 ≤ (stepPrice x).at φ ∧ (fourPrice x).at φ + 150 ≤ (stepPrice x).at φ := by
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [stepPrice, onePrice, twoPrice, threePrice, fourPrice, loadPrice, piecePrice, draws, redraw, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  have z (v) : _root_.Cost.Ex E δ (textPort θ φ) v (failure : Y x.T (Message x.G × Option (Run x.G))).run (maybe (both message (maybe inst))) (.num 0) 1 :=
    Ex.optFailure.mono Sub.out le_rfl
  cases y <;> cases r <;> first
    | exact ex_miss rfl rfl (z _) (by omega)
    | exact ex_match rfl rfl rfl ((one_made x).spec E φ θ δ p seed i _ _ _ _ u b g₀ g₁ (le_pair g).2) (by omega)
    | exact ex_match rfl rfl rfl ((two_made x).spec E φ θ δ p seed i _ _ _ _ _ _ _ u b g₀ g₁ (le_pair g).2) (by omega)
    | exact ex_match rfl rfl rfl ((three_made x).spec E φ θ δ p seed i _ _ _ _ _ _ _ _ _ _ _ u b g₀ g₁ (le_pair g).2) (by omega)
    | exact ex_match rfl rfl rfl ((four_made x).spec E φ θ δ p seed i _ _ _ _ _ _ _ _ _ _ _ u g₀ g₁) (by omega)
end Rime.Counted.Protocol
