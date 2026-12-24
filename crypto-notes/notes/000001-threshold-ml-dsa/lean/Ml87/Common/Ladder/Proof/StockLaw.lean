import Ml87.Common.Ladder.Statement.Forgery
import Ml87.Common.Regularity.Statement
import Ml87.Common.Tools.Mean
import Ml87.Common.Tools.Ring
import Ml87.Common.Tools.Rounding
import Ml87.Common.Tools.Norm
import Ml87.Common.Regularity.Proof.FourierCount
import Ml87.Common.Regularity.Proof.Plan
import Ml87.Common.Regularity.Proof.Few
import Ml87.Common.Regularity.Proof.FineSplit
import Ml87.Common.Regularity.Proof.NumPower
import Ml87.Common.Regularity.Proof.Num
import Ml87.Common.Regularity.Proof.FineEnv
import Ml87.Common.Regularity.Proof.CellsBall
-- A copy of `Common.Ladder.Proof.StockLaw` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One attempt of the stock signer: the range of the nonce, and sums over boxes -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function Regularity
open scoped ENNReal BigOperators

attribute [local irreducible] span
/-- The range of the nonce. -/
@[irreducible] def nonces : Finset (Vec 7 Fq) := Fintype.piFinset fun _ => span (-524287) 1048576
theorem mean_pi {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (lo : ℤ) (hm : m + 1 ≤ q) (g : (ι → Fq) → ℝ≥0∞) :
    ∑ v : ι → Fin (m + 1), g (fun i => ((lo + (v i).val : ℤ) : Fq)) = ∑ y ∈ Fintype.piFinset fun _ => span lo (m + 1), g y := by
  refine sum_bij (fun v _ i => ((lo + (v i).val : ℤ) : Fq)) (fun v _ => ?_) (fun v _ w _ e => ?_) (fun y hy => ?_) fun _ _ => rfl
  · exact Fintype.mem_piFinset.2 fun i => mem_span.2 ⟨_, by omega, by have := (v i).2; omega, rfl⟩
  · exact funext fun i => Fin.ext (span_injOn lo hm (by simpa using (v i).2) (by simpa using (w i).2) (congrFun e i))
  · choose j h0 h1 e using fun i => mem_span.1 (Fintype.mem_piFinset.1 hy i)
    refine ⟨fun i => ⟨(j i - lo).toNat, by have := h0 i; have := h1 i; omega⟩, mem_univ _, funext fun i => ?_⟩
    rw [e i]; congr 1; have := h0 i; simp only; omega
theorem mean_box (n : ℕ) {m : ℕ} (lo : ℤ) (hm : m + 1 ≤ q) (g : Vec n Fq → ℝ≥0∞) :
    mean (modq <$> boxInt n lo m) g = (∑ y ∈ Fintype.piFinset fun _ => span lo (m + 1), g y) / ((m + 1) ^ (n * 256) : ℕ) := by
  rw [boxInt, mean_map', mean_map', mean_unif, ← mean_pi lo hm g, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl
/-- The number of nonces. -/
@[irreducible] def count : ℕ := (1048575 + 1) ^ (7 * 256)
/-! ## Sums of indicators over a finite set -/
theorem sum_ind {α : Type} (S : Finset α) (p p' : α → Prop) [DecidablePred p'] (h : ∀ y, p y ↔ p' y) :
    ∑ y ∈ S, ind (p y) = (#{y ∈ S | p' y} : ℕ) := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [ind_congr (h y), ind]
  split_ifs <;> simp
end Common.Ladder
