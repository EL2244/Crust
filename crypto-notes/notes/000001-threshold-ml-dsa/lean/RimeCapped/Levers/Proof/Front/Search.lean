import RimeCapped.Proof.Basics
import RimeCapped.Levers.Statement.Laws
/-! # The search for a piece

The search is a sum over the lists of failed draws. So the chance behind a search, times the chance that one draw passes, is the chance on one draw
that passes, with the failed draws of a second search. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common
open scoped ENNReal
variable {ρ : Row} (D : Draws ρ) {β : Type}

namespace Draws
/-- One draw of samples and of a piece. -/
def one : PMF (ρ.Samples × Option Pair) := D.samples.bind fun s => D.piece.map (s, ·)
def Passes (b : ρ.Samples × Option Pair) : Prop := ∃ x ∈ b.2, ρ.check x b.1
def Fails (b : ρ.Samples × Option Pair) : Prop := ∃ x ∈ b.2, ¬ ρ.check x b.1
/-- The sum of H over the lists of fewer than n failed draws, each with its chance. -/
def before : ℕ → (List ρ.Samples → ℝ≥0∞) → ℝ≥0∞
  | 0, _ => 0
  | n + 1, H => H [] + mean D.one fun b => ind (Fails b) * before n fun l => H (b.1 :: l)
theorem before_mean (p : PMF β) : ∀ (n : ℕ) (H : β → List ρ.Samples → ℝ≥0∞),
    (D.before n fun l => mean p (H · l)) = mean p fun c => D.before n (H c)
  | 0, _ => (mean_const _ _).symm
  | n + 1, H => by
    simp only [before, mean_add, before_mean p n fun c l => H c (_ :: l), ← mean_mul]
    rw [mean_comm]
theorem before_mul (c : ℝ≥0∞) : ∀ (n : ℕ) (H : List ρ.Samples → ℝ≥0∞), (D.before n fun l => c * H l) = c * D.before n H
  | 0, _ => (mul_zero _).symm
  | n + 1, H => by
    simp only [before, mul_add, before_mul c n fun l => H (_ :: l), ← mean_mul, mul_left_comm c]
theorem mean_search : ∀ (n : ℕ) (F : Pair → List ρ.Samples → ℝ≥0∞), mean (D.search n) (·.elim 0 fun r => F r.1 r.2) =
    D.before n fun l => mean D.one fun b => ind (Passes b) * F (b.2.getD default) (l ++ [b.1])
  | 0, _ => mean_pure' _ _
  | n + 1, F => by
    simp only [before, ← mean_add, List.nil_append, List.cons_append]
    simp only [search, one, mean_bind', mean_bind, mean_map]
    refine mean_congr _ fun s _ => mean_congr _ fun o _ => ?_
    rcases o with _ | x
    · simp [Passes, Fails]
    by_cases c : ρ.check x s
    · simp [Passes, Fails, c]
    · have := mean_search n fun x cs => F x (s :: cs)
      simp only [one, mean_bind, mean_map] at this
      rw [ind_neg (by simp [Passes, c]), ind_pos (by simp [Fails, c]), zero_mul, one_mul, zero_add, ← this, Option.elim_some, if_neg c,
        mean_map']
      exact mean_congr _ fun r _ => by cases r <;> rfl
/-- The chance that one draw passes. -/
def rate : ℝ≥0∞ := mean D.one fun b => ind (Passes b)
theorem passRate_eq : D.passRate = D.rate.toReal := by
  have := D.mean_search 1 fun _ _ => 1
  simp only [before, mul_zero, mean_const, add_zero, mul_one] at this
  rw [passRate, ← mean_ind, rate, ← this]
  exact congrArg _ (mean_congr _ fun r _ => by cases r <;> simp)
/-- The search against one draw that passes, with the failed draws of a second search. -/
theorem search_le (n : ℕ) (F : Pair → List ρ.Samples → ℝ≥0∞) : D.rate * mean (D.search n) (·.elim 0 fun r => F r.1 r.2) ≤
    mean D.laws.piece fun x => mean D.samples fun s =>
      ind (ρ.check x s) * mean (D.search n) (·.elim 0 fun r => F x (r.2.dropLast ++ [s])) := by
  have e (x s) : mean (D.search n) (·.elim 0 fun r => F x (r.2.dropLast ++ [s])) = D.rate * D.before n fun l => F x (l ++ [s]) := by
    rw [D.mean_search n fun _ cs => F x (cs.dropLast ++ [s]), ← before_mul]
    simp only [List.dropLast_concat, mean_mul_const, rate]
  rw [mean_search, D.before_mean D.one n fun b l => ind (Passes b) * F (b.2.getD default) (l ++ [b.1]), ← mean_mul, mean_comm]
  simp only [e, before_mul]
  generalize D.rate = π
  rw [one, mean_bind]
  refine mean_mono _ fun s _ => ?_
  rw [mean_map, mean_option]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left' (PMF.coe_le_one (Option.isSome <$> D.piece) true))
  rw [show D.laws.piece = sure D.piece from rfl, mul_mean_sure, ind_neg (by simp [Passes]), zero_mul, mul_zero, mul_zero, zero_add]
  exact tsum_congr fun x => by rw [mul_left_comm π, ind_congr (p' := ρ.check x s) (by simp [Passes])]; rfl
/-- If no draw can pass, the search finds nothing. -/
theorem search_zero (h : D.rate = 0) (n : ℕ) (F : Pair → List ρ.Samples → ℝ≥0∞) :
    mean (D.search n) (·.elim 0 fun r => F r.1 r.2) = 0 := by
  have z := (mean_ind_eq_zero _ _).1 h
  have e (l : List ρ.Samples) : (mean D.one fun b => ind (Passes b) * F (b.2.getD default) (l ++ [b.1])) = 0 * 0 :=
    (mean_congr _ fun b hb => by rw [ind_neg (z b hb), zero_mul, zero_mul]).trans (mean_const _ _)
  simp only [mean_search, e]
  rw [D.before_mul 0 n fun _ => 0, zero_mul]
end Draws
end RimeCapped.Levers
