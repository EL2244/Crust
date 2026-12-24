import MoulinHelped.Counters.Blame
import MoulinHelped.Witness.Controls.JudgeSpec
/-! # The copy of the decoder in the controls ends by itself

With either flag cleared, a pass that goes on still names a further party. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset
variable {G : Setup} (keep test : Bool) (ρ : ℕ) (p : Selector G)

/-- More passes than unnamed parties all give the same verdict. -/
theorem judgeC_passes (S : List (Party G)) (x : Party G → Vals) :
    ∀ (n m : ℕ) (named : List (Party G)), (S.filter (· ∉ named)).length < n → (S.filter (· ∉ named)).length < m →
      judgeC keep test ρ p S x n named = judgeC keep test ρ p S x m named
  | 0, _, _, h, _ => by omega
  | _, 0, _, _, h => by omega
  | n + 1, m + 1, named, hn, hm => by
    simp only [judgeC]
    cases hv : misfitValue ρ x (S.filter (· ∉ named)) with
    | none => rfl
    | some v =>
      simp only [Option.elim]
      split
      · rename_i c _
        refine if_congr Iff.rfl rfl ?_
        · have lt : (S.filter (· ∉ named ++ off ρ v c (S.filter (· ∉ named)))).length < (S.filter (· ∉ named)).length := by
            obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (off_ne_nil ρ hv c)
            have e : S.filter (· ∉ named ++ off ρ v c (S.filter (· ∉ named))) = (S.filter (· ∉ named)).filter (· ∉ off ρ v c (S.filter (· ∉ named))) := by
              rw [List.filter_filter]; exact List.filter_congr fun a _ => by simp [Bool.and_comm]
            rw [e]
            exact List.length_filter_lt_length_iff_exists.2 ⟨i, (List.mem_filter.1 hi).1, by simpa using hi⟩
          exact judgeC_passes S x n m _ (by omega) (by omega)
      · rfl

/-- The passes that the selector allows are enough: each larger number gives the same verdict. -/
theorem judgeC_enough (S : List (Party G)) (x : Party G → Vals) (named : List (Party G)) (k : ℕ) :
    judgeC keep test ρ p S x (S.length + 1 + k) named = judgeC keep test ρ p S x (S.length + 1) named :=
  have := List.length_filter_le (fun i => decide (i ∉ named)) S
  judgeC_passes keep test ρ p S x _ _ named (by omega) (by omega)
end MoulinHelped.Ablation.Judge
