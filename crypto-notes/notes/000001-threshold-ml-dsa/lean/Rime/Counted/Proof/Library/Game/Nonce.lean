import Rime.Counted.Proof.Library.Game.Tries
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace Rime.Counted.Library.Game
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {v : Val}
  {m m' m'' n ρ nid o f a b b' t N K cap α₀ β₀ ℓ : ℕ}

theorem wd_small : wd 0 = 1 ∧ wd 1 = 2 ∧ wd 48 = 7 ∧ wd 64 = 8 ∧ wd 128 = 9 ∧ wd 32768 = 17 := by simp only [wd_eq]; decide +kernel
instance (priority := 1100) [Fixed t] [h : Fact (t ≤ 128)] : Up E v t 128 (.num t) 9 :=
  ⟨⟨_, _, rfl, ⟨rfl, h.out⟩, Nat.succ_le_succ ((Nat.size_le_size h.out).trans (by decide))⟩⟩
instance : Fact (128 ≤ 128) := ⟨le_rfl⟩
instance : Fact (wd 128 ≤ 9) := ⟨wd_small.2.2.2.2.1.le⟩
end Rime.Counted.Library.Game
