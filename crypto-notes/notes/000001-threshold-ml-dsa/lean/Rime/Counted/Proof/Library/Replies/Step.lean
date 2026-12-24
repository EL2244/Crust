import Rime.Counted.Proof.Library.Game.Tries
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 700
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace Cost.All
open Classical Shared.Games Shared.GamesRime Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {v : Val}
  {m m' m'' n o p a b b' t N ℓ : ℕ}

theorem wd_small : wd 0 = 1 ∧ wd 1 = 2 ∧ wd 2 = 3 ∧ wd 128 = 9 ∧ wd 32768 = 17 ∧ wd 6000000 = 24 := by simp only [wd_eq]; decide +kernel
theorem wd_t (h : t ≤ 128) : wd t ≤ 9 ∧ t.size ≤ 8 := by
  have := Nat.size_le_size h; have e : Nat.size 128 = 8 := by decide
  rw [wd_eq]; omega
theorem ev_t (h : t ≤ 128) : Ev E v t (upto 128) (.num t) 9 := ⟨_, _, rfl, ⟨rfl, h⟩, by have := wd_t h; omega⟩
instance (priority := 700) [h : Fact (t ≤ 128)] : Ev E v t (upto 128) (.num t) 9 := ev_t h.out
instance (priority := 700) [h : Fact (t ≤ 128)] : Ev E v t (sized 9) (.num t) 9 :=
  (ev_t h.out).as fun _ q => sized_num.2 ⟨q.1, by have := wd_t h.out; omega⟩
instance (priority := 1100) [h : Fact (t ≤ 128)] : Sized (.num t) 9 := ⟨by have := wd_t h.out; simp only [Code.size]; omega⟩
instance : Fact (wd 128 ≤ 9) := ⟨wd_small.2.2.2.1.le⟩
end Cost.All
