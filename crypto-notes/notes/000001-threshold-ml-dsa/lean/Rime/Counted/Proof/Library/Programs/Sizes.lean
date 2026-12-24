import Rime.Counted.Proof.Library.Programs.AlgTab
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Library.Programs
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val
open Cost.Data (code)

theorem size_le_of_lt {x d : ℕ} (h : x < 2 ^ d) : (code x).size ≤ d + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem lt_of_size {x d : ℕ} (h : (code x).size ≤ d + 1) : x < 2 ^ d := Nat.size_le.1 (Nat.le_of_succ_le_succ h)

end Rime.Counted.Library.Programs
