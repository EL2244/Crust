import MoulinMajority.Model.Task
namespace MoulinMajority
open Moulin.Proof Shared.Games
variable {α : Type}

def tab (n : ℕ) (f : ℕ → α) : Array α := Array.ofFn (n := n) fun i => f i
def rd [Zero α] (a : Array α) (i : ℕ) : α := a.getD i 0

@[simp] theorem size_tab (n : ℕ) (f : ℕ → α) : (tab n f).size = n := by simp [tab]
theorem rd_tab [Zero α] (n : ℕ) (f : ℕ → α) (i : ℕ) : rd (tab n f) i = if i < n then f i else 0 := by
  unfold rd; split_ifs with h <;> simp [tab, Array.getD, h]

end MoulinMajority
