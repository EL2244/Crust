import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Loop
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Core
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Function
open Cost.Data (code)
open scoped ENNReal
variable {Q α : Type}

theorem size_list [Data α] {b : ℕ} (h : ∀ x : α, (code x).size ≤ b) : ∀ l : List α, (code l).size ≤ l.length * (b + 1) + 1
  | [] => by simp [code, Val.size]
  | x :: l => by
    have := size_list h l; have := h x
    change (code x).size + (code l).size + 1 ≤ _
    rw [List.length_cons, Nat.succ_mul]; omega
theorem size_fun [Data α] {b k : ℕ} (h : ∀ x : α, (code x).size ≤ b) (f : Fin k → α) :
    (code (List.ofFn f)).size ≤ k * (b + 1) + 1 := by simpa using size_list h (List.ofFn f)
theorem size_mat (A : Mat) : (code A).size ≤ 192073 :=
  size_fun (b := 32011) (fun a => size_fun (b := 6401) (fun x => size_fun (b := 24) (fun z => (Small.out z).trans (by
    rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by norm_num [q])))) x) a) A

end Cost.Core
