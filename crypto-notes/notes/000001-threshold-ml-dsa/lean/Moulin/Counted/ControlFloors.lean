import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Machine
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Core
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)

theorem list_size {α : Type} [Data α] {b : ℕ} (l : List α) (h : ∀ x ∈ l, (code x).size ≤ b) :
    (code l).size ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => exact Nat.le_add_left 1 _
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx); have := h a List.mem_cons_self
    show (code a).size + (code l).size + 1 ≤ _
    rw [List.length_cons, Nat.succ_mul]; omega
theorem fun_size {α : Type} [Data α] {n b : ℕ} (f : Fin n → α) (h : ∀ i, (code (f i)).size ≤ b) :
    (code f).size ≤ n * (b + 1) + 1 := by
  have := list_size (List.ofFn f) fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h i
  rwa [List.length_ofFn] at this
theorem fq_size (x : Fq) : (code x).size ≤ 24 :=
  Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt x).trans (by norm_num)))
end Cost.Core
