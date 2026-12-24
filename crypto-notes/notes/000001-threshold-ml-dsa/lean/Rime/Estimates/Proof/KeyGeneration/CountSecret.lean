import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.KeyGeneration.Plan
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {α β Q : Type} {R : Q → Type} {n m : ℕ}
theorem plain_mono {p : Prog Q R α} (h : Law.Plain (fun _ => true) p n) (l : n ≤ m) : Law.Plain (fun _ => true) p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p f ih => exact h
  | ask x f ih => exact ⟨rfl, h.2.1.trans_le l, fun r => ih r (h.2.2 r) (by omega)⟩
theorem plain_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Plain (fun _ => true) p n)
    (h' : ∀ a, Law.Plain (fun _ => true) (f a) m) : Law.Plain (fun _ => true) (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact plain_mono (h' a) (Nat.le_add_left _ _)
  | draw p f ih => exact h
  | ask x g ih => exact ⟨rfl, by have := h.2.1; omega, fun r => plain_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem plain_call (x : Q) (l : 1 ≤ n) : Law.Plain (fun _ => true) (call x : Prog Q R (R x)) n := ⟨rfl, l, fun _ => trivial⟩
theorem plain_each {k : ℕ} {f : Fin k → Prog Q R α} {c : Fin k → ℕ} (h : ∀ i, Law.Plain (fun _ => true) (f i) (c i)) :
    Law.Plain (fun _ => true) (each k f) (∑ i, c i) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact plain_bind (h 0) fun _ => plain_bind (m := 0) (ih fun i => h i.succ) fun _ => trivial
theorem plain_corrupt {f : Party G → Prog Q R α} {a : α} (h : ∀ j, Law.Plain (fun _ => true) (f j) 1) :
    Law.Plain (fun _ => true) (each G.n fun j => if Honest j then pure a else f j) #G.W.C := by
  refine plain_mono (plain_each (c := fun j => if j ∈ G.W.C then 1 else 0) fun j => ?_) (by simp)
  by_cases c : j ∈ G.W.C
  · simpa [Honest, c] using h j
  · simp only [Honest, c]; trivial
theorem two_le : 2 ≤ width G := le_max_left _ _
end Rime.Estimates.Keygen
