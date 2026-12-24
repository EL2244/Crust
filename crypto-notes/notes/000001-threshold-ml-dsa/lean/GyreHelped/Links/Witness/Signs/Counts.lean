import GyreHelped.Links.Witness.Signs.Ops
/-! # The calls of the parties' code for an adversary that makes few moves -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

theorem cost_le {mv : Move p L κ} (h : odd mv = false) : cost mv ≤ unitCost p := by
  have (rq : Request p) (h : decide (1 < rq.groups.length) = false) : rq.groups.length * (p.M + p.N) ≤ p.M + p.N :=
    (Nat.mul_le_mul_right _ (by simpa using h)).trans (one_mul _).le
  cases mv <;> simp only [cost, unitCost] <;> first | omega | (have := this _ h; omega)
theorem tame_served {α : Type} {o : Call p L κ → Bool} (sees cap) {c : Prg p L κ α} {n : ℕ} (h : Tame c n) (s) :
    (c.serve (answerWith sees cap H E sl) s).Calls o (n * unitCost p) := by
  induction c generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b ⟨h.1 b, h.2 b⟩ s
  | ask mv k ih =>
    have e : odd mv = false := by have := h.1.1; cases e : odd mv <;> simp_all
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.2.1; simp at this; omega⟩
    exact ((calls_answer sees cap H E sl mv s).mono (cost_le e)).bind_le
      (fun r => ih r.1 (n := n) ⟨by simpa using h.1.2 r.1, by simpa using h.2.2 r.1⟩ r.2) (by rw [Nat.succ_mul]; omega)
end GyreHelped.Links.Witness
