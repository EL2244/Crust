import Gyre.Async.Proof.Arith.Base1
open Common

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Arith Finset

variable {α : Type} (F : ℕ → Fq)

inductive RunOn : Circ Fq α → ℕ → List (List Fq) → α → Prop
  | ret (a : α) (u : ℕ) : RunOn (.ret a) u [] a
  | fresh {n : ℕ} {k : (Fin n → Fq) → Circ Fq α} {u : ℕ} {ans : List (List Fq)} {a : α} :
      RunOn (k fun i => F (u + i)) (u + n) ans a → RunOn (.ask (.fresh n) k) u ans a
  | reveal {n : ℕ} {v : Fin n → Fq} {k : (Fin n → Fq) → Circ Fq α} {u : ℕ} {ans : List (List Fq)} {a : α} :
      RunOn (k v) u ans a → RunOn (.ask (.reveal n v) k) u (List.ofFn v :: ans) a
  | multiply {n : ℕ} {x y l : Fin n → Fq} {k : (Fin n → Fq) → Circ Fq α} {u : ℕ} {ans : List (List Fq)}
      {a : α} : RunOn (k (x * y - l)) u ans a → RunOn (.ask (.multiply n x y l) k) u (List.ofFn (x * y - l) :: ans) a

def GivesZero (a : Fq) : Prop := a ≠ 0 ∧ root (a * a) = -a

theorem givesZero_neg {k : ℕ} (h0 : 0 < k) (h1 : k ≤ q / 2) : GivesZero (-(k : Fq)) := by
  have hq : q = 8380417 := rfl
  have hv : (k : Fq).val = k := ZMod.val_cast_of_lt (by omega)
  have hk : (k : Fq) ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hv; omega
  refine ⟨neg_ne_zero.2 hk, ?_⟩
  obtain ⟨r1, r2⟩ := Classical.epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = -(k : Fq) * -(k : Fq))
    ⟨k, by rw [hv]; exact h1, by ring⟩
  rw [neg_neg]
  rcases mul_self_eq_mul_self_iff.1 r2 with e | e
  · exfalso
    rw [e, ZMod.neg_val, if_neg hk, hv] at r1
    omega
  · rw [neg_neg] at e
    exact e

end JoinRun
end Gyre.Async
