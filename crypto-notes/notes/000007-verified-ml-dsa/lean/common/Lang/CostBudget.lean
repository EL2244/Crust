import Lang.CostSound
import Lang.MachineFacts
/-! Programs over the oracles with at most n queries on every path, and their grading by queries. -/
namespace MlDsa.Lang
open Skel

/-- At most n queries on every path, and a result with property P. -/
def Within {Q A α : Type} : Prog Q A α → Nat → (α → Prop) → Prop
  | .ret x, _, P => P x
  | .ask _ k, n, P => 1 ≤ n ∧ ∀ a, Within (k a) (n - 1) P
  | .coin _ k, n, P => ∀ b, Within (k b) n P

variable {Q A α β : Type}

theorem Within.mono {T : Prog Q A α} {n k : Nat} {P P' : α → Prop} (h : Within T n P) (hn : n ≤ k) (hP : ∀ v, P v → P' v) :
    Within T k P' := by
  induction T generalizing n k with
  | ret x => exact hP x h
  | ask q f ih => exact ⟨Nat.le_trans h.1 hn, fun a => ih a (h.2 a) (by omega)⟩
  | coin d f ih => exact fun b => ih b (h b) hn

theorem Within.bind {T : Prog Q A α} {f : α → Prog Q A β} {n k : Nat} {P : α → Prop} {P' : β → Prop}
    (h : Within T n P) (hf : ∀ v, P v → Within (f v) k P') : Within (T.bind f) (n + k) P' := by
  induction T generalizing n with
  | ret x => exact (hf x h).mono (Nat.le_add_left ..) fun _ h => h
  | ask q g ih =>
    refine ⟨Nat.le_trans h.1 (Nat.le_add_right ..), fun a => (ih a (h.2 a)).mono ?_ fun _ h => h⟩
    have := h.1; omega
  | coin d g ih => exact fun b => ih b (h b)

theorem Within.budget {T : Prog Q A α} {n : Nat} {P : α → Prop} (h : Within T n P) : T.Budget (fun _ => 1) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q g ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d g ih => exact fun b _ => ih b (h b)

def gradedProg : Graded (Prog Q A) where
  G n x P := Within x n P
  pure h := h
  bind := Within.bind
  mono := Within.mono

end MlDsa.Lang
