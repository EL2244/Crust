import Sponge.Core
import Sponge.Spend
/-! From the model of the permutation to the model of the oracles, for any game. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)
variable {C R W F α β : Type}

def up : Orc α → Prog (XQ ⊕ PQ) (Y ⊕ St) α
  | .ret a => .ret a
  | .ask p k => .ask (.inl p) fun | .inl y => up (k y) | .inr _ => Prog.fail
  | .coin d k => .coin d fun b => up (k b)
/-- The game as a distinguisher. -/
def game (step : W → C → Orc (R × W)) (won : F → W → Orc Bool) : Prog (C ⊕ PQ) (R ⊕ St) F → W → Dis
  | .ret f, w => (up (won f w)).bind .ret
  | .ask (.inl c) k, w => (up (step w c)).bind fun r => game step won (k (.inl r.1)) r.2
  | .ask (.inr p) k, w => .ask (.inr p) fun | .inr y => game step won (k (.inr y)) w | .inl _ => Prog.fail
  | .coin d k, w => .coin d fun b => game step won (k b) w

variable {step : W → C → Orc (R × W)}
theorem via_bind {Q A Q' A' τ : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (T.bind f).via impl t = (T.via impl t).bind fun r => (f r.1).via impl r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, via, Orc.bind_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, ih]
variable {xof : XQ → C} {ans : Y → R} {get : R → Option Y}
theorem lift_via (hx : ∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) (hg : ∀ y, get (ans y) = some y) (T : Orc α) (w : W) :
    (lift xof get T).via step w = T.map (·, w) := by
  induction T with
  | ret a => rfl
  | ask p k ih =>
    rw [lift, via, hx]
    refine congrArg (Prog.ask p) (funext fun y => ?_)
    simp only [Prog.bind, hg]; exact ih y
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem lift_budget {c : C → Nat} {b : Nat} (h : ∀ p, c (xof p) ≤ b) {T : Orc α} {n : Nat} (hT : T.Budget (fun _ => 1) n) :
    (lift xof get T).Budget c (n * b) := by
  induction T generalizing n with
  | ret a => trivial
  | ask p k ih =>
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := hT.1; omega⟩
    have := h p
    rw [lift]
    refine ⟨by rw [Nat.succ_mul]; omega, fun a => ?_⟩
    dsimp only
    split
    · exact (ih _ (hT.2 _)).mono (by rw [Nat.add_sub_cancel, Nat.succ_mul]; omega)
    · exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (hT x hx)
theorem via_budget {Q A τ : Type} {impl : τ → C ⊕ PQ → Prog Q A ((R ⊕ St) × τ)} {c : C → Nat} {c' : Q → Nat} {b : Nat}
    (h1 : ∀ t x, (impl t (.inl x)).Budget c' (c x)) (h2 : ∀ t p, (impl t (.inr p)).Budget c' b)
    (T : Prog (C ⊕ PQ) (R ⊕ St) α) {k q : Nat} (hk : T.Budget (onCmd c) k) (hq : T.Budget isPerm q) (t : τ) :
    (T.via impl t).Budget c' (k + b * q) := by
  induction T generalizing k q t with
  | ret a => trivial
  | ask x f ih =>
    cases x with
    | inl x =>
      have a : c x ≤ k := hk.1
      exact ((h1 t x).bind fun r => ih r.1 (hk.2 _) (hq.2 _) r.2).mono (by simp only [isPerm, onCmd, Nat.sub_zero]; omega)
    | inr p =>
      obtain ⟨q, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by have : 1 ≤ q := hq.1; omega⟩
      exact ((h2 t p).bind fun r => ih r.1 (hk.2 _) (hq.2 _) r.2).mono
        (by simp only [isPerm, onCmd, Nat.sub_zero, Nat.add_sub_cancel, Nat.mul_succ]; omega)
  | coin d f ih => exact fun x hx => ih x (hk x hx) (hq x hx) t

end Threshold.Sponge
