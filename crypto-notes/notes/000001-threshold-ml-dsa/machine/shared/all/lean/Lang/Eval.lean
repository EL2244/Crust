import Calls.Base
/-! Programs without coins, and their values under an oracle function. -/
namespace Threshold
open Skel
variable {Q A α β : Type}

theorem bind_ret (T : Prog Q A α) : T.bind .ret = T := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind]; congr; funext a; exact ih a
  | coin d k ih => simp only [Prog.bind]; congr; funext a; exact ih a

theorem bind_assoc' {γ : Type} (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind]; congr; funext a; exact ih a
  | coin d k ih => simp only [Prog.bind]; congr; funext a; exact ih a

instance : LawfulMonad (Prog Q A) :=
  LawfulMonad.mk' _ (fun x => bind_ret x) (fun _ _ => rfl) (fun x f g => bind_assoc' x f g)

/-- The program draws no coin. -/
def NoCoin : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, NoCoin (k a)
  | .coin .. => False

/-- Under the oracle function O the program draws no coin and returns v. -/
def Gives (O : Q → A) : Prog Q A α → α → Prop
  | .ret x, v => v = x
  | .ask q k, v => Gives O (k (O q)) v
  | .coin .., _ => False

theorem NoCoin.bind {T : Prog Q A α} {f : α → Prog Q A β} (h : NoCoin T) (hf : ∀ x, NoCoin (f x)) : NoCoin (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact h.elim

theorem Gives.bind {O : Q → A} {T : Prog Q A α} {f : α → Prog Q A β} {x : α} {y : β}
    (h : Gives O T x) (hf : Gives O (f x) y) : Gives O (T.bind f) y := by
  induction T with
  | ret z => cases h; exact hf
  | ask q k ih => exact ih _ h
  | coin d k ih => exact h.elim

theorem Gives.bind_iff {O : Q → A} {T : Prog Q A α} {f : α → Prog Q A β} {y : β} :
    Gives O (T.bind f) y ↔ ∃ x, Gives O T x ∧ Gives O (f x) y := by
  refine ⟨fun h => ?_, fun ⟨_, h, hf⟩ => h.bind hf⟩
  induction T with
  | ret z => exact ⟨z, rfl, h⟩
  | ask q k ih => exact ih _ h
  | coin d k ih => exact h.elim

theorem Gives.map {O : Q → A} {T : Prog Q A α} {x : α} (h : Gives O T x) (f : α → β) : Gives O (T.map f) (f x) :=
  h.bind rfl

theorem Gives.unique {O : Q → A} {T : Prog Q A α} {x y : α} (h : Gives O T x) (h' : Gives O T y) : x = y := by
  induction T with
  | ret z => exact h.trans h'.symm
  | ask q k ih => exact ih _ h h'
  | coin d k ih => exact h.elim

theorem NoCoin.gives {T : Prog Q A α} (h : NoCoin T) (O : Q → A) : ∃ v, Gives O T v := by
  induction T with
  | ret z => exact ⟨z, rfl⟩
  | ask q k ih => exact ih _ (h _)
  | coin d k ih => exact h.elim

/-- The oracle function as a challenger that keeps its state. -/
def fixed {σ : Type} (O : Q → A) : Step σ Q A := fun s q => Dist.pure (O q, s)

theorem Gives.E_run {σ : Type} {O : Q → A} {T : Prog Q A α} {x : α} (h : Gives O T x) (s : σ) (g : α × σ → Rat) :
    (T.run (fixed O) s).E g = g (x, s) := by
  induction T with
  | ret z => cases h; simp [Prog.run]
  | ask q k ih => simp only [Prog.run, Dist.E_bind, fixed, Dist.E_pure]; exact ih _ h
  | coin d k ih => exact h.elim

theorem budget_bind {c : Q → Nat} {T : Prog Q A α} {f : α → Prog Q A β} {n k : Nat}
    (h : T.Budget c n) (hf : ∀ x, (f x).Budget c k) : (T.bind f).Budget c (n + k) := by
  induction T generalizing n with
  | ret x => exact (hf x).mono (Nat.le_add_left ..)
  | ask q g ih =>
    refine ⟨Nat.le_trans h.1 (Nat.le_add_right ..), fun a => (ih a (h.2 a)).mono ?_⟩
    have := h.1; omega
  | coin d g ih => exact fun b hb => ih b (h b hb)

end Threshold
