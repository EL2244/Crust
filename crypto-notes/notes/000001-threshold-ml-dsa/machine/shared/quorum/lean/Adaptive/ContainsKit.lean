import MoulinBinary.ContainsKit
import AdaptiveBinary.Controls
import Adaptive.Side
/-! Controls: a static play keeps its budgets and its chance in the games under adaptive corruption. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Classical Control
variable {C D F R σ : Type} {W : Num → Com}

theorem sets_le : ∀ n f, sets n f ≤ 2 ^ n
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.one_le_two_pow
  | n + 1, f + 1 => by have := sets_le n (f + 1); have := sets_le n f; rw [sets, Nat.pow_succ]; omega
theorem budget_raised {f : C → Nat} (a : Nat) {A : Prog C Ans F} : ∀ {n}, A.Budget f n → (raised (σ := σ) A).Budget (·.cost f a) n := by
  induction A with
  | ret a => exact fun _ => trivial
  | coin d k ih => exact fun h b z => ih b (h b z)
  | ask c k ih => intro n h; rw [raised]; exact ⟨h.1, fun a => by cases a; exact ih _ (h.2 _); exact budget_fail _ _⟩
theorem budget_less {f f' : D → Nat} (e : ∀ c, f c ≤ f' c) {A : Prog D R F} : ∀ {n}, A.Budget f' n → A.Budget f n := by
  induction A with
  | ret a => exact fun _ => trivial
  | coin d k ih => exact fun h b z => ih b (h b z)
  | ask c k ih => exact fun h => ⟨Nat.le_trans (e c) h.1, fun a => (ih a (h.2 a)).mono (Nat.sub_le_sub_left (e c) _)⟩
theorem first_call (c : Cmd XQ) : c.isFirst ≤ c.isCall := by
  cases c <;> first | exact Nat.zero_le _ | (unfold Cmd.isFirst; split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
theorem left_owned {τ : Type} {w : World σ} {t : τ} (h : Owned W w) : State.left (W, w, t) = w := by
  unfold State.left; rw [List.filter_eq_self.2 fun x m => decide_eq_true (h.1 x m)]
theorem raised_lifted (A : Prog (Cmd XQ) Ans F) : raised (σ := σ) A = lifted A := by
  induction A with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask c k ih => rw [raised, lifted]; congr; funext a; cases a; exact ih _; rfl
theorem raised_static (m : Machine XQ σ) (v) (A : Adv XQ) :
    chance (stepA m) (W, start σ, ()) (fun o s => won m s.1 s.2.1 v o) (raised A) = succ m W v A := raised_lifted A ▸ static_case m v A
/-- With no corruption, no stored share is left out at the end. -/
theorem raised_left {τ : Type} {cmd : C → Option (Cmd XQ)} {st : Guess.St XQ σ C τ} (h : Even cmd st W) (t : τ) (fin : Guess.End XQ σ τ F) (A : Prog C Ans F) :
    chance (adaptive cmd st) (W, start σ, t) (fun o s => fin s.1 o (s.left, s.2.2)) (raised A) = chance (st W) (start σ, t) (fin W) A :=
  raised_case h _ (fun _ _ o => by dsimp only; rw [left_owned o]) A _ _ owned_start
section
open Processor
variable {ι : Type} (code : Entry → Lang.Proc) (M : ι × Caller Entry → Machine XQ Lang.Store)
theorem raised_on (A : Prog (CmdOn ι) Ans Forgery) : succOn code M W A =
    chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
      (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) (raised A) := by
  refine .symm ((raised_case (Even.on fun x => even0 (M x)) _ (fin' := fun r => won (codeMachine code) W r.2.1 Fips.verify r.1)
    (fun _ _ _ => rfl) A _ _ owned_start).trans ?_)
  unfold step0 succOn wins
  rw [unit_via fun w (c : CmdOn ι) => step (M c.2) W w c.1, Orc.map_bind']
theorem raised_onT (K : Clock) (A : Prog (TimedOn ι) Ans Forgery) : succOnT code M W K A =
    chance (adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT (M c.2) W K s c.1) (W, start _, {})
      (fun o s => wonT (codeMachine code) s.1 K Fips.verify o s.2) (raised A) :=
  (raised_case (Even.on fun x => evenT (M x) K) _ (fun _ _ _ => rfl) A _ _ owned_start).symm
end
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.budget_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.budget_raised
/-- info: 'Threshold.Moulin.Control.calm_voided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.calm_voided
