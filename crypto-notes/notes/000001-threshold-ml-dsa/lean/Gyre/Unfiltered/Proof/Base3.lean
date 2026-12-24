import Gyre.Unfiltered.Proof.Base2
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type} {n : ℕ}
open Gyre.Unfiltered.Base

theorem Eqv.refl (p : Coin.P α) : Eqv p p := fun _ _ => rfl
theorem Eqv.of_eq {p p' : Coin.P α} (h : p = p') : Eqv p p' := h ▸ .refl p
theorem Eqv.symm {p p' : Coin.P α} (h : Eqv p p') : Eqv p' p := fun k T => (h k T).symm
theorem Eqv.trans {p p' p'' : Coin.P α} (h : Eqv p p') (h' : Eqv p' p'') : Eqv p p'' := fun k T => (h k T).trans (h' k T)
theorem Eqv.bind_left {p p' : Coin.P α} (h : Eqv p p') (f : α → Coin.P β) : Eqv (p >>= f) (p' >>= f) := fun k T => by
  rw [bind_assoc, bind_assoc]; exact h _ T
theorem Eqv.bind_right {p : Coin.P α} {f g : α → Coin.P β} (h : ∀ a, Leaf p a → Eqv (f a) (g a)) : Eqv (p >>= f) (p >>= g) :=
  fun k T => by
    rw [bind_assoc, bind_assoc, law_bind, law_bind]
    exact Base.bind_congr fun r hr => h r.1 (leaf_of_run hr) k r.2
theorem Eqv.map {p p' : Coin.P α} (h : Eqv p p') (f : α → β) : Eqv (f <$> p) (f <$> p') := h.bind_left _
theorem Eqv.prob {p p' : Coin.P Bool} (h : Eqv p p') (T : Table) : Unfiltered.prob p T = Unfiltered.prob p' T := by
  have := h pure T
  rw [bind_pure, bind_pure] at this
  unfold Unfiltered.prob; rw [this]
theorem Eqv.Pr {p p' : Coin.P Bool} (h : Eqv p p') : Coin.Pr p = Coin.Pr p' := by rw [Pr_eq, Pr_eq, h.prob]
theorem Eqv.of_law {p p' : Coin.P α} (hp : NoAsk p) (hp' : NoAsk p') (h : Coin.law p (fun _ => none) = Coin.law p' fun _ => none) :
    Eqv p p' := fun k T => by rw [hp.law_bind, hp'.law_bind, h]

namespace Base
theorem law_early (p : Coin.P α) {x : Bytes} {T : Table} (hx : T x = none) :
    Coin.law p T = (PMF.uniformOfFintype Out).bind fun o => Coin.law p (Function.update T x (some o)) := by
  induction p generalizing T with
  | ret a => simp only [law_ret, PMF.bind_const]
  | coin n k ih =>
    simp only [law_coin]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun i => ih i hx)
  | ask y k ih =>
    by_cases hyx : y = x
    · subst hyx
      rw [law_ask_none hx]
      exact congrArg _ (funext fun o => (law_ask_some (Function.update_self ..) k).symm)
    · cases hy : T y with
      | some o' =>
        rw [law_ask_some hy, ih o' hx]
        exact congrArg _ (funext fun o => (law_ask_some ((Function.update_of_ne hyx ..).trans hy) k).symm)
      | none =>
        have h1 (o : Out) : Function.update T x (some o) y = none := (Function.update_of_ne hyx ..).trans hy
        have h2 (o : Out) : Function.update T y (some o) x = none := (Function.update_of_ne (Ne.symm hyx) ..).trans hx
        simp only [law_ask_none (h1 _)]
        rw [law_ask_none hy, PMF.bind_comm]
        refine congrArg _ (funext fun o' => ?_)
        rw [ih o' (h2 o')]
        exact congrArg _ (funext fun o => by rw [Function.update_comm hyx])
theorem law_bind_coin (p : Coin.P α) (g : α → Fin (n + 1) → Coin.P β) (T : Table) :
    Coin.law (p >>= fun a => .coin n (g a)) T =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => Coin.law (p >>= fun a => g a i) T := by
  simp only [law_bind, law_coin]
  rw [PMF.bind_comm]
theorem law_bind_ask (p : Coin.P α) {x : Bytes} {o : Out} {T : Table} (hx : T x = some o) (g : α → Out → Coin.P β) :
    Coin.law (p >>= fun a => .ask x (g a)) T = Coin.law (p >>= fun a => g a o) T := by
  rw [law_bind, law_bind]
  exact Base.bind_congr fun r hr => law_ask_some (run_keeps hr hx) _
theorem law_comm (p : Coin.P α) (p' : Coin.P β) (k : α → β → Coin.P γ) (T : Table) :
    Coin.law (p >>= fun a => p' >>= fun b => k a b) T = Coin.law (p' >>= fun b => p >>= fun a => k a b) T := by
  induction p generalizing T with
  | ret a => rfl
  | coin n c ih =>
    simp only [coin_bind]
    rw [law_bind_coin, law_coin]
    exact congrArg _ (funext fun i => ih i T)
  | ask x c ih =>
    simp only [ask_bind]
    cases hx : T x with
    | some o => rw [law_ask_some hx, law_bind_ask p' hx, ih]
    | none =>
      rw [law_ask_none hx, law_early _ hx]
      refine congrArg _ (funext fun o => ?_)
      rw [law_bind_ask p' (Function.update_self ..), ih]
theorem law_drop (p : Coin.P α) (p' : Coin.P β) (T : Table) : Coin.law (p >>= fun _ => p') T = Coin.law p' T := by
  induction p generalizing T with
  | ret a => rfl
  | coin n c ih => simp only [coin_bind, law_coin, ih, PMF.bind_const]
  | ask x c ih =>
    cases hx : T x with
    | some o => rw [ask_bind, law_ask_some hx, ih]
    | none => simp only [ask_bind, law_ask_none hx, ih, ← law_early p' hx]
end Base

theorem Eqv.comm (p : Coin.P α) (p' : Coin.P β) (k : α → β → Coin.P γ) :
    Eqv (p >>= fun a => p' >>= fun b => k a b) (p' >>= fun b => p >>= fun a => k a b) := fun k' T => by
  simp only [bind_assoc]; exact law_comm p p' _ T
theorem Eqv.drop (p : Coin.P α) (p' : Coin.P β) : Eqv (p >>= fun _ => p') p' := fun k T => by
  rw [bind_assoc]; exact law_drop p _ T
theorem Eqv.call_again (x : Bytes) (p : Out → Coin.P α) (k : Out → α → Out → Coin.P β) :
    Eqv (Coin.call x >>= fun o => p o >>= fun a => Coin.call x >>= fun o' => k o a o')
        (Coin.call x >>= fun o => p o >>= fun a => k o a o) := fun k' T => by
  simp only [bind_assoc, call_bind, ask_bind]
  cases hx : T x with
  | some o => rw [law_ask_some hx, law_ask_some hx, law_bind_ask _ hx]
  | none =>
    rw [law_ask_none hx, law_ask_none hx]
    exact congrArg _ (funext fun o => law_bind_ask _ (Function.update_self ..) _)

end Gyre.Unfiltered
