import Refine.MoulinMajority.Join.Base
import Refine.MoulinMajority.Join.Eval
import Shared.Games.Base.Mean
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ : Type} {Q : Type} {R : Q → Type} {σ : Type}

inductive NoDraw : Prog Q R α → Prop
  | ret (a : α) : NoDraw (.ret a)
  | ask (q : Q) (k : R q → Prog Q R α) : (∀ r, NoDraw (k r)) → NoDraw (.ask q k)

namespace NoDraw
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction hp with
  | ret a => exact hf a
  | ask q k _ ih => exact .ask q _ ih
theorem pure' (a : α) : NoDraw (pure a : Prog Q R α) := .ret a
theorem map {p : Prog Q R α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun a => .ret _
theorem call' (q : Q) : NoDraw (call q : Prog Q R (R q)) := .ask q _ fun r => .ret r
theorem each' (n : ℕ) (f : Fin n → Prog Q R α) (hf : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => simp only [each]; exact (hf 0).bind fun a => (ih _ fun i => hf _).bind fun b => .ret _
end NoDraw

theorem runC_ev (ch : Pick) (ans : (q : Q) → R q) {p : Prog Q R α} (hp : NoDraw p) (s : σ) (f : Feed) :
    runC ch (fun q s f => (ans q, s, f)) p s f = (Tables.valueOf ans p, s, f) := by
  induction hp with
  | ret a => rfl
  | ask q k _ ih => exact ih _

theorem serve_noDraw (s : State G) (a : OnlineRun G) (x : Ask) : NoDraw (s.serve a x) := by
  cases x with
  | matrix rho => exact (NoDraw.call' _).map _
  | weights sid ω => exact (NoDraw.call' _).map _
  | spend key A m =>
    simp only [State.serve, digest]
    exact ((NoDraw.call' _).bind fun _ => (NoDraw.call' _).bind fun _ => .ret _).map _
  | offsets r A mu wt =>
    simp only [State.serve]
    refine (NoDraw.each' _ _ fun τ => ?_).map _
    cases wt τ with
    | none => exact .ret _
    | some w => exact (NoDraw.each' _ _ fun j => (NoDraw.call' _).map _).bind fun _ =>
        (NoDraw.each' _ _ fun j => (NoDraw.call' _).map _).bind fun _ => .ret _
  | store key share => exact .ret _
  | report key => exact .ret _
end Refine.Moulin
