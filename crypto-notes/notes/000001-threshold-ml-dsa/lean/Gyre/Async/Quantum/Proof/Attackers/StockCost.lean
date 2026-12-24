import Gyre.Async.Proof.Arith.Calls
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Quantum.Proof.Attackers.Once
import Gyre.Async.Statement.Circuit.Signing
open Gyre.Async.Arith Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async.Circuit Classical
open Gyre.Async.Arith.Top (opHash)
variable {G α β : Type} {RG : G → Type}
attribute [local irreducible] prepare keygen Circuit.accepts
local notation "any" => fun _ => True

theorem costs_next (H : Bytes → Coin.P Common.Out) (hH : ∀ x, Costs (H x) 1 any) (c : Arith.Circ Fq α) (m : ℕ) (hc : c.Calls opHash m) :
    Costs (next H c) m fun r => r.2.Calls opHash m := by
  induction c generalizing m with
  | ret a => exact Costs.pure trivial
  | coin n k ih => exact Costs.coin fun i => ih i m (hc i)
  | ask x k ih =>
    cases x with
    | fresh n => exact ((Costs.unif _).bind fun v _ => ih v m (by simpa [opHash] using hc.2 v)).le (by omega)
    | reveal n v => exact Costs.pure (by simpa [opHash] using hc.2 v)
    | multiply n x y l => exact Costs.pure (by simpa [opHash] using hc.2 (x * y - l))
    | hash x =>
      have h1 : 1 ≤ m := by simpa [opHash] using hc.1
      exact ((hH x).bind fun o _ => ih o (m - 1) (by simpa [opHash] using hc.2 o)).mono (by omega) fun r h =>
        Calls.mono h (by omega)
theorem costs_ite {c : Prop} {d : Decidable c} {p q : Coin.Prog G RG α} {n P} (hp : Costs p n P) (hq : Costs q n P) :
    Costs (@ite _ c d p q) n P := by cases d; exacts [hq, hp]
theorem costs_box (n lo w) : Costs (box n lo w) 0 any := Costs.map.2 (Costs.unif _)
theorem costs_verify' (H : Bytes → Coin.P Common.Out) (hH : ∀ x, Costs (H x) 1 any) (rho A t f) : Costs (Arith.verify H rho A t f) 4 any := by
  have a : Costs (Arith.recompute H rho A t f) 3 any :=
    (hH _).step (by omega) fun _ => (hH _).step (by omega) fun _ => (hH _).step (by omega) fun _ => Costs.pure trivial
  exact a.step (by omega) fun ⟨_, _⟩ => (hH _).step (by omega) fun _ => Costs.pure trivial
theorem calls_update {atts : ℕ → Attempt} {n : ℕ} (h : ∀ j, (atts j).Calls opHash n) (i : ℕ) {c : Attempt} (hc : c.Calls opHash n) (j : ℕ) :
    (Function.update atts i c j).Calls opHash n := by
  rcases eq_or_ne j i with rfl | hj
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hj]; exact h j
end Gyre.Async.Quantum
