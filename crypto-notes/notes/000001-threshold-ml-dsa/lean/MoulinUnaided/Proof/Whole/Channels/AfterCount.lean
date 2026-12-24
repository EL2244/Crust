import Quantum.Proof.BuiltOwn
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Commit.Check
import MoulinUnaided.Whole.Leak
open Common.Hop MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys comKeys)
open Common (Nothing onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α σ τ Q : Type} {R : Q → Type}
attribute [local irreducible] comKeys

def Costs (w : Ask G → ℕ) {γ : Type} : Prog (Low G) Low.Reply γ → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Costs w (k b) n
  | .ask (.pass y) k, n => ¬ y.isOra ∧ w y ≤ n ∧ ∀ b, Costs w (k b) (n - w y)
  | .ask _ k, n => ∀ b, Costs w (k b) n
theorem costs_layer {w : Ask G → ℕ} {b : ℕ} (hw : ∀ y, w y ≤ b) (β : Reading G) (K) (x : Ask G) (hx : ¬ x.isOra) (log) :
    Costs w (layer β K x log) (w look + b) := by
  have one (y : Ask G) : w y ≤ w look + b := (hw y).trans (Nat.le_add_left _ _)
  have ite {γ : Type} {c : Prop} {_ : Decidable c} {p p' : Prog (Low G) Low.Reply γ} {n} (h : Costs w p n) (h' : Costs w p' n) :
      Costs w (if c then p else p') n := by split_ifs <;> assumption
  rcases x with ⟨x, h⟩ | _ | _
  · cases x with
    | net r j y =>
      refine ite trivial ⟨nofun, Nat.le_add_right _ _, fun v P => ?_⟩
      rw [Nat.add_sub_cancel_left]
      cases y with
      | sums | opened => exact ⟨nofun, hw _, fun m => ite (fun _ => trivial) trivial⟩
      | coms l =>
        refine ite ⟨nofun, hw _, fun ⟨m, p⟩ => ?_⟩ trivial
        rcases m with _ | m
        · trivial
        cases m
        case opening => exact fun _ => trivial
        all_goals trivial
      | opens l yq => exact ite (fun _ => ⟨nofun, hw _, fun _ => trivial⟩) trivial
      | _ => exact ⟨nofun, hw _, fun _ => trivial⟩
    | ora => exact absurd rfl hx
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact ⟨nofun, one _, fun _ => trivial⟩
  all_goals exact ⟨nofun, one _, fun _ => trivial⟩
theorem Costs.calls {Q' : Type} {R' : Q' → Type} {e : Q' → Bool} {srv : (x : Low G) → σ → Prog Q' R' (x.Reply × σ)} {w : Ask G → ℕ}
    (h1 : ∀ x s, ¬ x.isOra → Law.Calls e (srv (.pass x) s) (w x)) (h2 : ∀ x s, (∀ y, x ≠ .pass y) → Law.Calls e (srv x s) 0)
    {γ : Type} {p : Prog (Low G) Low.Reply γ} {n : ℕ} (c : Costs w p n) (s) : Law.Calls e (p.serve srv s) n := by
  induction p generalizing n s with
  | ret _ => trivial
  | draw q k ih => exact fun x _ => ih x (c x) s
  | ask x k ih =>
    cases x with
    | pass y => exact calls_le (h1 y s c.1) (fun r => ih r.1 (c.2.2 _) r.2) (by have := c.2.1; omega)
    | _ => exact calls_le (h2 _ s nofun) (fun r => ih r.1 (c _) r.2) (by omega)
def passes {Q' : Type} {R' : Q' → Type} (ask : (z : Ora) → Prog Q' R' z.Ans) : (x : Ask G) → Prog Q' R' (Reply x)
  | .up ⟨.ora z, _⟩ => (fun r => ((r, none), [])) <$> ask z
  | .up ⟨.look, _⟩ => pure (((State.init : Box.State G).look, none), [])
  | .up ⟨.net .., _⟩ | .up ⟨.relay .., _⟩ | .up ⟨.turn .., _⟩ | .up ⟨.unpad _, _⟩ => pure ((none, none), [])
  | .up ⟨.toss .., h⟩ | .up ⟨.keygen _, h⟩ | .up ⟨.batch .., h⟩ | .up ⟨.reshare .., h⟩ => h.elim
  | .coin .. | .gate .. => pure (none, [])
def forwards : (x : Ask G) → Prog (Ask G ⊕ Empty) (Two PadLayer.Reply Nothing) (Reply x) := fun x =>
  (·, []) <$> call (R := Two PadLayer.Reply Nothing) (Sum.inl x)
theorem outs : (∀ c y (m : Sim G), Law.Calls c (pure (Sim.last y m) : Box.Boxed _) 1) ∧ ∀ c y (m : Sim G), Law.Calls c (Sim.leak y m) 1 := by
  refine ⟨fun _ _ _ => trivial, fun c y m => ?_⟩
  cases y with
  | modP => trivial
  | modQ no y =>
    simp only [Sim.leak]
    cases m.s.stored[no]?
    exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩]
end MoulinUnaided.Whole.CheckLayer
