import Cost.Statement.QuantumUsual
import Quantum.Witness.Examples
/-! # A witness for the quantum row, with one query, and two controls -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum
namespace Wit
/-- inl x calls the oracle at x, and inr x is a message. -/
abbrev Bit (_ : Fin 2 ⊕ Fin 2) := ZMod 2
/-- A message, one query in superposition, a measurement and one classical call. -/
def foe : Attacker Unit (Fin 2 ⊕ Fin 2) Bit (ZMod 2) := ⟨Quantum.Wit.one 2, Quantum.Wit.first 2, fun _ => .ask (.inr 1) fun _ =>
  .layer {0} (fun x => .ask (.inl x) .ret) (.act 1 Quantum.Wit.signs fun x => .ask (.inl x) .ret)⟩
/-- Each distribution is a uniform bit, and each call costs 100 steps. -/
def env : Library := ⟨fun _ _ => (unif (Fin 2)).map fun i => .num i.val, fun _ _ => pure (.num 0), fun _ _ => 1, fun _ => 100⟩
/-- The reduction passes a message on and keeps it as its state. -/
def relay (ans : Code) : Reduction := ⟨.pair .id (.num 0), ans, .pair (.comp .ask .fst) .fst, .fst⟩
/-- The reply from below, plus a bit of the private oracle at the call and the state. -/
def masks : Code := .comp (.op .mod) (.pair (.comp (.op .add) (.pair (.comp .ask .fst) (.keep 1))) (.num 2))
def Hyp (ans : Code) (k : ℕ) : Prop := Law.Pointwise Sum.isLeft (Sum.elim Sum.isLeft fun _ => true) k
  ((relay ans).layer env Sum.isLeft : Layer Unit Bit (ZMod 2) Unit Bit (ZMod 2)).host
/-- The hypotheses of Row and Usual hold with one query, and each call has a reply that fits. The bound 199 / 100 + 2 on
calls is reached, and the state moves. -/
def Witness : Prop := let M := relay masks; let all (_ : (Fin 2 ⊕ Fin 2) ⊕ ℕ × Val) := true
  let lives := Lives (ZMod 2) Bit env 2 all M Sum.isLeft foe ()
  foe.Caps Sum.isLeft 1 1 1 1 ∧ ¬ foe.Caps Sum.isLeft 1 0 1 1 ∧ Hyp masks 2 ∧ (∀ z, Nonempty (Fit Bit env 2 z)) ∧
  M.Costs Unit (ZMod 2) Bit env Sum.isLeft 2 2 foe.shadow 1 199 (fun s => M.Quick Bit Bit env Sum.isLeft 2 2 (fun _ => 299) s ∧
    Within Bit Bit env 2 (short env Sum.isLeft 2) M Sum.isLeft s) ∧ ¬ lives (fun _ => True) 2 ∧ ¬ lives (· = .num 0) 3
/-- The routine fails the hypothesis at each k, and the program around foe has a layer that is not plain. -/
def Fails (ans : Code) : Prop := ∀ k q d, ¬ Hyp ans k ∧ ¬ (foe.wrap (wrap Unit _ (ZMod 2) Bit Bit env (relay ans) Sum.isLeft ())).Meets
  (fun _ => false) (Law.Plain (Sum.elim Sum.isLeft fun _ => true) · k) q d 0
/-- A routine that draws, and one that sends a message below. -/
def Controls : Prop := Fails (.draw 1) ∧ Fails (.comp .ask (.pair (.num 1) (.num 0)))
end Wit
end Cost.Superposed
