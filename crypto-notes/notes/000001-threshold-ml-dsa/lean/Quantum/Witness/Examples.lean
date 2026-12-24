import Quantum.Statement.Model
import Common.Prog
import Common.Oracle
/-! # Witnesses: the model holds quantum behaviour

Two small adversaries do what no program with the same number of calls does. Each has one slot, makes one layer of the
usual model and measures once. So the model is not a classical one in other words. -/
noncomputable section
namespace Quantum.Wit
open Classical Common Matrix
open scoped ENNReal

/-- One slot with n inputs and a bit as its answer, and no memory. -/
abbrev one (n : ℕ) : Regs := { X := Fin n, V := ZMod 2, W := Unit, K := 1 }
/-- All inputs with equal weight, and the answer in the state |0> - |1>, so that adding a bit turns a sign. -/
def first (n : ℕ) (z : (one n).Basis) : ℂ := (if z.2.1 0 = 0 then 1 else -1) / (√(2 * n) : ℝ)

/-! ## Grover's step on four points -/
variable (m : ℕ)
/-- inl x calls the oracle at x, and inr x is a message that names x. -/
abbrev Reply : Fin 4 ⊕ Fin 4 → Type | .inl _ => Fin (m + 1) | .inr _ => Unit
/-- The bit that says whether a value is 0. -/
def zero : (c : Fin 4 ⊕ Fin 4) → Reply m c → ZMod 2 | .inl _, r => if r = 0 then 1 else 0 | .inr _, _ => 0
/-- The reflection in the mean of the inputs, and then a measurement of the input with the outcome i. -/
def reflect (i : Fin 4) : Matrix (one 4).Basis (one 4).Basis ℂ :=
  .of fun z z' => if z.1 0 = i ∧ z.2 = z'.2 then 1 / 2 - (if z.1 = z'.1 then 1 else 0) else 0
def grover : Attacker Unit (Fin 4 ⊕ Fin 4) (Reply m) Unit := ⟨one 4, first 4, fun _ =>
  .layer {0} (fun x => .ask (.inl x) fun r => .ret (zero m (.inl x) r)) (.act 3 reflect fun i => .ask (.inr i) .ret)⟩
/-- Four points with uniform values in Fin (m + 1), where 0 is the rare value. -/
def needle : Search.Game Unit (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (m + 1) :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif (Fin (m + 1)), fun _ _ => .ret {0}⟩
/-- The relay passes a call on as an ask, and looks at the point that a message names. -/
def looks : Relay (Reply m) (Search.Call.Reply (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (m + 1)) :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .inl x, _ => .ask (.inl (.ask x)) fun r => .ret (r, ())
    | .inr x, _ => .ask (.inl (.look x)) fun _ => .ret ((), ())⟩
/-- The adversary's chance in the game Search. -/
def found : ℝ≥0∞ := Search.chance (needle m) fun _ => (fun _ => ()) <$> (looks m).run ((grover m).shadow ())
/-- The adversary has one slot, the relay makes one look, and the rare value has the share e = 1/(m + 1). -/
def Finds : Prop := ∀ m, (grover m).Usual Sum.isLeft (zero m) 1 1 0 ∧ (needle m).Ok (fun _ => (m + 1 : ℝ≥0∞)⁻¹) ∧
  (looks m).Fits Sum.isLeft (fun c => !c matches .look _) (fun c => !c matches .other _) ((grover m).shadow ()) 1 1 ∧
  let e : ℝ := 1 / (m + 1); found m = .ofReal (4 * e * (1 - e) ^ 3 + 3 * e ^ 2 * (1 - e) ^ 2 + e ^ 4)
/-- At the share 1/4 the adversary wins with chance 17/32. So it fails the rule Search at 1/2, the value (k q + n) ε
that Counted gives each program with one call. -/
def Grover : Prop := found 3 = .ofReal (17 / 32) ∧
  ¬ Search.Resists Sum.isLeft ((grover 3).shadow ()) 1 1 (1 / 4) (1 / 2) ∧
  ∀ p : Prog (Fin 4 ⊕ Fin 4) (Reply 3) Unit, Law.Calls Sum.isLeft p 1 → Search.Resists Sum.isLeft p 1 1 (1 / 4) (1 / 2)

/-! ## Deutsch's algorithm -/
/-- The measurement of the input in the basis |0> + |1> (outcome 0) and |0> - |1> (outcome 1). -/
def signs (i : Fin 2) : Matrix (one 2).Basis (one 2).Basis ℂ :=
  .of fun z z' => if z.2 = z'.2 then (if i = 1 ∧ z.1 ≠ z'.1 then -1 / 2 else 1 / 2) else 0
def deutsch : Attacker Unit (Fin 2) (fun _ => ZMod 2) (ZMod 2) := ⟨one 2, first 2, fun _ =>
  .layer {0} (fun x => .ask x .ret) (.act 1 signs fun i => .ret (if i = 1 then 1 else 0))⟩
/-- The chance that p gives f 0 + f 1 for a uniform function f. -/
def sums (p : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2)) : ℝ≥0∞ := lazy (fun _ => unif (ZMod 2))
  (p >>= fun b => .ask 0 fun u => .ask 1 fun v => .ret (decide (b = u + v))) (fun _ => none) true
/-- One slot gives the sum with chance 1, and each program with one call has chance 1/2. -/
def Deutsch : Prop := deutsch.Usual (fun _ => true) (fun _ r => r) 1 1 0 ∧ sums (deutsch.shadow ()) = 1 ∧
  ∀ p, Law.Calls (fun _ => true) p 1 → sums p = 1 / 2
end Quantum.Wit
