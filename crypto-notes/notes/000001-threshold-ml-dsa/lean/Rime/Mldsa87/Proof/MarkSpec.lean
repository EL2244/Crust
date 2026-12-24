import Quantum.Statement.Model
import Rime.Mldsa87.Proof.MarkPolySpec
/-! # The rule on rare marks

A relay carries an adversary into a run on finitely many marks, each a bit. The rule bounds how fast the polynomial of
the run grows on the complex numbers, from the counts of the adversary's calls and of the relay's own reads.
Rime.Mldsa87.Proof.MarkPolySpec turns such a bound into a bound on the slope of a gap. The stamped form uses the rule.
No term of the masked form's bounds reads it. -/
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Common Quantum
variable {E Q : Type} [Fintype E] {R : Q → Type}

/-- The chance that D returns true on the fixed marks b. -/
def val (D : Prog E (fun _ => Bool) Bool) (b : E → Bool) : ℝ := (fixed b D true).toReal
/-- The relay reads at most one mark for an oracle call, beside any private calls. -/
def One (W : Relay R fun _ : E => Bool) (o : Q → Bool) : Prop := ∀ x s, o x → Law.Calls Sum.isLeft (W.answer x s) 1
/-- The rule with the value c, for each relay with at most k calls for a call, at most one of them on a mark, and at most
n reads of marks in its answers to messages. A mark that is read twice counts twice. -/
def Resists (o : Q → Bool) (p : Prog Q R Bool) (k n : ℕ) (c : ℝ) : Prop := ∀ (E : Type) [Fintype E]
  (W : Relay R fun _ : E => Bool), W.Fits o (fun _ => true) (fun _ => true) p k n → One W o → Grows (val (W.run p)) c
/-- The rule for a classical program with at most q oracle calls has the value 2 (q + n). -/
def Counted : Prop := ∀ (Q : Type) (R : Q → Type) o (p : Prog Q R Bool) (q k n : ℕ), Law.Calls o p q →
  Resists o p k n (2 * (q + n))
/-- The rule for a quantum adversary with q quantum calls in d layers and h classical calls. The value does not depend on
k. -/
def MarkRule : Prop := ∀ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R Bool) o (q d h k n : ℕ), A.Caps o 1 q d h →
  Resists o (A.shadow ()) k n (8 * (√(d * q) + √(n + h) / 2) ^ 2)
/-- The chance that D returns true when each mark is the test hit on a cell of its own with the law ν. -/
def onCells {U : Type} (ν : PMF U) (hit : U → Bool) (D : Prog E (fun _ => Bool) Bool) : ℝ :=
  (lazy (V := fun _ : E => U) (fun _ => ν) (D.via fun x => hit <$> call x) (fun _ => none) true).toReal
/-- Marks on cells give the mean rate at the chance of the test, and uniform cells with M values give each chance m / M. -/
def Rated : Prop := (∀ (E U : Type) [Fintype E] (ν : PMF U) hit (D : Prog E (fun _ => Bool) Bool),
    onCells ν hit D = rate (val D) (ν.map hit true).toReal) ∧
  ∀ (M m : ℕ) [NeZero M], m ≤ M → ((unif (Fin M)).map (fun u => decide (u.1 < m)) true).toReal = m / M
end Rime.Lemmas.OneRound.Mark
