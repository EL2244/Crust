import Common.OracleGames.Proof.CoinCountPure
import Quantum.Proof.Bridge
import Quantum.Statement.Squared
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
/-! # The steps of the proof of Squared

These statements are tools of the proof, and no claim names them. World 0 runs the vector ψ, and world w runs Ψ w along
the classical history of world 0. One number, slack, pays for all that the worlds w can gain, and no step raises it. -/
noncomputable section
namespace Quantum.Telling
open Classical Common Matrix Finset
open scoped ENNReal
variable {Q W α σ : Type} {R : Q → Type} {S : Regs} [Fintype W]

def share (P : W → Prop) : ℝ := #{w | P w} / Fintype.card W
/-- The root mean square of the differences. -/
def spread (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : ℝ := √((∑ w, mass (Ψ w - ψ)) / Fintype.card W)
/-- The norm of the mean difference. -/
def drift (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : ℝ := √(mass fun z => (∑ w, (Ψ w z - ψ z)) / Fintype.card W)
def slack (u : ℝ) (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : ℝ :=
  u ^ 2 * mass ψ + 2 * √(mass ψ) * drift ψ Ψ + 2 * u * √(mass ψ) * spread ψ Ψ
/-- The value of a routine on fixed answers. -/
def readOff (g : (x : Q) → R x) : Prog Q R S.V → S.V
  | .ret v => v
  | .draw .. => 0
  | .ask x k => readOff g (k (g x))
/-- A layer whose values move at each input for a share ν of all w at most. -/
def LayerStep : Prop := ∀ (W : Type) [Fintype W] [Nonempty W] (S : Regs) (l : Finset (Fin S.K)) (v : S.X → S.V)
  (v' : W → S.X → S.V) (ν : ℝ) ψ (Ψ : W → S.Basis → ℂ), (∀ x, share (fun w => v' w x ≠ v x) ≤ ν) → 0 ≤ ν →
  let a := 2 * √(l.card * ν); let Ψ' := fun w => shift l (v' w) (Ψ w)
  spread (shift l v ψ) Ψ' ≤ spread ψ Ψ + a * √(mass ψ) ∧
  drift (shift l v ψ) Ψ' ≤ drift ψ Ψ + a ^ 2 / 2 * √(mass ψ) + a * spread ψ Ψ ∧
  ∀ u, 0 ≤ u → slack u (shift l v ψ) Ψ' ≤ slack (u + a) ψ Ψ
/-- An operation that keeps the norm. -/
def ActStep : Prop := ∀ (W : Type) [Fintype W] [Nonempty W] (S : Regs) (m : ℕ) (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ)
  (u : ℝ) ψ (Ψ : W → S.Basis → ℂ), ∑ i, (op i)ᴴ * op i = 1 → 0 ≤ u →
  ∑ i, slack u (op i *ᵥ ψ) (fun w => op i *ᵥ Ψ w) ≤ slack u ψ Ψ
/-- A leaf, where a share r² of all w at most is lost. -/
def LeafStep : Prop := ∀ (W : Type) [Fintype W] [Nonempty W] (S : Regs) (gone : W → Prop) (r u : ℝ) ψ (Ψ : W → S.Basis → ℂ),
  share gone ≤ r ^ 2 → 0 ≤ r → r ≤ u →
  0 ≤ slack u ψ Ψ ∧ mass ψ ≤ (∑ w, if gone w then 0 else mass (Ψ w)) / Fintype.card W + slack u ψ Ψ
/-- The induction on the tree. dead holds the w at which an earlier classical call was bad. -/
def TellCore : Prop := ∀ (Q W α σ : Type) (R : Q → Type) [Fintype W] [Nonempty W] (S : Regs) (t : Tree S Q R α) o ok q d n
  (H : (x : Q) → σ → R x × σ) (H' : W → (x : Q) → σ → R x × σ) (val : σ → Prog Q R S.V → S.V)
  (val' : W → σ → Prog Q R S.V → S.V) (win : α → σ → Prop) (hit : W → σ → Prop) (dead : W → Prop) (μ ν γ r u : ℝ) ψ
  (Ψ : W → S.Basis → ℂ) s, t.Caps o ok q d n → 0 ≤ μ → 0 ≤ ν → 0 ≤ r →
  (∀ w x s, ¬ o x → H' w x s = H x s) → (∀ x s, share (fun w => H' w x s ≠ H x s) ≤ μ) →
  (∀ s f, ok f → share (fun w => val' w s f ≠ val s f) ≤ ν) → (∀ s, share (hit · s) ≤ γ) →
  share dead + n * μ + γ ≤ r ^ 2 → r + 2 * √(d * q * ν) ≤ u →
  t.form (fun x s => .pure (H x s)) val (fun y => ind (¬ win y.1 y.2)) ψ s ≤
    (∑ w, if dead w then 0 else
      t.form (fun x s => .pure (H' w x s)) (val' w) (fun y => ind (¬ (win y.1 y.2 ∨ hit w y.2))) (Ψ w) s) / Fintype.card W +
    .ofReal (slack u ψ Ψ)
/-- The answers of world 0 fix the stems that a routine reads, so its value moves for a share j μ of all w at most. -/
def StemShare : Prop := ∀ (Q W : Type) (R : Q → Type) [Fintype W] [Nonempty W] (S : Regs) o (stem : Q → Q) (j : ℕ)
  (g : (x : Q) → R x) (g' : W → (x : Q) → R x) (T : W → Q → Prop) (μ : ℝ) (f : Prog Q R S.V), Stems o stem f [] j → 0 ≤ μ →
  (∀ w x, o x → ¬ T w x → g' w x = g x) → (∀ w x, T w (stem x) ↔ T w x) → (∀ x, share (T · x) ≤ μ) →
  share (fun w => readOff (g' w) f ≠ readOff g f) ≤ j * μ
/-- The values of Common.OracleGames.Statement.HidePlain are means, a routine on a handler that keeps its state gives readOff, and an event and its
complement share the whole chance. -/
def Valued : Prop :=
  (∀ (Q α σ : Type) (R : Q → Type) (H : (x : Q) → σ → R x × σ) (g : α → σ → ℝ≥0∞) (p : Prog Q R α) s,
    Ahead.val H g p s = mean (fun x s => .pure (H x s)) p s fun y => g y.1 y.2) ∧
  (∀ (Q σ : Type) (R : Q → Type) (S : Regs) o stem l j (H : (x : Q) → σ → R x × σ) (f : Prog Q R S.V) s,
    (∀ x s, o x → (H x s).2 = s) → Stems o stem f l j →
    lawWith (fun x s => .pure (H x s)) f s = .pure (readOff (fun x => (H x s).1) f, s)) ∧
  ∀ (Q α σ : Type) (R : Q → Type) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) s (E : α × σ → Prop),
    mean h p s (fun y => ind (E y)) + mean h p s (fun y => ind (¬ E y)) = 1
def Steps : Prop := (LayerStep → ActStep → LeafStep → TellCore) ∧ (Formed → TellCore → StemShare → Valued → SquaredRule)
/-- One step of Grover's search on 16 points, whose result goes out as an unflagged call, gains 121/256. That is under the
bound 9/16, and over the bounds at c = 3/2 and at the classical values c = 0, m = 1. -/
def Tight : Prop := ∃ A : Attacker Unit (Bool × Fin 16) (fun _ => Bool) Unit,
  let o : Fin 16 → Bool := fun _ => true; let D : Tell.Player (fun _ : Fin 16 => Bool) Unit := A.shadow ()
  A.Meets (Tell.asks o) (Stems (Tell.asks o) (Prod.map id id) · [] 1) 1 1 0 ∧ Tell.sq 2 0 (1 / 16) (1 / 16) = 9 / 16 ∧
  ¬ Tell.Squared o id D (3 / 2) 0 ∧ ¬ Tell.Squared o id D 0 1
end Quantum.Telling
