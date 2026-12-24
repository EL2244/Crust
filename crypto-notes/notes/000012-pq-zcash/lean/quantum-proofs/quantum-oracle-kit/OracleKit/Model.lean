import DepthBound.Accumulate
import DepthBound.Amp
import Mathlib.Algebra.BigOperators.Expect
/-! Runs, the two worlds, and the quantities that the lemmas speak of. Definitions only.
From the depth bound's files: nm (Euclidean norm), cut (projector of a predicate), Lk P T Q c (‖P T Q‖ ≤ c), DB (databases),
swap (the reflection S), tens and bat (tensor products over cells), real, amp and compressed. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit

/-- A probability distribution on a finite set. -/
structure Dist (E : Type) [Fintype E] where
  p : E → ℝ
  nonneg : ∀ e, 0 ≤ p e
  total : ∑ e, p e = 1
def Dist.mean {E : Type} [Fintype E] (μ : Dist E) (f : E → ℝ) : ℝ := ∑ e, μ.p e * f e
def Dist.pr {E : Type} [Fintype E] (μ : Dist E) (A : E → Prop) : ℝ := ∑ e, if A e then μ.p e else 0

/-- Basis states: the counter, the attacker's memory, and n response registers. -/
abbrev St (Y M : Type) (n T : ℕ) := Fin (T + 1) × M × (Fin n → Y)

/-- The steps of a run. -/
inductive Op (X Y M C : Type) (n T : ℕ) [Fintype Y] [Fintype M] : Type 1
  /-- A unitary of the attacker, which reads the counter. -/
  | act (V : Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ) (unitary : ∀ c, (V c)ᴴ * V c = 1)
  /-- A round. The memory names an input, or none, for each response register. -/
  | round (inp : M → Fin n → Option X)
  /-- The challenger copies a message. -/
  | read (E : Type) [Fintype E] (f : St Y M n T → E)
  /-- The challenger draws e and closes Z e, which holds each point with probability at most b. -/
  | coin (E : Type) [Fintype E] (μ : Dist E) (Z : E → Finset X) (b : ℝ) (b0 : 0 ≤ b) (le : ∀ x, μ.pr (x ∈ Z ·) ≤ b)
  | close (Z : Finset X)
  | release (Z : Finset X)
  /-- A closed call. -/
  | call (a : X)
  /-- The challenger labels its history with c. Events and bad sets read the label. -/
  | note (c : C)

variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- The entry that a step appends to the history. For a round, it says whether the counter let it pass. -/
@[reducible] def Op.Out : Op X Y M C n T → Type
  | round _ => Bool
  | @read _ _ _ _ _ _ _ _ E _ _ => E
  | @coin _ _ _ _ _ _ _ _ E _ _ _ _ _ _ => E
  | call _ => Y
  | _ => Unit
instance : (o : Op X Y M C n T) → Fintype o.Out
  | .act .. | .close _ | .release _ | .note _ => inferInstanceAs (Fintype Unit)
  | .round _ => inferInstanceAs (Fintype Bool)
  | @Op.read _ _ _ _ _ _ _ _ _ i _ => i
  | @Op.coin _ _ _ _ _ _ _ _ _ i _ _ _ _ _ => i
  | .call _ => inferInstanceAs (Fintype Y)

/-- The tree of histories: each entry decides the rest of the run. -/
inductive Prog (X Y M C : Type) (n T : ℕ) [Fintype Y] [Fintype M] : Type 1
  | stop
  | step (o : Op X Y M C n T) (k : o.Out → Prog X Y M C n T)

/-- The number of real inputs. -/
def wid (i : Fin n → Option X) : ℕ := #{j | i j ≠ none}
/-- The round fits the budget. -/
def Fits (inp : M → Fin n → Option X) (w : St Y M n T) : Prop := w.1 + wid (inp w.2.1) ≤ T
/-- |c, m, η⟩ ↦ |c + K, m, η + O(inputs)⟩, on the states that fit. -/
def query (O : X → Y) (inp : M → Fin n → Option X) (v : St Y M n T → ℂ) (w : St Y M n T) : ℂ :=
  if wid (inp w.2.1) ≤ w.1 then
    v (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, fun j => w.2.2 j - (inp w.2.1 j).elim 0 O) else 0

/-- The action of a step on the branch e, when O answers rounds and H' answers closed calls. -/
def Op.kraus (O H' : X → Y) : (o : Op X Y M C n T) → o.Out → (St Y M n T → ℂ) → St Y M n T → ℂ
  | act V _, _, v => fun w => (V w.1 *ᵥ fun u => v (w.1, u)) w.2
  | round inp, true, v => query O inp v
  | round inp, false, v => cut (¬ Fits inp ·) v
  | @read _ _ _ _ _ _ _ _ _ _ f, e, v => cut (f · = e) v
  | @coin _ _ _ _ _ _ _ _ _ _ μ _ _ _ _, e, v => (√(μ.p e) : ℂ) • v
  | call a, y, v => if H' a = y then v else 0
  | close _, _, v | release _, _, v | note _, _, v => v

/-- H' on Z and H elsewhere. -/
def merge (Z : Finset X) (H' H : X → Y) (x : X) : Y := if x ∈ Z then H' x else H x

/-- What is known at a node: the label, Cl, Rel, the rounds and uncoined Closes so far, the sum of the bounds of the
coined Closes, and the branch ψ H H' of the state for each pair of oracles. World L is ψ H H. -/
structure Cfg (X Y M C : Type) (n T : ℕ) where
  lab : C
  cl : Finset X
  rel : Finset X
  rounds : ℕ
  closes : ℕ
  coined : ℝ
  ψ : (X → Y) → (X → Y) → St Y M n T → ℂ

def Cfg.next (c : Cfg X Y M C n T) (o : Op X Y M C n T) (e : o.Out) : Cfg X Y M C n T where
  lab := match o with | .note l => l | _ => c.lab
  cl := match o, e with
    | .close Z, _ => c.cl ∪ Z | @Op.coin _ _ _ _ _ _ _ _ _ _ _ Z _ _ _, e => c.cl ∪ Z e | _, _ => c.cl
  rel := match o with | .release Z => c.rel ∪ Z | _ => c.rel
  rounds := match o with | .round _ => c.rounds + 1 | _ => c.rounds
  closes := match o with | .close _ => c.closes + 1 | _ => c.closes
  coined := match o with | @Op.coin _ _ _ _ _ _ _ _ _ _ _ _ b _ _ => c.coined + b | _ => c.coined
  ψ H H' := o.kraus (merge c.rel H' H) H' e (c.ψ H H')

def Cfg.start [Inhabited M] [Inhabited C] : Cfg X Y M C n T :=
  ⟨default, ∅, ∅, 0, 0, 0, fun _ _ w => if w = (0, default, 0) then 1 else 0⟩

/-- The sum of f over the inner nodes and of g over the leaves. -/
def Prog.sum (f : Cfg X Y M C n T → Op X Y M C n T → ℝ) (g : Cfg X Y M C n T → ℝ) : Prog X Y M C n T → Cfg X Y M C n T → ℝ
  | stop, c => g c
  | step o k, c => f c o + ∑ e, (k e).sum f g (c.next o e)
/-- q holds at every inner node. -/
def Prog.All (q : Cfg X Y M C n T → Op X Y M C n T → Prop) : Prog X Y M C n T → Cfg X Y M C n T → Prop
  | stop, _ => True
  | step o k, c => q c o ∧ ∀ e, (k e).All q (c.next o e)

/-- The probability of E when v is measured. -/
def wt {W : Type} [Fintype W] (E : W → Prop) (v : W → ℂ) : ℝ := ∑ w, if E w then ‖v w‖ ^ 2 else 0
/-- The step is a round that passes, with an input in S. -/
def Op.Hits (S : Finset X) : Op X Y M C n T → St Y M n T → Prop
  | round inp, w => Fits inp w ∧ ∃ j, ∃ x ∈ S, inp w.2.1 j = some x
  | _, _ => False
def Op.IsRound : Op X Y M C n T → Prop | round _ => True | _ => False

/-! ### The compressed oracle -/

def entries (Γ : DB X Y) : ℕ := #{x | Γ x ≠ none}
/-- U = S O S on one cell, where O multiplies the values by a character and fixes ⊥. -/
def cellU (χ : AddChar Y ℂ) : Matrix (Option Y) (Option Y) ℂ := swap * diagonal (fun v => v.elim 1 χ) * swap
/-- The block with inputs A and characters χ. -/
def block (A : Finset X) (χ : X → AddChar Y ℂ) : Matrix (DB X Y) (DB X Y) ℂ := bat A fun x => cellU (χ x)
/-- A step as it acts on registers and database: S O S, where an empty cell answers 0. -/
def Cfg.cstep (c : Cfg X Y M C n T) (H' : X → Y) (o : Op X Y M C n T) (e : o.Out) (v : St Y M n T × DB X Y → ℂ) :
    St Y M n T × DB X Y → ℂ :=
  let S := onSnd fun _ : St Y M n T => (tens fun _ => swap : Matrix (DB X Y) (DB X Y) ℂ)
  S fun b => o.kraus (merge c.rel H' fun x => (b.2 x).getD 0) H' e (fun w => S v (w, b.2)) b.1
/-- The compressed state, when H' is fixed. -/
def Cfg.camp (c : Cfg X Y M C n T) (H' : X → Y) (b : St Y M n T × DB X Y) : ℂ := amp (c.ψ · H') b.1 b.2
/-- ‖Bad U (1 − Bad) ψ‖² at a node. -/
def Cfg.leak (c : Cfg X Y M C n T) (H' : X → Y) (Bad : C → DB X Y → Prop) (o : Op X Y M C n T) : ℝ :=
  ∑ e, wt (fun b => Bad c.lab b.2) (c.cstep H' o e (cut (fun b => ¬ Bad c.lab b.2) (c.camp H')))

namespace Prog
variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T)
def nodes (f : Cfg X Y M C n T → Op X Y M C n T → ℝ) : ℝ := P.sum f (fun _ => 0) .start
def leaves (g : Cfg X Y M C n T → ℝ) : ℝ := P.sum (fun _ _ => 0) g .start

/-- At most D rounds on each branch. -/
def Depth (D : ℕ) : Prop := P.All (fun c o => o.IsRound → c.rounds < D) .start
/-- Calls and Releases are at closed points. -/
def Legal : Prop := P.All (fun c o => (∀ a, o = .call a → a ∈ c.cl) ∧ ∀ Z, o = .release Z → Z ⊆ c.cl) .start
/-- At most N uncoined Closes on each branch. -/
def Closes (N : ℕ) : Prop := P.All (fun c o => ∀ Z, o = .close Z → c.closes < N) .start
/-- The bounds of the coined Closes add up to at most p on each branch. -/
def Coined (p : ℝ) : Prop := P.All (fun c o => ∀ e, (c.next o e).coined ≤ p) .start
/-- No closed call, uncoined Close or Release. -/
def Plain : Prop := P.All (fun _ o => (∀ a, o ≠ .call a) ∧ (∀ Z, o ≠ .close Z) ∧ ∀ Z, o ≠ .release Z) .start

/-- The probability of E under the oracles H and H'. -/
def pr (H H' : X → Y) (E : C → St Y M n T → Prop) : ℝ := P.leaves fun c => wt (E c.lab) (c.ψ H H')
/-- The squared distance of the final states under H₁ and under H₂. -/
def gap (H₁ H₂ H' : X → Y) : ℝ := P.leaves fun c => nm (c.ψ H₁ H' - c.ψ H₂ H') ^ 2
/-- The sum over the rounds of the probability of an input in S. -/
def hits (H H' : X → Y) (S : Finset X) : ℝ := P.nodes fun c o => wt (o.Hits S) (c.ψ H H')

/-! ### The two worlds of K3 -/
def prL (E : C → St Y M n T → (X → Y) → Prop) : ℝ := 𝔼 H, P.pr H H fun l w => E l w H
def prR (E : C → St Y M n T → (X → Y) → Prop) : ℝ :=
  𝔼 H, 𝔼 H', P.leaves fun c => wt (fun w => E c.lab w (merge c.cl H' H)) (c.ψ H H')
/-- The distance Δ: world R against world L with the merged oracle. -/
def dist : ℝ := √(𝔼 H, 𝔼 H', P.leaves fun c => nm (c.ψ (merge c.cl H' H) (merge c.cl H' H) - c.ψ H H') ^ 2)
/-- The sum of the α_s. -/
def alpha : ℝ := 𝔼 H, 𝔼 H', P.nodes fun c o => wt (o.Hits (c.cl \ c.rel)) (c.ψ H H')
/-- β for the uncoined Close that has r others before it. -/
def beta (r : ℕ) : ℝ := 𝔼 H', P.nodes fun c o => match o with
  | .close Z => if c.closes = r then compressed (c.ψ · H') fun _ Γ => ∃ x ∈ Z \ c.cl, Γ x ≠ none else 0
  | _ => 0

/-- The run of K3b, in which each coined step resamples the oracle on its set. The event also reads whether some set has
met an earlier one. -/
def resampled (E : C → St Y M n T → (X → Y) → Prop → Prop) :
    Prog X Y M C n T → C → Finset X → Prop → (X → Y) → (St Y M n T → ℂ) → ℝ
  | stop, l, _, ov, H, v => wt (fun w => E l w H ov) v
  | step (@Op.coin _ _ _ _ _ _ _ _ _ _ μ Z _ _ _) k, l, U, ov, H, v =>
    ∑ e, 𝔼 G, resampled E (k e) l (U ∪ Z e) (ov ∨ ¬ Disjoint U (Z e)) (merge (Z e) G H) ((√(μ.p e) : ℂ) • v)
  | step (.note l) k, _, U, ov, H, v => resampled E (k ()) l U ov H v
  | step o k, l, U, ov, H, v => ∑ e, resampled E (k e) l U ov H (o.kraus H H e v)
def prF (E : C → St Y M n T → (X → Y) → Prop → Prop) : ℝ :=
  𝔼 H, P.resampled E default ∅ False H fun w => if w = (0, default, 0) then 1 else 0

/-! ### Bad databases -/
variable (H' : X → Y) (Bad : C → DB X Y → Prop)
/-- The probability of an event of the label, the registers and the database of H, at the end. -/
def cpr (E : C → St Y M n T → DB X Y → Prop) : ℝ := P.leaves fun c => compressed (c.ψ · H') (E c.lab)
/-- The sum, over the challenger's steps, of the probability that Bad holds after the step and not before. -/
def eta : ℝ := P.nodes fun c o => compressed (c.ψ · H') fun _ Γ => ¬ Bad c.lab Γ ∧ ∃ l, o = .note l ∧ Bad l Γ
/-- ‖Bad U (1 − Bad) ψ‖² for the round that has s others before it. -/
def leak (s : ℕ) : ℝ := P.nodes fun c o => if o.IsRound ∧ c.rounds = s then c.leak H' Bad o else 0
end Prog

end OracleKit
