import HelpedWhiteout.Statement.Game
import Common.Hops.Statement.Boxes
/-! # Pads, corrections and masks show one sum, and shares hide the key

At a *place* of a batch, each honest helper shows its value less one pad for each honest signer. Each honest signer shows its value plus
the pads of the helpers and masks that it shares with the other signers, under a *label* of its choice. Pads and masks are random
functions that only these steps read. In the ideal box all that is shown is uniform, with one exception: if all signers show under one
label, the last one shows what makes the total equal to the sum of all values. -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
namespace Sums
variable {n : ℕ} {V Pl Θ : Type}
/-- The honest signers `S` and helpers `J` of a place come with each call. -/
inductive Call (n : ℕ) (V Pl Θ : Type)
  | lend (π : Pl) (S J : Finset (Fin n)) (j : Fin n) (y : V) | answer (π : Pl) (S J : Finset (Fin n)) (i : Fin n) (θ : Θ) (x : V)
/-- The sets of each place, the helpers that have shown, the signers that have shown with their labels, and the sum of value less shown
value at each place, which only the ideal box reads. -/
structure State (n : ℕ) (V Pl Θ : Type) where
  (sets : Pl → Option (Finset (Fin n) × Finset (Fin n))) (lent : List (Pl × Fin n)) (said : List (Pl × Fin n × Θ)) (owed : Pl → V)
inductive Cell (n : ℕ) (Pl Θ : Type) | hand (π : Pl) (j i : Fin n) | mask (π : Pl) (θ : Θ) (lo hi : Fin n)
variable [AddCommGroup V] [Fintype V]
/-- A place keeps its sets and has a signer. Each party shows once, and signers only after all helpers. -/
def Ok (s : State n V Pl Θ) : Call n V Pl Θ → Prop
  | .lend π S J j _ => (∀ e ∈ s.sets π, e = (S, J)) ∧ S.Nonempty ∧ j ∈ J ∧ (π, j) ∉ s.lent
  | .answer π S J i _ _ => (∀ e ∈ s.sets π, e = (S, J)) ∧ i ∈ S ∧ (∀ θ, (π, i, θ) ∉ s.said) ∧ ∀ j ∈ J, (π, j) ∈ s.lent
/-- The record of a call that showed `z`. -/
def State.after (s : State n V Pl Θ) : Call n V Pl Θ → V → State n V Pl Θ
  | .lend π S J j y, z => ⟨update s.sets π (S, J), (π, j) :: s.lent, s.said, update s.owed π (s.owed π + y - z)⟩
  | .answer π S J i θ x, z => ⟨update s.sets π (S, J), s.lent, (π, i, θ) :: s.said, update s.owed π (s.owed π + x - z)⟩
def real : Call n V Pl Θ → Prog (Cell n Pl Θ) (fun _ => V) V
  | .lend π S _ j y => do let u ← row S fun i => call (Cell.hand π j i); pure (y - ∑ i ∈ S, u i)
  | .answer π S J i θ x => do
    let u ← row J fun j => call (Cell.hand π j i)
    let v ← row (S.erase i) fun j => call (Cell.mask π θ (min i j) (max i j))
    pure (x + ∑ j ∈ J, u j + signed S i v)
def ideal (s : State n V Pl Θ) : Call n V Pl Θ → Prog (Cell n Pl Θ) (fun _ => V) V
  | .lend .. => sample (unif V)
  | .answer π S _ i θ x => if ∀ j ∈ S.erase i, (π, j, θ) ∈ s.said then pure (x + s.owed π) else sample (unif V)
variable (n V Pl Θ) in
/-- The box, real if `b` holds. -/
def game (b : Bool) : Game Unit (fun _ : Call n V Pl Θ => Option V) Bool :=
  box (fun _ => unif V) ⟨fun _ => none, [], [], 0⟩ (fun x s =>
    if Ok s x then (fun z => (some z, s.after x z)) <$> (if b then real x else ideal s x) else pure (none, s)) fun _ => True
end Sums
/-- **Pads and corrections show only the sum.** No caller tells the two boxes apart. -/
def OnlySums : Prop := ∀ (n : ℕ) (V Pl Θ : Type) [AddCommGroup V] [Fintype V] (B : Caller fun _ : Sums.Call n V Pl Θ => Option V),
  (Sums.game n V Pl Θ true).chance B = (Sums.game n V Pl Θ false).chance B
/-- The shares of any `T` or more parties give the key modulo `p`. -/
def Rebuilds : Prop := ∀ G : Setting, G.N < G.p → 0 < G.T → ∀ (s : Share G) a (S : Finset (Party G)), G.T ≤ #S →
  ∑ i ∈ S, lagrange S i • shares s a i = s
/-- The shares of fewer than `T` parties are uniform, whatever the key is. -/
def Hides : Prop := ∀ G : Setting, G.N < G.p → ∀ C : Finset (Party G), #C < G.T → ∀ s : Share G,
  (fun a i => if i ∈ C then shares s a i else 0) <$> unif (Fin (G.T - 1) → Share G) =
    (fun v i => if i ∈ C then v i else 0) <$> unif (Party G → Share G)
end HelpedWhiteout
