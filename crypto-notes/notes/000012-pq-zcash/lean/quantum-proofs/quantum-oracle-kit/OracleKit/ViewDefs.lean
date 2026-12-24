import OracleKit.Derived
/-! Views, and the commitment of K3. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- The steps that act on the attacker or on H, latest first, each with its entry, with Rel and with H' on Rel. -/
abbrev View (X Y M C : Type) (n T : ℕ) [Fintype Y] [Fintype M] := List (Σ o : Op X Y M C n T, o.Out × Finset X × (X → Y))
def Op.Seen : Op X Y M C n T → Prop
  | act .. | round _ | @read _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False
/-- A step that makes no closed call, closes and releases nothing. -/
def Op.Open : Op X Y M C n T → Prop
  | @coin _ _ _ _ _ _ _ _ _ _ _ Z b _ _ => (∀ e, Z e = ∅) ∧ b = 0
  | close _ | release _ | call _ => False
  | _ => True

namespace Prog
/-- The sum of f over the inner nodes, where f also reads the view. -/
def views (H' : X → Y) (f : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → ℝ) :
    Prog X Y M C n T → View X Y M C n T → Cfg X Y M C n T → ℝ
  | stop, _, _ => 0
  | step o k, V, c => f V c o + ∑ e, views H' f (k e) (if o.Seen then ⟨o, e, c.rel, merge c.rel H' 0⟩ :: V else V) (c.next o e)

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T)
def Open : Prop := P.All (fun _ o => o.Open) .start
/-- The probability in world R of passing a node with property A, for properties that hold once on a branch. -/
def passes (A : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → (X → Y) → Prop) : ℝ :=
  𝔼 H', P.views H' (fun V c o => if A V c o H' then 𝔼 H, nm (c.ψ H H') ^ 2 else 0) [] .start
variable {W : Type} (w : C → (X → Y) → W)
/-- Pr[x ∈ Cl ∖ Rel | w, V] ≤ e at each round, where V includes the round's inputs. -/
def Hidden (e : ℝ) : Prop := ∀ V inp a x,
  P.passes (fun V' c o H' => (V' = V ∧ o = .round inp ∧ w c.lab H' = a) ∧ x ∈ c.cl \ c.rel)
    ≤ e * P.passes fun V' c o H' => V' = V ∧ o = .round inp ∧ w c.lab H' = a
/-- The same, for the rounds at the nodes that satisfy who. -/
def HiddenFrom (who : Cfg X Y M C n T → Prop) (e : ℝ) : Prop := ∀ V inp a x,
  P.passes (fun V' c o H' => (V' = V ∧ o = .round inp ∧ w c.lab H' = a ∧ who c) ∧ x ∈ c.cl \ c.rel)
    ≤ e * P.passes fun V' c o H' => V' = V ∧ o = .round inp ∧ w c.lab H' = a ∧ who c
/-- The part of the sum of the α_s that comes from the rounds at the nodes that satisfy who. -/
def alphaBy (who : Cfg X Y M C n T → Prop) : ℝ :=
  𝔼 H, 𝔼 H', P.nodes fun c o => if who c then wt (o.Hits (c.cl \ c.rel)) (c.ψ H H') else 0
/-- The other rounds have no input in Cl ∖ Rel. -/
def Misses (who : Cfg X Y M C n T → Prop) : Prop :=
  P.All (fun c o => ¬ who c → ∀ H H' u, c.ψ H H' u ≠ 0 → ¬ o.Hits (c.cl \ c.rel) u) .start
/-- Pr[x ∈ Z | w, V, the uncoined Close with r others before it happens now] ≤ e. -/
def Unguessed (r : ℕ) (e : ℝ) : Prop := ∀ V a x,
  P.passes (fun V' c o H' => V' = V ∧ w c.lab H' = a ∧ c.closes = r ∧ ∃ Z, o = .close Z ∧ x ∈ Z)
    ≤ e * P.passes fun V' c o H' => V' = V ∧ w c.lab H' = a ∧ c.closes = r ∧ ∃ Z, o = .close Z
end Prog

omit [Fintype X] in
theorem one_salt {S : Type} [Fintype S] (pt : S ↪ X) (x : X) (a : ℝ) (a0 : 0 ≤ a) :
    ∑ s, (if x ∈ ({pt s} : Finset X) then a else 0) ≤ a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left a0 (by
    exact_mod_cast card_le_one.2 fun s h t k => pt.injective (by simp at h k; exact h.symm.trans k))
variable {S : Type} [Fintype S] [Nonempty S] (pt : S ↪ X)
/-- Draw a salt s and close the point pt s. -/
def salt : Op X Y M C n T := .coin S (unif S) (fun s => {pt s}) (1 / Fintype.card S) (by positivity) fun x => by
  unfold Dist.pr unif; convert one_salt pt x (1 / Fintype.card S) (by positivity)
/-- Draw the salt and call its point. Then Q y runs on the answer y, the point is released, and O s y runs. -/
def commit (Q : Y → Prog X Y M C n T) (O : S → Y → Prog X Y M C n T) : Prog X Y M C n T :=
  .step (salt pt) fun s => .step (.call (pt s)) fun y => (Q y).andThen (.step (.release {pt s}) fun _ => O s y)
/-- Draw a salt and close nothing. -/
def draw (S : Type) [Fintype S] [Nonempty S] : Op X Y M C n T := .coin S (unif S) (fun _ => ∅) 0 le_rfl fun _ => by simp [Dist.pr]
/-- Draw the salt, let A run, and only then close the point. -/
def late (A : Prog X Y M C n T) : Prog X Y M C n T :=
  .step (draw S) fun s => A.andThen (.step (.close {pt s}) fun _ => .stop)

end OracleKit
