import Quantum.Proof.Bridge
import Common.Prog
import Common.Oracle
/-! # Joint states over finite cells

A joint state gives a vector for each table h. Degree counts the cells that a term reads, and the total influence of a
state is at most its degree times its squared norm. These are tools of the proofs, and no claim names them. -/
noncomputable section
namespace Quantum.Joint
open Classical Common Finset
variable {C Y M Q β : Type} {R : Q → Type} {S : Regs}

/-- f reads the cells of A alone. -/
def Junta (A : Finset C) (f : (C → Y) → M) : Prop := ∀ h h', (∀ c ∈ A, h c = h' c) → f h = f h'
/-- f is a sum of terms that each read at most s cells. -/
inductive Deg [AddCommMonoid M] (s : ℕ) : ((C → Y) → M) → Prop
  | junta (A : Finset C) (f : (C → Y) → M) : A.card ≤ s → Junta A f → Deg s f
  | add {f g : (C → Y) → M} : Deg s f → Deg s g → Deg s (f + g)
/-- The value of a routine whose calls rd answers. It is 0 at a draw or at a call that rd leaves open. -/
def value [Zero β] (rd : (x : Q) → Option (R x)) : Prog Q R β → β
  | .ret b => b
  | .draw .. => 0
  | .ask x k => (rd x).elim 0 fun r => value rd (k r)
/-- The answer to each call reads at most n cells. -/
def Local (rd : (C → Y) → (x : Q) → Option (R x)) (n : ℕ) : Prop := ∀ x, ∃ A : Finset C, A.card ≤ n ∧ Junta A (rd · x)

abbrev State (C Y : Type) (S : Regs) := (C → Y) → S.Basis → ℂ
/-- The table h with the cells of L taken from u. -/
def reset (L : Finset C) (u h : C → Y) : C → Y := fun c => if c ∈ L then u c else h c
/-- The branch of a classical call at c that returns y. -/
def cut (c : C) (y : Y) (Ψ : State C Y S) : State C Y S := fun h => if h c = y then Ψ h else 0
/-- A layer on joint states. -/
def lay (rd : (C → Y) → (x : Q) → Option (R x)) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (Ψ : State C Y S) :
    State C Y S := fun h => shift l (fun x => value (rd h) (f x)) (Ψ h)
variable [Fintype C] [Fintype Y]
/-- The mean squared norm over uniform tables. -/
def nrm (Ψ : State C Y S) : ℝ := (∑ h, mass (Ψ h)) / Fintype.card (C → Y)
/-- The mean over the cells of L. -/
def avg (L : Finset C) (Ψ : State C Y S) : State C Y S := fun h z => (∑ u, Ψ (reset L u h) z) / Fintype.card (C → Y)
/-- The part of the squared norm that reads the cells of L. -/
def rough (L : Finset C) (Ψ : State C Y S) : ℝ := nrm (Ψ - avg L Ψ)

/-- How degrees move. -/
def Degrees : Prop := ∀ (C Y Q : Type) (R : Q → Type) (S : Regs) [Fintype C] [Fintype Y] (Ψ : State C Y S) (s : ℕ), Deg s Ψ →
  (∀ s', s ≤ s' → Deg s' Ψ) ∧ (∀ c y, Deg (s + 1) (cut c y Ψ)) ∧ (∀ A : Matrix S.Basis S.Basis ℂ, Deg s fun h => A.mulVec (Ψ h)) ∧
  (∀ L, Deg s (avg L Ψ)) ∧ ∀ (rd : (C → Y) → (x : Q) → Option (R x)) n o J l f, Local rd n → (∀ x, Law.Plain o (f x) J) →
    Deg (s + n * J * l.card) (lay rd l f Ψ)
/-- Norms under the steps of a run, the split at avg, and the bound on influence. -/
def Norms : Prop := ∀ (C Y : Type) (S : Regs) [Fintype C] [Fintype Y] [Nonempty Y] (Ψ Φ : State C Y S) (L : Finset C),
  (∀ ψ, nrm (fun _ : C → Y => ψ : State C Y S) = mass ψ) ∧ (∀ c, ∑ y, nrm (cut c y Ψ) = nrm Ψ) ∧
  (∀ u : C → Y, avg L (fun h => Ψ (reset L u h)) = fun h => Ψ (reset L u h)) ∧
  (∑ u, nrm fun h => Ψ (reset L u h)) / Fintype.card (C → Y) = nrm Ψ ∧
  (∑ u, nrm ((fun h => Ψ (reset L u h)) - avg L Ψ)) / Fintype.card (C → Y) = rough L Ψ ∧
  nrm (avg L Φ + (Ψ - avg L Ψ)) = nrm (avg L Φ) + rough L Ψ ∧ rough L Ψ ≤ ∑ c ∈ L, rough {c} Ψ ∧
  ∀ s, Deg s Ψ → ∑ c, rough {c} Ψ ≤ s * nrm Ψ
end Quantum.Joint
