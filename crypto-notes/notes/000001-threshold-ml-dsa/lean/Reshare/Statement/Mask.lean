import Reshare.Statement.Shift

/-!
# Resharing under an opened mask

The tree of runs of `Statement/Shift`, in the form that opens the secret less a dealt mask. Each dealer draws a uniform
mask, deals it on a fresh random polynomial, and publishes its share, times its Lagrange weight, less the mask. Each party
adds the points that it receives and the published values. The reader sees all published values from the start, one for
each run and dealer, which is more than their sum shows. A read of a place also shows the masks that it drew.

Dealers are honest and channels are ideal, as there. Pads on the published values, checks, a mask that is drawn as an
integer between two moduli, and masks that are extracted from the values of several dealers are not in the model.
-/

namespace Reshare.Mask
open Shift

variable {F P : Type} [Field F] [DecidableEq P] (p : Plan F P)

/-- One value for each run and dealer. -/
abbrev Table : Type := Fin p.runs → P → F

/-- The share of party i in sharing k, for the secret s and the masks m. -/
noncomputable def share (s : F) (ω : Coins p) (m : Table p) : ℕ → P → F
  | 0, i => s + poly ω.1 (p.x i)
  | r + 1, i =>
    if h : r < p.runs then
      ∑ j ∈ p.dealers r, (m ⟨r, h⟩ j + poly (ω.2 ⟨r, h⟩ j) (p.x i)) +
        ∑ j ∈ p.dealers r, (weight p (p.dealers r) j * share s ω m (p.source r) j - m ⟨r, h⟩ j)
    else 0
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (p.source_le r)

/-- What each dealer publishes. Other entries are zero. -/
noncomputable def opened (s : F) (ω : Coins p) (m : Table p) : Table p := fun r j =>
  if j ∈ p.dealers r then weight p (p.dealers r) j * share p s ω m (p.source r) j - m r j else 0

/-- The view of a place: its share, the points of masks dealt to it in the run that made its sharing, and its own
polynomial and mask in each run in which it deals. -/
noncomputable def view (s : F) (ω : Coins p) (m : Table p) (a : Place p) : View p × (Fin p.runs → F) :=
  ((share p s ω m a.1 a.2,
    fun r j => if r.val + 1 = a.1.val ∧ j ∈ p.dealers r then m r j + poly (ω.2 r j) (p.x a.2) else 0,
    fun r => if p.source r = a.1.val ∧ a.2 ∈ p.dealers r then ω.2 r a.2 else 0),
    fun r => if p.source r = a.1.val ∧ a.2 ∈ p.dealers r then m r a.2 else 0)

/-- A read, as the reader keeps it. -/
abbrev Entry : Type := Place p × View p × (Fin p.runs → F)

/-- The parties of sharing k that were read. -/
def exposed (τ : List (Entry p)) (k : ℕ) : Finset P :=
  ((τ.filter fun e => e.1.1.val = k).map fun e => e.1.2).toFinset

open Classical in
/-- The number of coins and masks under which o is published and the reader, who knows o, sees the transcript τ. -/
noncomputable def count [Fintype F] [Fintype P] (s : F) (next : Table p → List (Entry p) → Place p)
    (n : ℕ) (o : Table p) (τ : List (Entry p)) : ℕ :=
  (Finset.univ.filter fun c : Coins p × Table p =>
    opened p s c.1 c.2 = o ∧ transcript (next o) (view p s c.1 c.2) n = τ).card

/-- **Secrecy.** The published values with a transcript that reads at most degree k places of each sharing k have the
same chance under any two secrets. -/
def Hides : Prop :=
  ∀ (F P : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] (p : Plan F P)
    (next : Table p → List (Entry p) → Place p) (n : ℕ) (o : Table p) (τ : List (Entry p)),
    (∀ k, (exposed p τ k).card ≤ p.degree k) →
      ∀ s s' : F, count p s next n o τ = count p s' next n o τ

/-- **Correctness.** More than degree k shares of any sharing k give the secret. -/
def Keeps : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq P] (p : Plan F P) (s : F) (ω : Coins p) (m : Table p) (k : ℕ)
    (S : Finset P), k ≤ p.runs → p.degree k < S.card →
      ∑ j ∈ S, weight p S j * share p s ω m k j = s

end Reshare.Mask
