import Adaptive.Statement.Views

/-!
# A pool of values with no owner

Each party draws coins from one set, and only a sum over all parties but one, `h`, is shown until a
party is corrupted. A simulator that does not know `h` draws a pool with one element fewer than
there are parties, shows the sum over the pool, and hands the next element to each party that is
corrupted.
-/

namespace Adaptive.Pool

variable {m : ℕ} {X M : Type} [AddCommMonoid M]

/-- Ask for the sum, or corrupt a party. -/
inductive Act (m : ℕ)
  | total
  | corrupt (i : Fin (m + 1))

/-- A sum, the coins of a party, or nothing. -/
inductive Out (X M : Type)
  | sum (y : M)
  | coins (x : X)
  | nothing

/-- Each party other than `h` owns its coins from the start. -/
def owned (f : X → M) (h : Fin (m + 1)) : System (Act m) (Out X M) ({i // i ≠ h} → X)
  | _, .total, t => .sum (∑ i, f (t i))
  | _, .corrupt i, t => if e : i ≠ h then .coins (t ⟨i, e⟩) else .nothing

/-- The parties in the order of their first corruption, oldest first. -/
def order : List (Act m) → List (Fin (m + 1))
  | [] => []
  | .total :: as => order as
  | .corrupt i :: as => if i ∈ order as then order as else order as ++ [i]

/-- The pool: the party that is corrupted in place `j` gets the element `j`. -/
def pooled (f : X → M) : System (Act m) (Out X M) (Fin m → X)
  | _, .total, t => .sum (∑ j, f (t j))
  | as, .corrupt i, t =>
    if e : (order (.corrupt i :: as)).idxOf i < m then .coins (t ⟨_, e⟩) else .nothing

/-- **Pool.** On events in which `h` is not corrupted the two systems agree, and the second does
not depend on `h`. -/
def Claim : Prop :=
  ∀ (m : ℕ) (X M : Type) [Fintype X] [AddCommMonoid M] (f : X → M) (h : Fin (m + 1))
    (env : Env (Act m) (Out X M)) (n : ℕ) (W : List (Act m × Out X M) → Prop),
    (∀ v, W v → h ∉ order (v.map Prod.fst)) →
    chance (owned f h) env n W = chance (pooled f) env n W

end Adaptive.Pool
