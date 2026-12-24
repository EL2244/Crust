import Nunatak.Engine.Statement.CheckFs
import Nunatak.Engine.Proof.Check.Sound
/-! # Fiat-Shamir: tables, chains and the bad set

A run's random oracles are a table from calls to answers. A *chain* of level `ℓ` in a table is what the verifiers would
read for a statement and `ℓ` levels: the digests of the statement and of the levels, the first coin call (the weights, whose
first entry `h` starts the chain) and the coin calls of the points of the first `ℓ` levels, each with the inputs that the
earlier answers fix. A table is *bad* if two digest calls share an answer, or if it holds a chain of a statement with a false relation whose last coin left a doomed state. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

/-! ## Tables under random oracles -/

section Tables
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- An entry of the table stays through a run. -/
theorem ro_keeps {α : Type} (p : Prog Z V α) {T : Tab V} {z : Z} {v : V z} (hT : T z = some v) :
    ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = some v :=
  lawWith_inv (Inv := fun T' : Tab V => T' z = some v) (fun x T' hT' r hr => by
    obtain ⟨h1, h2⟩ := mem_ro ν hr
    rw [h1]
    by_cases e : x = z
    · subst e; rw [update_self, h2 v hT']
    · rw [update_of_ne (Ne.symm e)]; exact hT') p hT

/-- After a call, its answer is in the table for the rest of the run. -/
theorem mem_call_bind {α : Type} {z : Z} {k : V z → Prog Z V α} {T : Tab V} {r : α × Tab V}
    (hr : r ∈ (lawWith (ro ν) (call z >>= k) T).support) :
    ∃ a, r.2 z = some a ∧ r ∈ (lawWith (ro ν) (k a) (update T z (some a))).support := by
  rw [mem_lawWith_seq] at hr
  obtain ⟨q, hq, hr⟩ := hr
  rw [lawWith_call] at hq
  obtain ⟨h1, -⟩ := mem_ro ν hq
  refine ⟨q.1, ?_, by rw [← h1]; exact hr⟩
  exact ro_keeps ν _ (by rw [h1, update_self]) r hr

end Tables

/-! ## Chains -/

section Chains
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- A table's answer to a coin call, as a pair of weights and a point. -/
def coinAt {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (gs : List Dg) (cs : List E) : Option ((Fin nr → E) × E) :=
  T (.coin gs cs)

/-- A table's answer to a digest call. -/
def digAt {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (y : X ⊕ (ℕ → E)) : Option Dg := T (.dig y)

/-- The digests that the coin call of level `k` of a chain reads: `g 0, …, g k`. -/
def gsOf (g : ℕ → Dg) (k : ℕ) : List Dg := (List.range (k + 1)).map g

/-- The earlier coins that the coin call of level `k` reads: none for `k = 0` (the first call, on `g 0`, which gives the
weights); for `k ≥ 1`, `h` and the points `zs 0, …, zs (k - 2)`. It gives the point `zs (k - 1)`. -/
def csOf (h : E) (zs : ℕ → E) (k : ℕ) : List E := if k = 0 then [] else h :: (List.range (k - 1)).map zs

/-- A chain of level `ℓ` in the table: the statement `x` and the levels `ms 0, …, ms (ℓ - 1)` have the digests `g 0, …, g ℓ`,
the first coin call gives the weights `w`, and the coin call of level `k` gives the point `zs (k - 1)`, for `k` from 1 to
`ℓ`. -/
def InT (nr : ℕ) (T : Tab (FsAns X E Dg nr)) (ℓ : ℕ) (x : X) (ms : ℕ → ℕ → E) (g : ℕ → Dg) (w : Fin nr → E)
    (zs : ℕ → E) : Prop :=
  digAt T (.inl x) = some (g 0) ∧ (∀ i < ℓ, digAt T (.inr (ms i)) = some (g (i + 1))) ∧
  (∃ z, coinAt T (gsOf g 0) [] = some (w, z)) ∧
  ∀ k, 1 ≤ k → k ≤ ℓ → ∃ w', coinAt T (gsOf g k) (csOf (weights w 0) zs k) = some (w', zs (k - 1))

/-- The state of a chain moved from doomed to not doomed at its last coin: with a false relation, the weights leave every
lane's claim true (`ℓ = 0`), or the point of level `ℓ - 1` leaves the doomed state after `ℓ - 1` points. -/
def ChainBad (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (ℓ : ℕ) (x : X) (ms : ℕ → ℕ → E)
    (w : Fin pr.length → E) (zs : ℕ → E) : Prop :=
  ¬ Holds pr (inst x).u (inst x).v (inst x).l₁ (inst x).l₂ ∧
  (ℓ = 0 ∨ Doomed φ nd pr (inst x).u (inst x).v (inst x).l₁ (inst x).l₂ (weights w) (inst x).st₁ (inst x).pv
    (fun i => ms i) (fun i => zs i) (ℓ - 1)) ∧
  ¬ Doomed φ nd pr (inst x).u (inst x).v (inst x).l₁ (inst x).l₂ (weights w) (inst x).st₁ (inst x).pv
    (fun i => ms i) (fun i => zs i) ℓ

/-- Two digest calls with one answer. -/
def DigColl (nr : ℕ) (T : Tab (FsAns X E Dg nr)) : Prop :=
  ∃ (y y' : X ⊕ (ℕ → E)) (d : Dg), y ≠ y' ∧ digAt T y = some d ∧ digAt T y' = some d

/-- The bad set. -/
def Bad (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (T : Tab (FsAns X E Dg pr.length)) : Prop :=
  DigColl pr.length T ∨ ∃ ℓ ≤ 5, ∃ x ms g w zs, InT pr.length T ℓ x ms g w zs ∧ ChainBad φ nd pr inst ℓ x ms w zs

end Chains
end Nunatak.Engine.Check
