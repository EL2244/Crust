import Glaze.Vole.Statement.Check
/-! # A batch (Lemma P3), and the step to LPN in the shared form (Theorem 2)

Transfers and the six positions under each tree are ideal. The trees are read through their leaves: a corrupt prover lacks one uniform leaf, and the sums of a corrupt verifier give, for each place, the leaves that a prover at
this place rebuilds. The commitment to `V'` is ideal, and the simulator reads it. The map is any `F`-linear map that a uniform seed names, and `Figures` writes
the quasi-cyclic map of proofs/glaze-vole.md. LPN with static leakage is an
assumption: each bound names its solver, which runs the adversary once and forms `V(α')` for all places, about `2³¹` products on the code of that file
(computed), and maps the keys once, by three cyclic products, and time is not counted. Toward a corrupt prover there are identities and no game.
`Shared` holds no keys and its sets are not tied to `Seen.sets`, so the term `|𝒱| L/P⁵` of Theorem 2 is left to that file, as are hashes of nodes, the bits of
choice, links, stalled batches and the order of batches (Lemma P5). -/
noncomputable section
namespace Glaze.Vole.Batch
open Common Finset Function
open scoped Classical

/-! ## One tree, corrupt prover -/
section Tree
variable {F K Λ : Type} [Field F] [Field K] [Algebra F K] [Fintype Λ]
/-- The leaves `v`, with the value at `α` that makes the sum of all leaves `t`. -/
def patched (v : Λ → K) (α : Λ) (t : K) : Λ → K := update v α (t - ∑ l ∈ univ.erase α, v l)
end Tree

/-- **Corrupt prover.** For each leaf `α`, inside the block `U` or not, the keys are `v' + e Δ` for the noise `e` with `β` at `α`, the verifier's value is the
one of proofs/glaze-vole.md, and the other leaves with `s` do not read the key.
A linear map carries the correlation to the outputs. -/
def Prover : Prop := ∀ (F K Λ : Type) [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype Λ] (e : Module.Basis (Fin 5) F K) (U : Finset Λ) (α : Λ),
  (∀ (v χ : Λ → K) (β : F) (Δ mₐ : K) (x x' : Fin 5 → F) (m : Fin 5 → K), let s := mₐ + β • Δ - ∑ l, v l; let v' := patched v α (mₐ - s)
    (∀ l, v l = v' l + (if l = α then β else 0) • Δ) ∧
    ∑ l ∈ U, χ l * v l - ∑ b, e b * (m b + x b • Δ + x' b • Δ) =
      ∑ l ∈ U, χ l * v' l - ∑ b, e b * m b + ((if α ∈ U then β • χ α else 0) - pack e (x' + x)) * Δ) ∧
  (∀ k k' : K, (unif (Λ → K)).map (fun v => (update v α 0, k - ∑ l, v l)) = (unif (Λ → K)).map fun v => (update v α 0, k' - ∑ l, v l)) ∧
  ∀ (c : Λ → F) (v v' : Λ → K) (n : Λ → F) (Δ : K), (∀ l, v l = v' l + n l • Δ) → ∑ l, c l • v l = ∑ l, c l • v' l + (∑ l, c l • n l) • Δ

/-! ## LPN with static leakage -/
/-- Trees with their leaves and blocks, the outputs, and the maps that seeds name. -/
structure Code (F : Type) where
  (T Λ O H : Type)
  [fT : Fintype T] [fΛ : Fintype Λ] [fO : Fintype O] [fH : Fintype H] [nH : Nonempty H]
  used : T → Finset Λ
  [some : ∀ t, Nonempty (used t)]
  coef : H → O → (t : T) → used t → F
attribute [instance] Code.fT Code.fΛ Code.fO Code.fH Code.nH Code.some

namespace Code
variable {F : Type} [Field F] [Fintype F] (C : Code F)
abbrev Places := (t : C.T) → C.used t
abbrev Sets := (t : C.T) → Set (C.used t)
/-- The map of a seed, on values in `F` or in `K`. -/
def map {M : Type} [AddCommMonoid M] [Module F M] (h : C.H) (v : (t : C.T) → C.used t → M) (o : C.O) : M := ∑ t, ∑ l, C.coef h o t l • v t l
/-- Regular noise: one nonzero value at one place of each block. -/
def noise (α : C.Places) (β : C.T → Fˣ) (t : C.T) (l : C.used t) : F := if l = α t then β t else 0
/-- The image of the noise at the places `α`, or a uniform vector. -/
def given (real : Prop) (h : C.H) (α : C.Places) : PMF (C.O → F) := if real then (unif (C.T → Fˣ)).map fun β => C.map h (C.noise α β) else unif _
/-- An adversary names sets once, and then gets its sample. -/
structure Solver where
  σ : Type
  name : C.H → PMF σ
  sets : σ → C.Sets
  decide : σ → (C.O → F) → PMF Prop
variable {C}
def Solver.game (A : C.Solver) (real : Prop) : PMF Prop := do
  let h ← unif C.H; let α ← unif C.Places; let σ ← A.name h
  if ∀ t, α t ∈ A.sets σ t then A.decide σ (← C.given real h α) else pure False
def Solver.advantage (A : C.Solver) : ℝ := |chance (A.game True) id - chance (A.game False) id|

/-! ## One batch, corrupt verifier -/
/-- The verifier picks its keys, which may read the map, sees `β - a`, fixes the leaves for each place and the sums `s`, sees the weights and `x*`, and commits to a value or to none. With its world it then gets the prover's outputs, or the values `V`. -/
structure Verifier (C : Code F) (K : Type) where
  (σ τ ρ : Type)
  keys : C.H → PMF σ
  (Δ : σ → K) (kₐ : σ → C.T → K) (k : σ → C.T → Fin 5 → K)
  trees : σ → (C.T → F) → PMF τ
  (leaf : τ → (t : C.T) → C.used t → C.Λ → K) (sum : τ → C.T → K)
  commit : τ → ((t : C.T) → C.used t → K) → (C.T → Fin 5 → F) → PMF ρ
  value : ρ → Option (C.T → K)
  passed : ρ → (C.O → F) → (C.O → K) → PMF Prop
  failed : ρ → (C.T → K) → PMF Prop
namespace Verifier
variable {K : Type} [Field K] [Algebra F K] [Fintype K] (e : Module.Basis (Fin 5) F K) (A : Verifier C K)
/-- Step 3 with an honest prover. -/
def real : PMF Prop := do
  let h ← unif C.H; let σ ← A.keys h; let α ← unif C.Places; let β ← unif (C.T → Fˣ); let a ← unif (C.T → F); let x ← unif (C.T → Fin 5 → F)
  let τ ← A.trees σ fun t => β t - a t
  let χ ← unif ((t : C.T) → C.used t → K)
  let ρ ← A.commit τ χ fun t b => β t * e.repr (χ t (α t)) b - x t b
  let v' t := patched (A.leaf τ t (α t)) (α t) (A.kₐ σ t - a t • A.Δ σ - A.sum τ t)
  let V t := ∑ l, χ t l * v' t l - ∑ b, e b * (A.k σ t b - x t b • A.Δ σ)
  if A.value ρ = .some V then A.passed ρ (C.map h (C.noise α β)) (C.map h fun t l => v' t l) else A.failed ρ V
/-- What the simulator holds after the commitment. -/
structure Seen where
  (σ : A.σ) (d : C.T → F) (τ : A.τ) (χ : (t : C.T) → C.used t → K) (x : C.T → Fin 5 → F) (ρ : A.ρ) (h : C.H)
variable {A}
/-- The simulator's messages are uniform. -/
def seen (h : C.H) : PMF A.Seen := do
  let σ ← A.keys h; let d ← unif (C.T → F); let τ ← A.trees σ d; let χ ← unif ((t : C.T) → C.used t → K); let x ← unif (C.T → Fin 5 → F)
  pure ⟨σ, d, τ, χ, x, ← A.commit τ χ x, h⟩
/-- The keys `v^(α')` that fit a prover at `α'`, its value `V(α')`, the sets `I_s`, and the end on a sample `u`, with the keys of any place in each set. -/
def Seen.fit (s : A.Seen) (t : C.T) (α : C.used t) (l : C.used t) : K := patched (A.leaf s.τ t α) α (A.kₐ s.σ t + s.d t • A.Δ s.σ - A.sum s.τ t) l
def Seen.test (s : A.Seen) (t : C.T) (α : C.used t) : K := ∑ l, s.χ t l * s.fit t α l - ∑ b, e b * (A.k s.σ t b + s.x t b • A.Δ s.σ)
def Seen.sets (s : A.Seen) (t : C.T) : Set (C.used t) := {α | ∃ V, A.value s.ρ = .some V ∧ s.test e t α = V t}
def Seen.last (s : A.Seen) (u : C.O → F) : PMF Prop :=
  A.passed s.ρ u fun o => C.map s.h (fun t => s.fit t (Classical.epsilon (· ∈ s.sets e t))) o - u o • A.Δ s.σ
variable (A)
/-- The batch of the functionality: the simulator draws places of its own, hands on the keys, and the values are uniform. -/
def ideal : PMF Prop := do
  let s ← seen (A := A) (← unif C.H); let α ← unif C.Places
  if A.value s.ρ = .some fun t => s.test e t (α t) then s.last e (← unif _) else A.failed s.ρ fun t => s.test e t (α t)
def solver : C.Solver := ⟨A.Seen, seen, Seen.sets e, Seen.last e⟩
end Verifier

/-! ## A shared batch -/
/-- The verifiers test the places against sets, one after the other, and a failed test shows all places. The batch closes only if all tests have passed, no test follows, and only then are its values used (S5). -/
structure Shared (C : Code F) where
  ρ : Type
  run : C.H → Prog C.Sets (fun _ => Option C.Places) ρ
  closes : ρ → Prop
  used : ρ → (C.O → F) → PMF Prop
  dropped : ρ → PMF Prop
namespace Shared
variable (A : Shared C)
def game (real : Prop) : PMF Prop := do
  let h ← unif C.H; let α ← unif C.Places
  let r ← lawWith (fun I ok => pure (if ∀ t, α t ∈ I t then (none, ok) else (.some α, False))) (A.run h) True
  if r.2 ∧ A.closes r.1 then A.used r.1 (← C.given real h α) else A.dropped r.1
/-- The solver answers each test with a pass, submits the intersections, and returns 0 if the batch does not close. -/
def solver : C.Solver where
  σ := A.ρ × C.Sets
  name h := lawWith (fun I J => pure (none, fun t => J t ∩ I t)) (A.run h) fun _ => .univ
  sets r := r.2
  decide r u := if A.closes r.1 then A.used r.1 u else pure False
end Shared
end Code

/-- **Corrupt verifier.** Step 3 lies within the advantage of its solver, plus `L/|K|` for `L` places, of the ideal batch. -/
def Verifier : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Nonempty (Fˣ)] (e : Module.Basis (Fin 5) F K) (C : Code F) [Nonempty C.T] (A : C.Verifier K),
  |chance (A.real e) id - chance (A.ideal e) id| ≤ (A.solver e).advantage + (∑ t, #(C.used t) : ℕ) / Fintype.card K

/-- **The shared form.** Any number of tests costs one query of the solver. -/
def Shared : Prop := ∀ (F : Type) [Field F] [Fintype F] (C : Code F) (A : C.Shared), |chance (A.game True) id - chance (A.game False) id| = A.solver.advantage

end Glaze.Vole.Batch
