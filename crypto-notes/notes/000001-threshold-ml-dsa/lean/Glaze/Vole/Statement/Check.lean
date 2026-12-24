import Common.Dist
import Common.Oracle
/-! # The check at degree 19 (Lemma P6)

A prover holds values `w` in `F` with MACs `m` in `K`, and a verifier holds `Δ` and the keys `m + w Δ`. The claims hold for each finite field `K` over `F`
(`Hides` for those of degree 5), and `Figures` gives the fields of proofs/glaze-vole.md.

**The model of (b).** Constraints, witness, keys and the rule for the weights are fixed, and all messages are read at once. Keys may differ by message on one
position, as in the shared form. That later constraints, witnesses and keys may follow earlier
messages is Lemma Z of proofs/glaze-vole-steps.md, an induction with this claim as its step. The clause on an honest verifier is for one message and a fixed `∑
χ_l g_l`. It is not joined to the first here, and Lemma Z joins them.

**The model of (c).** The stores are ideal. An input `x` of the hash names a store, the constraints and the values `w = d + u`, which stands for the premise that a query follows the dealing of the positions that it reads. The
adversary picks inputs, MACs, masks and coefficients at any time, and the calls of the hash count those of the checks. A failed guess ends all stores of its chain (S2), and a failed check ends nothing.

**The count of chains.** A term `19 Q_c/P⁵` for `Q_c` checks in all would be too small. `Short` shows that the chance grows with the number of chains times the
checks, and `Sound` and Lemma P6 (c) of proofs/glaze-vole.md have this factor. -/
noncomputable section
namespace Glaze.Vole
open Common Finset Polynomial Function
open scoped Classical

/-- The chance of an event. -/
def chance {α : Type} (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal

section Check
variable {F K V L : Type} [Field F] [Field K] [Algebra F K] [Fintype L] (f : L → MvPolynomial V F) (χ : L → K)
/-- `g_l`. -/
def lifted (φ : MvPolynomial V F) (m : V → K) (w : V → F) : K[X] :=
  ∑ e ∈ range 20, MvPolynomial.aeval (fun v => C (m v) + C (algebraMap F K (w v)) * X) (MvPolynomial.homogeneousComponent e φ) * X ^ (19 - e)
/-- `A*`. -/
def mask (M U : Fin 18 → K) : K[X] := ∑ s, (C (M s) + C (U s) * X) * X ^ s.val
/-- The coefficients `U₀, …, U₁₈` of an honest prover. -/
def sent (m : V → K) (w : V → F) (M U : Fin 18 → K) (e : Fin 19) : K := (∑ l, C (χ l) * lifted (f l) m w + mask M U).coeff e
/-- The verifier's side of the equation at Answer, on the keys `k` of the values and `κ` of the masks. -/
def side (Δ : K) (k : V → K) (κ : Fin 18 → K) : K :=
  ∑ l, χ l * ∑ e ∈ range 20, MvPolynomial.aeval k (MvPolynomial.homogeneousComponent e (f l)) * Δ ^ (19 - e) + ∑ s, κ s * Δ ^ s.val
/-- The check on the keys of the values `(w, m)` and of the masks `(U, M)`. -/
def Passes (Δ : K) (m : V → K) (w : V → F) (M U : Fin 18 → K) (Y : Fin 19 → K) : Prop :=
  side f χ Δ (fun v => m v + w v • Δ) (fun s => M s + U s * Δ) = ∑ e, Y e * Δ ^ e.val
/-- `G`. -/
def gap (m : V → K) (w : V → F) (M U : Fin 18 → K) (Y : Fin 19 → K) : K[X] := ∑ l, C (χ l) * lifted (f l) m w + mask M U - ∑ e, C (Y e) * X ^ e.val
end Check

/-- **The two sides differ by `G(Δ)`**, `G` has degree at most 19 and the top coefficient `∑ χ_l f_l(w)`, and **(a)** an honest message passes. -/
def Complete : Prop := ∀ (F K V L : Type) [Field F] [Field K] [Algebra F K] [Fintype L] (f : L → MvPolynomial V F) (χ : L → K) (m : V → K) (w : V → F) (M U : Fin 18 → K),
  (∀ l, (f l).totalDegree ≤ 19) →
  (∀ Y, (∀ Δ, Passes f χ Δ m w M U Y ↔ (gap f χ m w M U Y).eval Δ = 0) ∧ (gap f χ m w M U Y).natDegree ≤ 19 ∧
    (gap f χ m w M U Y).coeff 19 = ∑ l, MvPolynomial.eval w (f l) • χ l) ∧
  ((∀ l, MvPolynomial.eval w (f l) = 0) → ∀ Δ, Passes f χ Δ m w M U (sent f χ m w M U))

/-- Five values of `F` as one element of `K`. -/
def pack {F K : Type} [Field F] [Field K] [Algebra F K] (e : Module.Basis (Fin 5) F K) (x : Fin 5 → F) : K := ∑ b, x b • e b

/-- **(b) Zero knowledge.** The positions `D` each serve one difference, message `j` reads them at `at' j`, and its 90 masks are its own. For all keys `Δ`, `k` and `κ` and each rule `χ` for the weights, the differences and
`U₁, …, U₁₈` of all messages are uniform and independent, and `U₀` closes the check. Toward an honest verifier all 19 coefficients are uniform. -/
def Hides : Prop := ∀ (F K V L D J : Type) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype L] [Fintype D] [Fintype J] (e : Module.Basis (Fin 5) F K),
  (∀ (f : J → L → MvPolynomial V F) (χ : (D → F) → J → L → K) (at' : J → V → D) (w : D → F) (Δ : J → K) (k : J → V → K) (κ : J → Fin 18 → K),
    (∀ j l, (f j l).totalDegree ≤ 19) → (∀ j l, MvPolynomial.eval (w ∘ at' j) (f j l) = 0) →
    (unif ((D → F) × (J → Fin 18 → Fin 5 → F))).map (fun x => (w - x.1, fun j => sent (f j) (χ (w - x.1) j) (fun v => k j v - x.1 (at' j v) • Δ j) (w ∘ at' j)
      (fun s => κ j s - pack e (x.2 j s) * Δ j) fun s => pack e (x.2 j s))) =
    (unif ((D → F) × (J → Fin 18 → K))).map fun x => (x.1, fun j => (Fin.cons
      (side (f j) (χ x.1 j) (Δ j) (fun v => k j v + x.1 (at' j v) • Δ j) (κ j) - ∑ s, x.2 j s * Δ j ^ (s.val + 1)) (x.2 j) : Fin 19 → K))) ∧
  ∀ A : K[X], (unif ((Fin 18 → K) × (Fin 18 → K))).map (fun x (i : Fin 19) => (A + mask x.1 x.2).coeff i) = unif _

/-! ## Soundness, as a game -/
/-- Stores lie in chains, and an input of the hash names its store, constraints and values. -/
structure Scene (F V L : Type) [Field F] where
  (Chain Store Input : Type)
  chain : Store → Chain
  store : Input → Store
  f : Input → L → MvPolynomial V F
  w : Input → V → F

namespace Scene
variable {F V L : Type} [Field F] (Γ : Scene F V L) (K : Type)
/-- A guess at the key of a store, a call of the hash for weights, and a message to check. -/
inductive Call
  | guess (s : Γ.Store) (G : Set K)
  | weigh (x : Γ.Input)
  | check (x : Γ.Input) (m : V → K) (M U : Fin 18 → K) (Y : Fin 19 → K)
def Reply : Γ.Call K → Type | .weigh _ => L → K | _ => Prop
/-- The table of the hash, the chains that have ended, and whether a check has passed with `G ≢ 0` or on a false constraint. -/
abbrev State := ((Γ.Input → Option (L → K)) × Set Γ.Chain) × Prop
variable {Γ K} [Field K] [Algebra F K] [Fintype K] [Fintype L]
/-- The honest verifiers, with the keys `Δ`. -/
def host (Δ : Γ.Store → K) : (c : Γ.Call K) → Γ.State K → PMF (Γ.Reply K c × Γ.State K)
  | .guess s G, ((T, ended), bad) => let ok := Γ.chain s ∉ ended ∧ Δ s ∈ G
    pure (ok, (T, if ok then ended else insert (Γ.chain s) ended), bad)
  | .weigh x, ((T, ended), bad) => ((Env.random fun _ => unif (L → K)).answer x T).map fun r => (r.1, (r.2, ended), bad)
  | .check x m M U Y, ((T, ended), bad) => ((Env.random fun _ => unif (L → K)).answer x T).map fun r =>
    let ok := Γ.chain (Γ.store x) ∉ ended ∧ Passes (Γ.f x) r.1 (Δ (Γ.store x)) m (Γ.w x) M U Y
    (ok, (r.2, ended), bad ∨ ok ∧ (gap (Γ.f x) r.1 m (Γ.w x) M U Y ≠ 0 ∨ ∃ l, MvPolynomial.eval (Γ.w x) (Γ.f x l) ≠ 0))
/-- The chance that this happens, for uniform keys. -/
def fooled [Fintype Γ.Store] (adv : Prog (Γ.Call K) (Γ.Reply K) Unit) : ℝ :=
  chance ((unif (Γ.Store → K)).bind fun Δ => lawWith (host Δ) adv ((fun _ => none, ∅), False)) fun r => r.2.2
/-- The checks on the chains in `A`, and the calls that read the hash. -/
def checks (A : Set Γ.Chain) : Γ.Call K → Bool | .check x .. => decide (Γ.chain (Γ.store x) ∈ A) | _ => false
def hashes : Γ.Call K → Bool | .guess .. => false | _ => true
end Scene

/-- **(c) Soundness**, for `q` checks on each chain and `h` calls of the hash. -/
def Sound : Prop := ∀ (F K V L : Type) [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype L] (Γ : Scene F V L) [Fintype Γ.Chain] [Fintype Γ.Store]
  (adv : Prog (Γ.Call K) (Γ.Reply K) Unit) (q h : ℕ), (∀ x l, (Γ.f x l).totalDegree ≤ 19) → (∀ c, adv.Calls (Scene.checks {c}) q) → adv.Calls Scene.hashes h →
  Scene.fooled adv ≤ (19 * Fintype.card Γ.Chain * q + h) / Fintype.card K

/-- **The product is needed.** Take a set `G` of keys that `q` blocks of 19 cover, so `19 q` keys for disjoint blocks. With `n` chains, `q` checks and `q + 1` calls of the hash in all, a false constraint passes with chance at least
`n |G|/|K| - C(n, 2) (|G|/|K|)²`: the cheater guesses `G` on each chain in turn. -/
def Short : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [Fintype K] (n : ℕ) (blocks : List (Finset K)) (G : Finset K), (∀ B ∈ blocks, #B = 19) → (∀ x ∈ G, ∃ B ∈ blocks, x ∈ B) →
  let Γ : Scene F Unit Unit := ⟨Fin n, Fin n, Fin n, id, id, fun _ _ => 1, fun _ _ => 0⟩
  ∃ adv : Prog (Γ.Call K) (Γ.Reply K) Unit, adv.Calls (Scene.checks .univ) blocks.length ∧ adv.Calls Scene.hashes (blocks.length + 1) ∧
    n * (#G / Fintype.card K : ℝ) - n.choose 2 * (#G / Fintype.card K : ℝ) ^ 2 ≤ @Scene.fooled F _ _ _ Γ K _ _ _ _ (Fin.fintype n) adv

end Glaze.Vole
