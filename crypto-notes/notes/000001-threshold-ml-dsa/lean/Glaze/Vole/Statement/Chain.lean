import Glaze.Vole.Statement.Check
/-! # The keys of a chain (Lemma P4 (c))

Each run of a chain has a uniform key. The adversary reads the keys by checks, each on a set for one key, and by tests of single values, which stand for its calls of the hash. That the view reads the keys in no other way, that
the checks pass on affine sets (`Columns.Run` for one of the two) and parts (a) and (b) of the lemma are Lemmas C1 and C2 and Theorem C of
proofs/glaze-vole-steps.md, with Theorem 3 of proofs/nunatak-ot.md for the base transfers in (b). Here each check gives one bit. The bound is for one chain, and
proofs/glaze-vole.md adds it over `Q_p` chains. -/
noncomputable section
namespace Glaze.Vole.Chain
open Common Finset Function
open scoped Classical
variable {W : Type} [AddCommGroup W]

/-- A set that is empty or a coset. Over `𝔽₂` these are the affine sets. -/
def Affine (A : Set W) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x - y + z ∈ A
/-- A check of the key of run `r` on a set that `ok` allows, and a test of one value. -/
inductive Call (ok : Set W → Prop) (n : ℕ)
  | check (r : Fin n) (A : Set W) (h : ok A)
  | test (r : Fin n) (w : W)
/-- Whether the chain has ended, the number of checks on each key, and whether a test has hit. -/
abbrev State (n : ℕ) := Prop × (Fin n → ℕ) × Prop
variable {ok : Set W → Prop} {n : ℕ}
/-- A third check on a key is refused, and so is each check after the end. If `stops` holds, a failed check ends the chain (S2). -/
def host (stops : Prop) (k : Fin n → W) : (c : Call ok n) → State n → PMF (Prop × State n)
  | .check r A _, (ended, c, hit) => if ended ∨ 2 ≤ c r then pure (False, ended, c, hit) else pure (k r ∈ A, stops ∧ k r ∉ A, update c r (c r + 1), hit)
  | .test r w, (ended, c, hit) => pure (k r = w, ended, c, hit ∨ k r = w)
/-- The chance that a test hits. -/
def hits [Fintype W] (stops : Prop) (adv : Prog (Call ok n) (fun _ => Prop) Unit) : ℝ :=
  chance ((unif (Fin n → W)).bind fun k => lawWith (host stops k) adv (False, 0, False)) fun r => r.2.2.2
def tests : Call ok n → Bool | .test .. => true | _ => false

/-- **`Q` tests hit a key with chance at most `5 Q/|W|`, however many runs the chain has.** The keys of proofs/glaze-vole.md have `|W| = 2²⁵⁶`. -/
def Keys : Prop := ∀ (W : Type) [AddCommGroup W] [Fintype W] (n Q : ℕ) (adv : Prog (Call (W := W) Affine n) (fun _ => Prop) Unit), adv.Calls tests Q →
  hits True adv ≤ 5 * Q / Fintype.card W

end Glaze.Vole.Chain
