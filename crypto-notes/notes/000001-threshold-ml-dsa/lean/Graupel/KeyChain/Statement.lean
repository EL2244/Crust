import Common.Hardness
/-! # A chain of keys rests on ring-LWE alone

An evaluation key encrypts a function of one secret key under another. If each key is encrypted under later keys alone,
no circular assumption is needed. Keys are drawn in turn. A row under key `j` holds a payload `u + v s`, where `s` is key
`j` itself and `u`, `v` are any functions of the earlier keys. This covers squares and automorphic images of earlier keys,
gadget multiples of the key itself, and the rows that multiply by an earlier secret. It does not cover the square or an
automorphic image of `s` under `s`. Each key has its own ring, modulus, count of rows and distributions. Values that the
distinguisher knows, such as the signing key in a hybrid, enter through the plan.

This is the hybrid argument alone, for any plan. It covers a variant with a chain of keys and not the main form, whose
table has a cycle. Each term is ring-LWE only if `red` is the reduction of the key into the ring of its rows and the
errors are those of the instance that is assumed. No plan of the design is given here. Four steps of the design lie outside
this claim: the rows of the generator's seed, whose residue is shown, need a split of their wide errors first; rows in a
larger ring or under a smaller modulus are read as samples in the key's own ring; the uniform halves are drawn here and
hashed from a seed in the design, so a reduction programs a random oracle; and shares of the last key enter by the
simulation of threshold decryption. Each reduction runs `D` once and makes no call of its own. -/
noncomputable section
namespace Graupel.KeyChain
open Classical Common Finset
variable {Q : Type} {R : Q → Type} {O : Type} (M I : ℕ → Type)
  [∀ j, CommRing (M j)] [∀ j, Fintype (M j)] [∀ j, Fintype (I j)]

/-- The rows under key `j`: their uniform halves and their stored halves. -/
abbrev Rows (j : ℕ) := (I j → M j) × (I j → M j)
/-- For each key: its distribution, its image in the ring of its rows, the distribution of the errors, and the two parts
of the payloads as functions of the earlier keys. -/
structure Plan (O : Type) where
  key : ℕ → PMF O
  red : (j : ℕ) → O → M j
  err : (j : ℕ) → PMF (I j → M j)
  add : (j : ℕ) → List O → I j → M j
  mul : (j : ℕ) → List O → I j → M j

variable {M I} (P : Plan M I O)
/-- Key `j` and the rows under it. -/
def stage (j : ℕ) (past : List O) : PMF (Rows M I j × O) := do
  let s ← P.key j; let a ← unif (I j → M j); let e ← P.err j
  pure ((a, fun i => a i * P.red j s + e i + (P.add j past i + P.mul j past i * P.red j s)), s)
/-- The rows under the first `j` keys, and these keys. -/
def run : ℕ → PMF (List (Σ j, Rows M I j) × List O)
  | 0 => pure ([], [])
  | j + 1 => do let x ← run j; let y ← stage P j x.2; pure (x.1 ++ [⟨j, y.1⟩], y.2 :: x.2)
variable (M I) in
/-- Uniform rows in the places of `n` keys from key `j` on. -/
def blank : ℕ → ℕ → PMF (List (Σ j, Rows M I j))
  | _, 0 => pure []
  | j, n + 1 => do let r ← unif (Rows M I j); let rest ← blank (j + 1) n; pure (⟨j, r⟩ :: rest)
/-- The advantage of `D` in telling the table of `k` keys from uniform rows. -/
def tableAdv (E : Env Q R) (k : ℕ) (D : List (Σ j, Rows M I j) → Prog Q R Prop) : ℝ :=
  E.Pr (do let x ← sample (run P k); D x.1) - E.Pr (do D (← sample (blank M I 0 k)))
/-- Ring-LWE with the ring, the count of samples and the distributions of key `j`. -/
def ringLwe (E : Env Q R) (j : ℕ) (B : (I j → M j) → (I j → M j) → Prog Q R Prop) : ℝ :=
  lwe E (sample (unif (I j → M j))) (fun a (x : O × (I j → M j)) i => a i * P.red j x.1 + x.2 i)
    (do let s ← P.key j; let e ← P.err j; pure (s, e)) B
/-- The reduction for key `j`. It draws the earlier keys with their rows, shifts both halves of its samples, fills `n` later
places with uniform rows and runs `D` once. -/
def reduction (j n : ℕ) (D : List (Σ j, Rows M I j) → Prog Q R Prop) (a b : I j → M j) : Prog Q R Prop := do
  let x ← sample (run P j); let rest ← sample (blank M I (j + 1) n)
  D (x.1 ++ ⟨j, (a - P.mul j x.2, b + P.add j x.2)⟩ :: rest)

/-- The advantage against the table is the sum of the advantages of the `k` reductions. -/
def Claim : Prop := ∀ {Q : Type} {R : Q → Type} {O : Type} (M I : ℕ → Type) [∀ j, CommRing (M j)] [∀ j, Fintype (M j)]
  [∀ j, Fintype (I j)] (P : Plan M I O) (E : Env Q R) (k : ℕ) (D : List (Σ j, Rows M I j) → Prog Q R Prop),
  tableAdv P E k D = ∑ j ∈ range k, ringLwe P E j (reduction P j (k - 1 - j) D)
end Graupel.KeyChain
