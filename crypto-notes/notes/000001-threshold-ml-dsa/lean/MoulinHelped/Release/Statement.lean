import Common.Oracle
import Common.Tools.Mean
import MoulinHelped.Model.MacField
/-! # Conditional release under a one-time multiplier, on totals

This is the mechanism of the helpers' cover and of the private verdicts, apart from the rest of the protocol. A MAC key `Δ` serves a whole
batch. An attempt has a gap `x`, which is 0 exactly when it may be released, a value `z` to release, a mask `φ` and a multiplier `a`. It first
opens `⟨Δ, x⟩ - φ`. On the report `o'` of this opening it then shows `z + a (φ + o')`.

The adversary names gap and value, adds an error `e` of its choice to the first sum, reports any `o'` after it has seen the sum, and runs attempts in any
order. The simulator holds no key and gets `z` only at the gap 0. For the cover the gap is `(v - v') + Z (b - 1)`, with `Δ` in the field of `P^4`
elements and 320 multipliers. For the verdicts it is `w - w'`, with 192 elements of the field of `q^8` elements, one multiplier for each signer and `z = 0`,
and a signer's test of its own place adds one guess of a uniform element.

Ideal here: `Δ`, `φ` and `a` are uniform and serve nothing else, the adversary sees sums and no single message, an attempt has one gap and one report for all signers, an error on the last sum is a shift that it knows and is left out, and
`a` is drawn at its one use. `MoulinHelped.simulation` has the protocol, with shares, pads and split views. No claim joins it to this file. -/
noncomputable section
namespace MoulinHelped.Release
open Common Classical Finset
open scoped ENNReal

/-- Opens the masked check of a new attempt, or asks attempt `n` for its release on the report `o'`. -/
inductive Ask (K J I : Type) | check (x : J → K) (e : K) (z : I → K) | release (n : ℕ) (o' : K)
abbrev Ans {K J I : Type} : Ask K J I → Type | .check .. => K | .release .. => I → K
def Ask.isRelease {K J I : Type} : Ask K J I → Bool | .release .. => true | _ => false
variable {K J I α : Type} [Field K] [Fintype K] [Fintype J] [Fintype I]

/-- The parties under the key `Δ`, with masks drawn from `m`. The state holds mask and value of each attempt until its release, which comes once. -/
def real (m : PMF K) (Δ : J → K) : (y : Ask K J I) → List (Option (K × (I → K))) → PMF (Ans y × List (Option (K × (I → K))))
  | .check x e z, s => m.map fun φ => (∑ j, Δ j * x j + e - φ, s ++ [some (φ, z)])
  | .release n o', s => match s[n]?.join with
    | some (φ, z) => (unif (I → K)).map fun a => (fun i => z i + a i * (φ + o'), s.set n none)
    | none => .pure (0, s)
/-- The simulator. It keeps the report that carries no error, and the value if the gap is 0. -/
def sim : (y : Ask K J I) → List (Option (K × Option (I → K))) → PMF (Ans y × List (Option (K × Option (I → K))))
  | .check x e z, s => (unif K).map fun o => (o, s ++ [some (o - e, if x = 0 then some z else none)])
  | .release n o', s => match s[n]?.join with
    | some (t, given) => (unif (I → K)).map fun u => (if o' = t then given.getD u else u, s.set n none)
    | none => .pure (0, s)
/-- The chance of an event of the adversary's output, with the key drawn from `law`, and beside the simulator. -/
def realChance (law : PMF (J → K)) (m : PMF K) (A : Prog (Ask K J I) Ans α) (S : α → Prop) : ℝ≥0∞ :=
  mean law fun Δ => mean (lawWith (real m Δ) A []) fun r => ind (S r.1)
def simChance (A : Prog (Ask K J I) Ans α) (S : α → Prop) : ℝ≥0∞ := mean (lawWith sim A []) fun r => ind (S r.1)

/-- **Conditional release.** With `n` releases under one key, the two chances differ by at most `n/|K|`. -/
def Claim : Prop := ∀ (K J I α : Type) [Field K] [Fintype K] [Fintype J] [Fintype I] (A : Prog (Ask K J I) Ans α) (n : ℕ) (S : α → Prop),
  A.Calls Ask.isRelease n →
    realChance (unif _) (unif _) A S ≤ simChance A S + n / Fintype.card K ∧ simChance A S ≤ realChance (unif _) (unif _) A S + n / Fintype.card K
/-- The gap of the cover, for the error `d = v - v'` and the bit `b`. -/
def gap {k : Type} [Field k] [Algebra k K] (Z : K) (d b : k) : K := algebraMap k K d + Z * (algebraMap k K b - 1)
/-- With `Z` outside the base field, the gap is 0 exactly on a true report of an accepted attempt. -/
def Apart : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Z : K), Z ∉ Set.range (algebraMap k K) → ∀ d b : k, gap Z d b = 0 ↔ d = 0 ∧ b = 1
/-- The fields of helped Moulin meet this premise, and a batch of 32 attempts costs at most `2^-170` for the cover and `2^-178` for the gaps of `w`,
beside the guesses at a signer's own place and under split views. -/
def AtSize : Prop := AdjoinRoot.root _ ∉ Set.range (algebraMap Moulin.Fp MacField.K) ∧
  ((32 : ℕ) : ℝ≥0∞) / Fintype.card MacField.K ≤ 1 / 2 ^ 170 ∧ ((32 : ℕ) : ℝ≥0∞) / Fintype.card MacField.Kq ≤ 1 / 2 ^ 178

/-- One attempt with the gap `x`, the error `e` and a true report of the sum. The output is what the release shows. -/
def once (x : J → K) (e : K) (z : I → K) : Prog (Ask K J I) Ans (I → K) := .ask (.check x e z) fun o => .ask (.release 0 o) .ret
/-- An honest attempt shows `z` at the gap 0, and at another gap with chance at most `1/|K| + 1/|K|^|I|`. -/
def Honest : Prop := ∀ (K J I : Type) [Field K] [Fintype K] [Fintype J] [Fintype I] (x : J → K) (z : I → K),
  realChance (unif _) (unif _) (once (0 : J → K) 0 z) (· = z) = 1 ∧
  (x ≠ 0 → realChance (unif _) (unif _) (once x 0 z) (· = z) ≤ 1 / Fintype.card (I → K) + 1 / Fintype.card K)
/-- Control: with `Z = 1` the report `v' = v - 1` opens a rejected attempt for sure. -/
def NoFactor : Prop := ∀ (K I : Type) [Field K] [Fintype K] [Fintype I] (z : I → K),
  realChance (unif _) (unif _) (once (fun _ : Unit => gap (k := K) 1 1 0) 0 z) (· = z) = 1
/-- Control: under a known key an error opens an attempt at any gap for sure. -/
def KnownKey : Prop := ∀ (K J I : Type) [Field K] [Fintype K] [Fintype J] [Fintype I] (Δ x : J → K) (z : I → K),
  realChance (.pure Δ) (unif _) (once x (-∑ j, Δ j * x j) z) (· = z) = 1
/-- Control: with one mask for all attempts, the sum of an attempt at the gap 0, reported at another attempt, opens it for sure. -/
def OneMask : Prop := ∀ (K J I : Type) [Field K] [Fintype K] [Fintype J] [Fintype I] (φ : K) (x : J → K) (z : I → K),
  realChance (unif _) (.pure φ) (.ask (.check (0 : J → K) 0 0) fun o => .ask (.check x 0 z) fun _ => .ask (.release 1 o) .ret) (· = z) = 1
/-- The term is needed where `I` has two places or more. At a gap other than 0, any error is a guess that opens the attempt with chance at least `1/|K|`, where the simulator shows `z` with
chance `1/|K|^|I|`. -/
def Guess : Prop := ∀ (K J I : Type) [Field K] [Fintype K] [Fintype J] [Fintype I] (x : J → K) (e : K) (z : I → K), x ≠ 0 →
  1 / Fintype.card K ≤ realChance (unif _) (unif _) (once x e z) (· = z) ∧ simChance (once x e z) (· = z) = 1 / Fintype.card (I → K)
end MoulinHelped.Release
