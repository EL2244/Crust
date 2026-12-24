import Fips204.Statement.UniformMatrix
import Common.Ladder.Statement.Forgery
/-! # From key-only forgery with t shown to Algorithms 2 and 3
Many designs end at key-only forgery in `World.rom`: ideal draws, a uniform matrix, all of `t` shown, a forgery on any string M', and
calls counted on the branches that can occur (`Law.Calls`). The claim here takes such a forger to a forger against the standard's own
key generation and Algorithms 2 and 3 on bytes, under the standard's public key, when H and G are random functions.
The forged string need not have the form of Algorithms 2 and 3. The reduction puts the two bytes of the empty context in front of it,
and into each call of H that begins with tr. This step needs a random H and a forger with no requests.
As in `Derived`, loops are bounded, the signer is hedged and calls are classical. Unlike there, G is random and apart from H. Work is not
counted, and this includes the solver of linear inequalities (`Common.LowBits`). -/
noncomputable section
namespace Fips204
open Common
/-- The input of H with the bytes of the empty context put in after tr. -/
def afterTr (tr x : Bytes) : Bytes := if x.take 64 = tr then tr ++ ([0, 0] ++ x.drop 64) else x
/-- The key-only forger that forges under the empty context. It reads tr with one call. -/
def emptyContext (B : Ladder.KeyOnly .rom) : Ladder.KeyOnly .rom := fun k => do
  let o : Out ← call (PK.of k.1 k.2).encode
  (fun r => ([0, 0] ++ r.1, r.2)) <$> (B k).via fun x => call (afterTr (take 64 o) x)
/-- **The form costs one call.** -/
def EmptyContext : Prop := ∀ full χ ω (B : Ladder.KeyOnly .rom) (q : ℕ), (∀ k, Law.Calls (fun _ => true) (B k) q) →
  World.rom.nma full χ ω B ≤ World.rom.nma full χ ω (emptyContext B) + (q + 2) / 2 ^ 512 ∧
  ∀ k, Law.Calls (fun _ => true) (emptyContext B k) (q + 1)

/-- What the step is run with: an admitted bound on the loops, the inputs and the length on which G is uniform, and the solver. -/
structure Target where
  (b : Bound) (D : Finset Bytes) (n : ℕ) (S : LowBits.Solver) (admitted : b.Admitted) (long : 3 * b.ntt ≤ n)
  covers : ∀ rho : Rho, ∀ r < 6, ∀ s < 5, List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D
namespace Target
variable (τ : Target)
/-- The forger against Algorithms 2 and 3. It asks for `2^38` signatures, solves for `t₀`, and runs B once. It runs ExpandA at the seed of the key, and
reads of G are not counted. -/
def forger (B : Ladder.KeyOnly .rom) (G : Bytes → ℕ → Fin 256) : OuterForger fun _ : Bytes => Long :=
  outward (probing [0, 0] τ.S G τ.b (LowBits.silent .rom (emptyContext B)))
/-- Its chance of an existential forgery under the standard's public key, for random H and G. -/
def chance (B : Ladder.KeyOnly .rom) : ℝ :=
  (mean (onTable τ.D τ.n (·.G)) fun G => .ofReal (outerChance false false G τ.b (τ.forger B G))).toReal
/-- The loss for a key-only forger with q calls. -/
def loss (q : ℕ) : ℝ := lossOnH τ.b (q + 1 + 2 ^ 38) (2 ^ 38) + 1 / 2 ^ 249 + 1 / 2 ^ 199 + (q + 2) / 2 ^ 512
/-- The forger makes at most `q + 1 + 2^38` calls of H and `2^38` requests. -/
def Counts (B : Ladder.KeyOnly .rom) (q : ℕ) : Prop :=
  ∀ G k, Law.Calls (·.isLeft) (τ.forger B G k) (q + 1 + 2 ^ 38) ∧ Law.Calls (·.isRight) (τ.forger B G k) (2 ^ 38)
end Target
/-- **From key-only forgery to the standard.** -/
def FromKeyOnly : Prop := ∀ (τ : Target) (B : Ladder.KeyOnly .rom) (q : ℕ), (∀ k, Law.Calls (fun _ => true) (B k) q) →
  World.rom.nma65 true B ≤ τ.chance B + τ.loss q ∧ τ.Counts B q
/-- **The loss** grows as `2 q / 2^256`, the chance of a call at the standard's seed or at K. It is under `2^-126` up to `2^128.9` calls and under
`2^-112` at `2^142`, and the bound reaches 1 near `2^255`. Guesses of the challenge, which has 225 bits, win more often than this at each count (by reading), so
the chance of the forger leads the loss. -/
def KeyOnlySize : Prop := ∀ (τ : Target) (q : ℕ), 0 ≤ τ.loss q ∧ τ.loss q ≤ 2.001 * q / 2 ^ 256 + 1 / 2 ^ 179
/-- The premises can be met. -/
def TargetExists : Prop := Nonempty Target
end Fips204
