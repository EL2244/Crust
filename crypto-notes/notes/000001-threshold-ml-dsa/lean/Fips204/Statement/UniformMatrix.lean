import Fips204.Statement.Sizes
import Fips204.Statement.External
import Common.LowBits.Statement
/-! # From a uniform matrix to the standard with both hashes random
Many bounds that end at stock ML-DSA-65 end in `World.rom`, where the matrix is uniform and apart from its seed. `Derived` starts in a
world whose matrix is ExpandA under a fixed G. The claims here join the two in the direction that a reduction to the standard needs. A forger in `World.rom` gives a forger against the
standard's own key generation, hedged signer and verifier on bytes, when H and G are both random functions. This forger runs ExpandA
once, at the seed in the public key. The scope is that of `Derived`: bounded loops, a hedged signer and classical calls. A key-only forger enters by
`LowBits.KeyOnly`. Forgers beside further oracles (`World.romWith`) are in `Statement/Beside`. -/
noncomputable section
namespace Fips204
open Common
/-- A forger in the random oracle model with a uniform matrix. -/
abbrev RomForger := (Rho × Mat) × Vec 6 Fq → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) (Bytes × Sig)
/-- The same forger beside the second oracle of `world`, which it never calls. -/
def beside (B : RomForger) : Ladder.Chosen (V := fun _ : Bytes => Tail) := fun k => (B k).via fun
  | .inl y => call (Sum.inl (Sum.inl y))
  | .inr m => call (Sum.inr m)
/-- The mean chance against the standard, where G answers each input in D with n uniform bytes. -/
def meanChance (strong full : Bool) (b : Bound) (D : Finset Bytes) (n : ℕ) (B : RomForger) : ℝ :=
  (mean (onTable D n (·.G)) fun G => .ofReal (realChance strong full G b (toReal full b.tries G b (beside B)))).toReal
/-- The terms of `loss` that do not read G. -/
def lossOnH (b : Bound) (qH qS : ℕ) : ℝ := keyFails b + qS ^ 2 / 2 ^ 256 + (qS * b.tries + qH + 1) * ballFails b +
  (qH + qS + 1) * (2 / 2 ^ 256 + (11 + qS) / 2 ^ 512)
/-- **A uniform matrix.** At each admitted bound, forgery on ideal draws with a uniform matrix is at most forgery against the standard
under random H and G, plus the loss on H and `2^-249`. The loss on H is at most `2^-126` at `2^128` calls and `2^64` requests.
The counts do not grow. -/
def UniformMatrix : Prop := ∀ (b : Bound) (qH qS : ℕ), b.Admitted →
  (∀ (strong full : Bool) (D : Finset Bytes) (n : ℕ) (B : RomForger), 3 * b.ntt ≤ n →
    (∀ rho : Rho, ∀ r < 6, ∀ s < 5, List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D) →
    (∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) →
    (if strong then World.rom.suf65 full b.tries B else World.rom.euf65 full b.tries B) ≤
      meanChance strong full b D n B + lossOnH b qH qS + 1 / 2 ^ 249 ∧
    ∀ G k, (toReal full b.tries G b (beside B) k).Calls (·.isLeft) qH ∧ (toReal full b.tries G b (beside B) k).Calls (·.isRight) qS) ∧
  (qH ≤ 2 ^ 128 → qS ≤ 2 ^ 64 → lossOnH b qH qS ≤ 1 / 2 ^ 126)
/-- The forger against the standard that first asks for `2^38` signatures on strings that begin with `pre`, and solves for `t₀`. -/
def probing (pre : Bytes) (S : LowBits.Solver) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RomForger) : RealForger :=
  toReal false b.tries G b (beside (LowBits.reduce .rom pre S (2 ^ 38) B))
/-- **Both bridges, joined.** Forgery with all of `t` shown, on ideal draws with a uniform matrix, is at most forgery against the standard under
its own public key, by a forger with `2^38` more requests and calls (`Common.LowBits`, which does not count the solver's time). If the
first forger keeps the form of Algorithms 2 and 3, the bound ends at these two functions, with probes under the empty context. -/
def BothBridges : Prop := ∀ (b : Bound) (qH qS : ℕ) (strong : Bool) (D : Finset Bytes) (n : ℕ) (S : LowBits.Solver)
  (B : RomForger), b.Admitted → 3 * b.ntt ≤ n →
  (∀ rho : Rho, ∀ r < 6, ∀ s < 5, List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D) →
  (∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) →
  let ideal := if strong then World.rom.suf65 true b.tries B else World.rom.euf65 true b.tries B
  let loss := lossOnH b (qH + 2 ^ 38) (qS + 2 ^ 38) + 1 / 2 ^ 249 + 1 / 2 ^ 199
  (∀ pre, ideal ≤ (mean (onTable D n (·.G)) fun G => .ofReal (realChance strong false G b (probing pre S G b B))).toReal + loss ∧
    ∀ G k, (probing pre S G b B k).Calls (·.isLeft) (qH + 2 ^ 38) ∧ (probing pre S G b B k).Calls (·.isRight) (qS + 2 ^ 38)) ∧
  ((∀ k, KeepsForm (B k)) → ideal ≤
    (mean (onTable D n (·.G)) fun G => .ofReal (outerChance strong false G b (outward (probing [0, 0] S G b B)))).toReal + loss)
/-- A forger with one request keeps the form. -/
def FormIsKept : Prop := ∀ σ : Sig, KeepsForm (V := fun _ : Bytes => Out) (.ask (.inr [0, 0]) fun _ => .ret ([0, 0, 1], σ))
/-- The premise on D can be met: the inputs of ExpandA are a finite set. -/
def InputsFinite : Prop :=
  ∃ D : Finset Bytes, ∀ rho : Rho, ∀ r < 6, ∀ s < 5, List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D
end Fips204
