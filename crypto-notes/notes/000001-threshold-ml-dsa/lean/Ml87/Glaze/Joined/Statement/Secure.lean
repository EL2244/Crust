import Ml87.Glaze.Joined.Statement.Dealt
import Ml87.Glaze.Joined.Statement.Engine
-- A copy of `Glaze.Joined.Statement.Secure` at the constants of ML-DSA-87.
/-! # The joined form under a dealt key: Theorem A on the engine

The game of `Statement/Dealt`, where the pools run inside sessions of the lattice engine (`Statement/Engine`). The channels, echoes, tosses and reference string of the engine stay ideal, and so does all
that `Statement/Dealt` lists but the session. The engine's terms and its factor stand around the bound over the board, where proofs/glaze-joined.md has
`Adv_MPC` and `η`. `Statement/Driven` has an honest run in this game.

**Ranges.** The count `r` is free of `Qa`. At `Qa = 2⁷²` in the pools of Table 2 with nobody corrupt, `r` lies between `2^60.1` (row 202) and `2^62.6` (row 225). Then the engine has `2^64.3` to `2^68.5` advantages in
`otherTerms`, each for a solver that runs the whole adversary and draws a key that passes, and its soundness term of about `r 2^-130.7` leads the other small terms below about `2¹²²` to `2¹²⁴` calls. Pools of one block on
row 225 need `r = 2^75.1`, past the cap of `InNumbers`. The rate `R` is free, and the two ends have content below about `2¹⁵⁰` calls, as in
`Statement/Dealt`. On the same yardstick the engine's advantages end at `2^123.5` to `2^127.7` steps. Each solver of the engine makes about `R` deals. The
engine's theorem counts `32 N + 2 r (h + 3)` advantages for `h` honest parties, where Lemmas F and C of proofs/glaze.md, which Lemma A6 of
proofs/glaze-joined.md takes over, count `32 (T - 1) + r (2 m + 5)`. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- **Theorem A on the engine**, for at most `r` runs of single parties. -/
def Secure : Prop := ∀ (Γ : Setting) oneKey d r (n : Numbers) C (U : PieceSet Γ.ρ) j (A : Adversary (protocol Γ (engine Γ C r) oneKey d) (Forgery (types Γ))),
  Γ.Specified n → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 → let n' := n.unnamed.extracted; let B := solver n'.delayed C U j (reduce (lowered n C A))
  forgery n C A ≤ upperLoss n d Γ.ρ.N + total n' (lowered n C A) (n'.delayed.boarded Γ.ρ (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
/-- The terms of the engine's bound that hold advantages: for its trapdoors, and under its factor for hiding. -/
def otherTerms {Γ : Setting} {τ : Testing} {C : Finset (Party Γ.ρ)} {r : ℕ} (n : Numbers) (A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ))) : ℝ :=
  total n A 0 - Moulin.Engine.soundnessError r
/-- A claim for the setting of a list, as `ForLists` of `Statement/Dealt`, with the engine's terms `other`. -/
def ForLists (cap : ℕ) (claim : ∀ (_ : Numbers) (_d _N _r : ℕ) (_win _other _x : ℝ), Prop) : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more,
  let Γ := L.written cut more
  ∀ oneKey d r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (protocol Γ (engine Γ C r) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ cap → let n' := n.unnamed.extracted
  claim n d ρ.N r (forgery n C A) (otherTerms n' (lowered n C A)) (hardness U (solver n'.delayed C U j (reduce (lowered n C A))))
/-- **The same for the setting of a list**, with the bound in print under the engine's factor. -/
def Closed : Prop := ForLists (2 ^ 180) fun n d N r win other x =>
  win ≤ seedLoss n d N + other + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint x
/-- **The same in numbers**, for at most `2¹²⁸` calls in all, `2⁶⁴` runs of the engine and `2¹⁰⁰` deals. -/
def InNumbers : Prop := ForLists (2 ^ 128) fun n d _ r win other x => d ≤ 2 ^ 100 → r ≤ 2 ^ 64 →
  win ≤ 1 / 2 ^ 64 + n.R / 2 ^ 127 + (1 - 1 / n.R) ^ d + other + 2 ^ (0.529 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)

end Glaze.Game.Joined.OnEngine
