import Ml87.Glaze.Joined.Statement.Pruned
import Ml87.Glaze.Joined.Statement.Programmed
import Ml87.Glaze.Joined.Statement.EngineWire
-- A copy of `Glaze.Joined.Statement.Wired` at the constants of ML-DSA-87.
/-! # The joined form under a dealt key, with the engine on real messages

The games of `Statement/Secure` and `Statement/Programmed`, where the engine's rounds travel on the real messages of `Statement/EngineWire`. What that file lists stays ideal, and so does all that
`Statement/Dealt` lists but the session. The ranges of `Statement/Secure` on `r`, `R` and seeds hold, but the engine has `8,192 + 262 r` advantages here, `2^68.1` (row 202) to `2^70.7` (row 225) in the priced pools at `Qa = 2⁷²`. A call of `G` makes each solver
draw a toss of `2^32.8` entries, the cap `2¹⁸⁰` admits about `2¹⁵⁷` such calls, and the length of tags is free. There is no form in numbers. A call of the oracle `G` of the tosses counts as a move that calls no oracle, so `qM` moves give at most `32 qM` calls of `G`
and `128 qM` messages below the argument. The engine's theorem counts calls on all paths, so the adversary over the board is pruned: a draw outside its support counts as one inside, and the law is the same. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
open Finset hiding image
open MoulinUnaided.EngineWire (Suite)

/-- The adversary with no path of chance zero. -/
def pruned {Γ : Setting} {τ : Testing} {S : Session Γ} {α : Type} (A : Adversary (scheme₂ Γ τ S) α) : Adversary (scheme₂ Γ τ S) α := fun x => prune (A x)
/-- **Theorem A on real messages**, for at most `r` runs of single parties, under any PRF, hash and encoding. -/
def Secure : Prop := ∀ [Cap] (Γ : Setting) oneKey d C (Φ : Suite (setup Γ C)) r (n : Numbers) (U : PieceSet Γ.ρ) j (A : Adversary (protocol Γ (wired Φ r) oneKey d) (Forgery (types Γ))),
  Γ.Specified n → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 → 128 * n.qM ≤ Cap.R →
  let n' := n.unnamed.extracted; let A' := pruned (lowered n C A); let B := solver n'.delayed C U j (reduce A')
  forgery n C A ≤ upperLoss n d Γ.ρ.N + total n' A' (128 * n.qM) (32 * n.qM) (n'.delayed.boarded Γ.ρ (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
/-- The terms of the engine and its channels, but for the soundness term. -/
def otherTerms [Cap] {Γ : Setting} {τ : Testing} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {r : ℕ} (n : Numbers)
    (A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))) (m q : ℕ) : ℝ := total n A m q 0 - Moulin.Engine.soundnessError r
/-- A claim for the setting of a list and the programs of the code, under the plain win or the stricter one of `Statement/Refused`. -/
def Coded (strict : Bool) : Prop := ∀ [Cap], ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more reciprocal root, Starts reciprocal root →
  let Γ := L.written cut more
  ∀ oneKey d C (Φ : Suite (setup Γ C)) r (R : ℝ) Qa Qs q qM (U : PieceSet ρ) j (A : Adversary (Draws.protocol (Γ := Γ) (coded Γ.line reciprocal root) (wired Φ r) oneKey d) _),
  let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 180 → 128 * qM ≤ Cap.R →
  let n' := n.unnamed.extracted; let A' := pruned (Draws.lowered n C (bif strict then Draws.swapped A else A))
  (bif strict then Draws.strict n C A else Draws.forgery n C A) ≤ seedLoss n d ρ.N + nameLoss n + 2⁻¹ ^ 290 + Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) * max (2⁻¹ ^ 192)
    (otherTerms n' A' (128 * qM) (32 * qM) + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint (hardness U (solver n'.delayed C U j (reduce A'))))
/-- **Corollary A1 on real messages**, for the setting of a list and the programs of the code. -/
def WithCode : Prop := Coded false
/-- **The same, where a command to move the key counts for nothing.** -/
def StrictWithCode : Prop := Coded true

end Glaze.Game.Joined.OnEngine.Wire
