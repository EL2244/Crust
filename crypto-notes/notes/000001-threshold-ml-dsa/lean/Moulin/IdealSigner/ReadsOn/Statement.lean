import Moulin.IdealSigner.Statement.Released
import Fips204.ReadsOn.Statement
/-! # The ideal signer with late approval where SampleInBall reads on

The bounds hold for each game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace Moulin.IdealSigner.ReadsOn
open Common _root_.ReadsOn Released

/-- The place of H among the game's oracles. -/
def hash : HashAt Oracle.law :=
  ⟨(· matches .hash _), fun | .hash _, o => o | _, _ => 0, fun | .hash _, _ => PMF.map_id _ | .expandA _, e | .weights .., e => nomatch e⟩
/-- The step, for classical and quantum adversaries with M messages. The game makes at most 34 calls for each message. -/
def Step : Prop := ∀ (C : Caps) (new : Fresh) (A : Adversary) (v : Gains) (M : ℕ), v.Bounds Call.isOracle A → Sends Call.isOracle A M →
  WithinGames (Released.game C new) hash Call.isOracle A ((Released.game C new).chance A + max 0 (v.search 1 (34 * (M + 2)) (1 / 2 ^ 425)))
/-- The bounds of `Released.Classical`. In the third, the chance of the model's game on μ stands on the right. -/
def Lead : Prop := ∀ C α A n M, Range C α → (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M → n + M ≤ 2 ^ 256 →
  let v := Gains.counted n; let ε : ℝ := (n + 34 * (M + 2) : ℕ) / 2 ^ 425
  WithinGames (Released.game C .mu) hash Call.isOracle A
    (bound C.resharings C.attempts α (late (Released.toForgery C A + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) + ε) ∧
  WithinGames (Released.game C .mu) hash Call.isOracle A (bound C.resharings C.attempts α (late (Released.toLattices C A)) + ε) ∧
  WithinGames (Released.game C .message) hash Call.isOracle A
    ((Released.game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512) + ε)
/-- The bounds of `Released.Quantum`. -/
def Quantum : Prop := ∀ C α (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Range C α →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → n + h + M ≤ 2 ^ 256 →
  let v := Gains.quantum n d h; let ε := v.search 1 (34 * (M + 2)) (1 / 2 ^ 425); let B := A.shadow
  WithinGames (Released.game C .mu) hash Call.isOracle B
    (bound C.resharings C.attempts α (late (Released.toForgery C B + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) + ε) ∧
  WithinGames (Released.game C .mu) hash Call.isOracle B (bound C.resharings C.attempts α (late (Released.toLattices C B)) + ε) ∧
  WithinGames (Released.game C .message) hash Call.isOracle B
    ((Released.game C .mu).chance B + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512) + ε)
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ y o, o ∈ hash.short (.hash y) ↔ o ∈ Fips204.LongBall.short
end Moulin.IdealSigner.ReadsOn
