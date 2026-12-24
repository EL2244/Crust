import MoulinMajority.Strong.Statement
import MoulinMajority.Witness.Runs.Spec
/-! # What the count tells apart

Two runs of three honest parties on a plain batch, at the matrix 0 and a constant hash whose challenge is 0, so that any short response
verifies. They limit the count from above: it counts one release once, on its own message alone, and it leaves out an attempt that the
test rejects. They do not exercise corrupt parties, packed batches or a challenge of weight 49. -/
noncomputable section
namespace MoulinMajority.Strong
open Common Moulin.Proof
variable {G : Setup}
/-- Each honest party has begun one phase on the message m under the key. -/
def InPhase (s : State G) (keyNo : ℕ) (m : Bytes) (d : Transcript G) : Prop := ∃ y ∈ s.sessions, y.1 = keyNo ∧ y.2.1 = d ∧ y.2.2.1 = m ∧ s.Signed d
/-- In the phase d an honest party has sent its share of b for some attempt. -/
def SentBit (s : State G) (d : Transcript G) : Prop := ∃ a ∈ s.runs, a.transcript.task = d.task ∧ d.past <:+ a.transcript.past ∧
  ∃ e ∈ a.log, ∃ testVal τ, e.1.step = .accept testVal ∧ testVal τ ≠ none
/-- The setting of both runs. -/
def Plain3 (G : Setup) (g : Oracles) : Prop := G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ (∀ ρ, g (.a ρ) = 0) ∧ ∀ y, sampleInBall (g (.h y)) = 0
/-- Two messages are signed and one attempt is released on the first. The count is 1 there and 0 on the second. One signature on the first
message loses and two win, and one signature on the second wins. -/
def CountsOnce : Prop := ∃ (G : Setup) (g : Oracles) (z : Witness.Play G) (n : ℕ) (j : Party G) (key : KeyInfo) (v : Vals) (m m' : Bytes)
  (d d' : Transcript G) (σ σ' : Sig), let s := z.2.1
  Plain3 G g ∧ Witness.Reached g z ∧ s.stored[n]? = some (j, key, v) ∧ InPhase s key.keyNo m d ∧ InPhase s key.keyNo m' d' ∧
  releases false s key.keyNo m [] = 1 ∧ releases false s key.keyNo m' [] = 0 ∧ fixed g (wins false (n, m, [σ]) s) = .pure false ∧
  fixed g (wins false (n, m, [σ, σ']) s) = .pure true ∧ fixed g (wins false (n, m', [σ]) s) = .pure true
/-- An honest party has sent its share of b in a signed phase, the test rejects, and the count is 0. -/
def SkipsRejected : Prop := ∃ (G : Setup) (g : Oracles) (z : Witness.Play G) (keyNo : ℕ) (m : Bytes) (d : Transcript G),
  Plain3 G g ∧ Witness.Reached g z ∧ InPhase z.2.1 keyNo m d ∧ SentBit z.2.1 d ∧ releases false z.2.1 keyNo m [] = 0
/-- The same states have a positive chance in the game itself. -/
def InGame : Prop := ∃ (G : Setup) (m m' : Bytes), G.Ok ∧
  (∃ keyNo, ∃ A : Adversary G Unit, 0 < (game fun _ s => pure (@decide ((∃ d, InPhase s keyNo m' d) ∧ releases false s keyNo m [] = 1 ∧
    releases false s keyNo m' [] = 0) (Classical.propDecidable _))).chance A) ∧
  ∃ keyNo, ∃ A : Adversary G Unit, 0 < (game fun _ s => pure (@decide ((∃ d, InPhase s keyNo m d ∧ SentBit s d) ∧ releases false s keyNo m [] = 0)
    (Classical.propDecidable _))).chance A
end MoulinMajority.Strong
