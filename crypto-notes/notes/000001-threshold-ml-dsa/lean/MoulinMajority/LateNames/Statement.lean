import MoulinMajority.Statement
import MoulinMajority.Model.Steps
import MoulinMajority.LateNames.Model.Game
/-! # Majority Moulin over ideal channels with late names: the claims

The game is that of `LateNames/Model/Game`. The simulator, the reduction for one key and the bounds are those of `MoulinMajority/Statement`, and
the simulator takes the late names as the game does. The claims cover a forgery, a secret for a stored key, a stored share and
key consistency. Identification and the forms from lattice problems are not stated here. All limits of `MoulinMajority/Statement` hold here too. -/
noncomputable section
namespace MoulinMajority
open Common Finset Real Shared.Games Moulin.Proof MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinMajority.Clean

/-- The simulator as a layer between the adversary and the ideal signer. -/
def simulatorLate (G : Setup) : Layer Unit (Move.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output :=
  { simulator G with host := fun x z => (simulator G).host x (z.1.late Task.plan x, z.2) }
namespace KeyOnly
/-- The adversary with the simulator, seen from one key. -/
def innerLate (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : Caller :=
  (oneKey G.caps κ).run ((simulatorLate G).run fun i => trim all <$> A i)
/-- The advantage of the forger for one key, and that of the finder if keys and shares count. -/
def advantageLate (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : ℝ :=
  nma (forger G.caps (innerLate G all κ A)) + if all then recover (finder G.caps (innerLate G all κ A)) else 0
def boundLate (G : Setup) (all : Bool) (A : Adversary G Win) (e : ℝ) : ℝ :=
  G.maxRuns / 2 ^ 329 + ∑ κ ∈ range G.maxKeys, (1.07 * (advantageLate G all κ A + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
/-- The bound on a win on mu, and on a win on the message, which adds the chance of two messages with one mu. -/
def WinsLate (G : Setup) (A : Adversary G Win) (e e' : ℝ) : Prop := ∀ all,
  (gameLate (stock all true)).chance A ≤ boundLate G all A e ∧ (gameLate (stock all false)).chance A ≤ boundLate G all A e + e'
/-- The forger as one layer. -/
def forgingLate (G : Setup) (κ : ℕ) := let C := G.caps
  ({ simulatorLate G with last := fun o z => (simulator G).last (trim false o) z } : Layer ..).comp
    ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
end KeyOnly
/-- The reduction for key number κ. -/
def forgerLate (G : Setup) (κ : ℕ) (A : Adversary G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (KeyOnly.innerLate G false κ A)

namespace LateNames
/-- A forgery costs a key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M, Classical G A n M → (gameLate (KeyOnly.stock false false)).chance A ≤
  loss G (fun κ => World.rom.nma65 true (forgerLate G κ A) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  (gameLate (KeyOnly.stock false false)).chance A.shadow ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or a stored share costs a key-only forgery and a recovery of the key. -/
def Secret : Prop := (∀ G A n M, Classical G A n M → KeyOnly.WinsLate G A (fixedPoint n M) (collision n M)) ∧
  ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ), G.Ok → Clean.Sizes G M → n + d + h ≤ 2 ^ 258 →
    A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
    KeyOnly.WinsLate G A.shadow (v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512))
/-- The forger is the run of one layer, which answers an oracle call by a value or by one call and makes at most 4,522 calls of its own
for each move. So around a quantum adversary it is a quantum algorithm with two calls in two layers for each of the adversary's, and with one
where the adversary's register codes the answers of all oracles. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction (KeyOnly.forgingLate G κ) Move.isOra (fun _ => true)
  (forgerLate G κ) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1
/-- Honest parties that report a key hold shares of one key, as in `Model/Claims`. -/
def KeyConsistent : Prop := ∀ (G : Setup) (A : Adversary G Unit), G.Ok → (gameLate inconsistent).chance A ≤ checkError G + G.maxKeys / 2 ^ 146

/-! ## Checks on the game -/
/-- On a move that gives no new name both games give the same answer. -/
def SameWhenEarly : Prop := ∀ (G : Setup) (m : Type → Type 1) [Monad m] (μ : Mode G (StateT (State G) m)) x (z : GameState G),
  x.Early z.1 → hostLate μ x z = host μ x z
/-- The deal in the log is the deal on the streams that the run holds, before the new names and after them. -/
def DealIsExact : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (w : World G) x, w.Sane ρ → (w.late ρ x).Sane ρ
/-- The power is real. After a start and two replies, a run holds a name that came with the second reply, and in the game of
`Model/Game` it holds none. -/
def NamesCount : Prop := ∃ (G : Setup) (j c : Party G) (t : Task G) (r : Broadcast G), G.Ok ∧ c ∈ G.corrupt ∧
  ∀ (μ : Mode G Id) (x : PairStreams × PairStreams), (∀ t j, μ.takes t j = true) →
    let w := (answerLate Task.plan μ (.reply 0 r ⟨fun _ => none, 0, ∅⟩) (answerLate Task.plan μ (.start j t) ⟨[], [], [], []⟩).2).2
    let p : Private G := ⟨fun _ => some x, 0, ∅⟩
    (∃ a, (answerLate Task.plan μ (.reply 0 r p) w).2.runs = [a] ∧ a.own.1.named c = some x ∧ a.wait.isSome) ∧
    ∃ a, (answer Task.plan μ (.reply 0 r p) w).2.runs = [a] ∧ a.own.1.named c = none
end LateNames
end MoulinMajority
