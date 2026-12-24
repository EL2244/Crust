import MoulinHelped.Probed.Statement
import MoulinHelped.Model.Steps
import MoulinHelped.LateNames.Model.Game
/-! # Helped Moulin over ideal channels with tests of a verdict and late names: the claims

The game is that of `LateNames/Model/Game`, with late naming as in Lemma 6 of proofs/resets-moulin-majority.md. The simulator, the reduction for one key and
the bounds are those of `Probed/Statement`, and the simulator takes the late names as the game does. The claims cover a forgery, a secret for a
stored key and a stored share. Each bound holds for one chance and sums over all keys. Key consistency, stored shares and the forms from
EUF-CMA and from lattice problems are in `LateNames/More`, and `LateNames/Stored` has one valid key for all stored shares. Identification is not stated.

A committee of N parties bears f static corruptions, where 1 ≤ f < T ≤ N ≤ 128 and 2 f < N, with the small parameter set (`Setup.Ok`). The game
has no copies of a process. Calls are counted, and work is not. All other limits of `Probed/Statement` hold here too.

*Terms.* A run costs 2^-329 + 2^-169, a test of a verdict 2^-183 and a key at least 2^-133, so 2^-110 at 2^23 keys. No premise bounds the cap on
runs. Runs and tests cost 2^-98 at 2^71 runs and 2^73 tests, and 2^-79 at 2^90 of both. A key-only advantage of 2^-128 costs 2^-127.6 for one key and 2^-104.6 for 2^23 keys, and a search among challenges passes it from 2^98.3 calls on.
At 2^128 calls this search wins the game with a chance near 2^-98.3, which costs 2^-98.1 for one key, and 2^-75.1 if it is read at each of 2^23 keys (code/calc/terms/search_floors.py). The term 2^-169 pays for lies in phases of four rounds, but it is charged to each run, key
runs too. Under copies the count of messages alone bounds key generations, where the premises here cap them at 2^23. -/
noncomputable section
namespace MoulinHelped
open MoulinMajority
open Common Finset Real Shared.Games Moulin.Proof MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean

/-- The simulator as a layer between the adversary and the ideal signer. -/
def simulatorLate (G : Setup) : Layer Unit (Move.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output :=
  { simulatorProbed G with host := fun x z => (simulatorProbed G).host x (z.1.late Task.plan x, z.2) }
namespace KeyOnly
/-- The adversary with the simulator, seen from one key. -/
def innerLate (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : Caller :=
  (oneKey G.caps κ).run ((simulatorLate G).run fun i => trim all <$> A i)
/-- The advantage of the forger for one key, and that of the finder if keys and shares count. -/
def advantageLate (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : ℝ :=
  nma (forger G.caps (innerLate G all κ A)) + if all then recover (finder G.caps (innerLate G all κ A)) else 0
/-- The bound of `Probed/Model/Game` for P tests. -/
def boundLate (G : Setup) (all : Bool) (A : Adversary G Win) (P : ℕ) (e : ℝ) : ℝ := P / 2 ^ 183 +
  (G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, (1.07 * (advantageLate G all κ A + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133))
/-- The bound on a win on mu, and on a win on the message, which adds the chance of two messages with one mu. -/
def WinsLate (G : Setup) (A : Adversary G Win) (P : ℕ) (e e' : ℝ) : Prop := ∀ all,
  (gameLate (stock all true)).chance A ≤ boundLate G all A P e ∧ (gameLate (stock all false)).chance A ≤ boundLate G all A P e + e'
/-- The forger as one layer. -/
def forgingLate (G : Setup) (κ : ℕ) := let C := G.caps
  ({ simulatorLate G with last := fun o z => (simulatorLate G).last (trim false o) z } : Layer ..).comp
    ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
end KeyOnly
/-- The reduction for key number κ. -/
def forgerLate (G : Setup) (κ : ℕ) (A : Adversary G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (KeyOnly.innerLate G false κ A)

namespace LateNames
/-- A forgery costs a key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M P, Classical G A n M → Probed.Tests A P → (gameLate (KeyOnly.stock false false)).chance A ≤
  P / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ A) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M P : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → Probed.Tests A.shadow P → let v := Gains.quantum n d h
  (gameLate (KeyOnly.stock false false)).chance A.shadow ≤ P / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ A.shadow) +
    v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or a stored share costs a key-only forgery and a recovery of the key. -/
def Secret : Prop := (∀ G A n M P, Classical G A n M → Probed.Tests A P → KeyOnly.WinsLate G A P (fixedPoint n M) (collision n M)) ∧
  ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M P : ℕ), G.Ok → Clean.Sizes G M → n + d + h ≤ 2 ^ 258 →
    A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → Probed.Tests A.shadow P → let v := Gains.quantum n d h
    KeyOnly.WinsLate G A.shadow P (v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512))
/-- The forger is the run of one layer, which answers an oracle call by a value or by one call and makes at most 4,522 calls of its own
for each move. So around a quantum adversary it is a quantum algorithm with two calls for each of the adversary's, under some code of the
answers. The clause with one call asks for one group that codes the answers of all oracles, up to 26,880 bytes, so it does not cover an
adversary whose register holds an answer of H alone. `LateNames/Light/Circuit` names the circuit in the bound. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction (KeyOnly.forgingLate G κ) Move.isOra (fun _ => true)
  (forgerLate G κ) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans KeyOnly.kinds 1 4522 1

/-! ## Checks on the game -/
/-- On a move that gives no new name both games give the same answer. -/
def SameWhenEarly : Prop := ∀ (G : Setup) (m : Type → Type 1) [Monad m] (μ : Mode G (StateT (State G) m)) x (z : GameState G),
  x.Early z.1 → hostLate μ x z = host μ x z
/-- The deal in the log is the deal on the streams that the run holds, before the new names and after them. No step of the game reads
this field of the log, so the claim checks the proof's records. -/
def DealIsExact : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (w : World G) x, w.Sane ρ → (w.late ρ x).Sane ρ
/-- After a start and two replies, a run holds a name that came with the second reply, and without late names it holds none. The steps run
at a mode with no draw that takes each start, which is not the mode of the game. -/
def NamesCount : Prop := ∃ (G : Setup) (j c : Party G) (t : Task G) (r : Broadcast G), G.Ok ∧ c ∈ G.corrupt ∧
  ∀ (μ : Mode G Id) (x : PairStreams × PairStreams), (∀ t j, μ.takes t j = true) →
    let w := (answerLate Task.plan μ (.reply 0 r ⟨fun _ => none, 0, ∅⟩) (answerLate Task.plan μ (.start j t) ⟨[], [], [], []⟩).2).2
    let p : Private G := ⟨fun _ => some x, 0, ∅⟩
    (∃ a, (answerLate Task.plan μ (.reply 0 r p) w).2.runs = [a] ∧ a.own.1.named c = some x ∧ a.wait.isSome) ∧
    ∃ a, (answer Task.plan μ (.reply 0 r p) w).2.runs = [a] ∧ a.own.1.named c = none
end LateNames
end MoulinHelped
