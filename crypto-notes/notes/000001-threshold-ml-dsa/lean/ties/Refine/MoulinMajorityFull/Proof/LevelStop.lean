import Refine.MoulinMajorityFull.Proof.LevelSpec
import MoulinMajority.Proof.Combined.MetAll
/-! # The bound on the stop at levels 1 and 2

stopOn (Proof.LevelSpec) is the mean over the drawn tables of the chance that the model asks a Bad point or two points
that clash, in the combined game with the model as coordinator. Its bound is a search term for the rare values of Bad
and a collision term for the clashes, at the attacker's gains v, over the reads of the layer of approvals, the game
and the model (looksAt). Proof.LevelStopTop proves it.

The bound takes the pace of the model as a premise (ModelPace). After each question to the cheaters the model asks at
most w points and sends at most 128 messages before the next, and on each path it asks at most c (n + 1)^2 points,
since each of n batches may run up to n signing sessions. Proof.LevelPaceTop proves the pace. -/
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Node)
open scoped ENNReal
variable {G : Setup} {β : Type}

/-- The play on the model as a coordinator of the combined game, with the points that it asks. -/
def modelCoordinator (k : Kit G) (n : ℕ) : CoordinatorProg G (((Out G) × List Point) × List ℕ) :=
  (fun y => (y, y.1.2.1)) <$> logged (modelled k n) []
def finishCoordinator (s : OnBytes.Log G) : CoordinatorProg G β → Prog (Call G) Reply (Option β)
  | .ret y => .ret (some y)
  | .draw p g => .draw p fun b => finishCoordinator s (g b)
  | .ask (.inl (.ora z)) g => .ask (.inr (.ora z)) fun y => finishCoordinator s (g y)
  | .ask (.inl (.fn f)) g => .ask (.inr (.fn f)) fun y => finishCoordinator s (g y)
  | .ask (.inl (.committee ..)) g | .ask (.inl (.outside ..)) g | .ask (.inl (.start ..)) g | .ask (.inl (.reply ..)) g
  | .ask (.inl (.abort _)) g | .ask (.inl (.sign ..)) g | .ask (.inl (.hedge ..)) g | .ask (.inl (.refused ..)) g => finishCoordinator s (g none)
  | .ask (.inr none) g => finishCoordinator s (g s.parties.length)
  | .ask (.inr (some _)) g => finishCoordinator s (g idle)
/-- The coordinator's oracle calls. -/
def coordinatorAsks : ByteMove G ⊕ Option (Question G) → Bool
  | .inl (.ora _) => true
  | .inl (.fn _) => true
  | _ => false
/-- At a well-formed kit, after each question to the cheaters, the model asks at most w points and sends at most 128
messages before the next. It asks at most c (n + 1)^2 points on each path. -/
def ModelPace (w c : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (n : ℕ), k.Ok →
  OnBytes.Steady w (modelCoordinator k n) ∧ Law.Calls coordinatorAsks (modelCoordinator k n) (c * (n + 1) ^ 2)

/-- The number of reads over which the stop is bounded, for M messages of the attacker and n batches at the pace w and c.
With K = c (n + 1)^2, it counts 2^41 + 2^6 + K reads at each of 128 (M + 2) + 2 messages to the game below, and twice
max w K calls of the model for each of M + 2 messages. -/
def looksAt (w c M n : ℕ) : ℕ :=
  (2 ^ 41 + 2 ^ 6 + c * (n + 1) ^ 2) * (128 * (M + 2) + 2) + 2 * (max w (c * (n + 1) ^ 2) * (M + 2))
/-- The bound on the stop at the gains v. The search term pays for a stream spent mod P or mod q, a short SampleInBall, a
spent audit stream and a blank key of draws, and the collision term for a clash at 2^-512 a pair. -/
def stopBound (v : Gains) (w c M n : ℕ) : ℝ := let m := looksAt w c M n
  max 0 (v.search 2 m (spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255)) +
    max 0 (v.collide 2 m (1 / 2 ^ 512))

end Refine.MoulinMajorityFull.Level
