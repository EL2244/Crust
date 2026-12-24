import Refine.MoulinSealedBound.AdaptiveMoves.Statement
import MoulinMajority.Sealed.Adaptive.Moves.Algorithm.Statement
/-! # The solvers around an attacker on the code with key runs and falls, as quantum algorithms

The leading term of `UnforgeableQuantum` and of `SecretQuantum`, one for each key inside `lossFalls`, is the advantage of a named circuit against key-only forgery of stock ML-DSA-65 with t shown. This is the forger in the first claim, and in the second
the signer, which finds the key and signs with it, where 2^-171 is added for a failure to sign. The circuit holds the registers, slots and layers of the attacker. It passes each call and each fall on to the game on bytes, but for bids that `Short` refuses, which it drops. Then it runs the relay, the part that
forms the state of a fallen machine, the reduction and the solver. These claims name no translated call, so they tie no code and no change of the code can fail them. They meet the bounds at N = M, with `G.Fit` from `Suits`.

The counts are four calls in four layers for each call in superposition and two calls for each classical one, where private calls are not told from calls of H. A real call of XOF at the label of the tie weights is two calls here, so the count is up to eight. All limits and
figures of `Sealed/Adaptive/Moves/Algorithm/Statement` hold: quantum-accessible memory, exact draws, private random oracles that no lemma trades for a standard assumption, choices in the place of a parse, the KEM as free code, own calls that are bounded in sum over the
game, and no count of memory or work. The solvers against the KEM are the players of `Sealed/Adaptive/Moves/Quantum` around the same attacker, which `Met` names. -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Common Common.Threshold MoulinMajority.Adaptive MoulinMajority.Adaptive.Late MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes (Circuit)

/-- The term of `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ (A : Foe G Claim) q d h N, G.Fit → Sends Call.isOra A.shadow N → A.Caps Call.isOra 1 q d h →
  let R := relay T K G Claim; let U := evenly (gear K G) (forging G); let B := (unlayer (gear K G) (forging G)).run (R.run (raised T K A).shadow)
  let n := calls G N + 2 * h; let P (C) := World.rom.nma65 true (forgerFallsLate G false κ B) = World.rom.nma65 true C
  Circuit (R.comp (U.comp (forgingFallsLate G false κ))) (raised T K A) q d n (forgerFallsLate G false κ B) P ∧
  Circuit (R.comp (U.comp (forgingLightLate G false κ))) (raised T K A) q d n (forgerLightLate G false κ B) P
/-- The term of `SecretQuantum` is 2^-171 plus the advantage of the named circuit of the signer, over each of the two simulators. -/
def SignerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ pre (A : Foe G (Guess G)) q d h N, G.Fit → Sends Call.isOra A.shadow N → A.Caps Call.isOra 1 q d h →
  let R := relay T K G (Guess G); let U := evenly (gear K G) (naming G); let B := (unlayer (gear K G) (naming G)).run (R.run (raised T K A).shadow)
  let n := calls G N + (2 ^ 18 + 2) + 2 * h; let P (C) := resigned G B pre κ = World.rom.nma65 true C + 1 / 2 ^ 171
  Circuit (R.comp (U.comp (thenSigning (findingFallsLate G κ) pre))) (raised T K A) q d n (signerFallsLate G κ B pre) P ∧
  Circuit (R.comp (U.comp (thenSigning (findingLightLate G κ) pre))) (raised T K A) q d n (signerLightLate G κ B pre) P
end Refine.MoulinSealedBound.AdaptiveMoves
