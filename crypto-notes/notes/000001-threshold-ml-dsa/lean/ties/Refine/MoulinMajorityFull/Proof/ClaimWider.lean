import Refine.MoulinMajorityFull.Proof.ClaimCombined
import Refine.MoulinMajorityFull.Proof.CodeMath
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
/-! # The bound at level 0 on code, for any verdict

CombinedOnCodeFor is the claim of Proof.ClaimCombined with any verdict in the place of Lost, under the same premises
and with the same bound. Proof.ClaimWiderTop gives it from Keeps, so a verdict must imply the event of the combined
game beside the code, less the rare answers that the whole game logs. All that Proof.ClaimCombined lists as ideal,
restricted, added or left out holds here, but for what a wider verdict adds. -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Reduction
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Common (Gains)
open Shared.Gauss (selfTarget)

/-- A verdict on the world and the named output, for each setup, kit and program. -/
abbrev Verdict := ∀ {G : Setup}, Kit G → {P : Program G} → (g : Tables) → Named G → World P g → Prop
variable {G : Setup}

/-- BoundOnCode for the verdict win. -/
def BoundOnCodeFor (win : Verdict) (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (A : Attacker G (Named G)) (q d h : ℕ)
    (stop : ℝ) : Prop :=
  ∀ Y Z : ℝ, let B := front k 0 (adversary k N A)
  ManyKeys.advantage k ((safe k false).run ((probed k 0).run B)) ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run
      ((simulator G).run (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i)))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  chance k N P r (fun g o w => win k g o w) A ≤ OnBytes.bound q d h G.maxKeys 0 Y Z + stop
/-- CombinedOnCode for the verdict win. -/
def CombinedOnCodeFor (win : Verdict) (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
    k.Takes → Caps k (sent M) → Reach k M → ∀ r,
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Named G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M →
    BoundOnCodeFor win k N (P G) r A.shadow q d (h + own M) (stops (Mix.mixed q d h) M + clashes k)) ∧
  ∀ (A : Attacker G (Named G)) h, (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    BoundOnCodeFor win k N (P G) r A 0 0 (h + own M) (stops (Gains.counted h) M + clashes k)

end Refine.MoulinMajorityFull
