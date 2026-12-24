import Refine.MoulinMajorityFull.Proof.ClaimCombinedKeeps
import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import Refine.MoulinMajorityFull.Proof.ClaimFedCombined
import Refine.MoulinMajorityFull.Proof.ClaimWider
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Common (Gains)
open Shared.Gauss (selfTarget)

theorem combinedOnCodeFor_ofCombined {win : Verdict} {N : ℕ} {P : (G : Setup) → Program G}
    (hT : ∀ (G : Setup) (k : Kit G), k.Ok → k.Takes → ∀ r (A : Attacker G (Named G)) (v : Gains) M, Reach k M →
      v.Bounds Move.isOra A → Common.Sends Move.isOra A M →
      chance k N (P G) r (fun g o w => win k g o w) A ≤
        Game.chance ((Approvals.approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A) +
          (stops v M + clashes k)) : CombinedOnCodeFor win N P := by
  intro G k M ok tk caps reach r
  refine ⟨fun A q d h hA hq hd hh hs Y Z hZ hY => ?_, fun A h hA hh hs Y Z hZ hY => ?_⟩
  · have t := hT G k ok tk r A.shadow (Mix.mixed q d h) M reach (Mix.claim _ _ _ _ _ A q d h hA) hs
    have w := whole_adversary (N := N) ok caps hA hq hd hh hs hZ hY
    have b := gate_one_le_whole_adversary k N A.shadow
    push_cast at w ⊢
    linarith
  · have t := hT G k ok tk r A (Gains.counted h) M reach ((Hop.tools.meets _ _ _ _ _).1 A h hA) hs
    have w := whole_adversary_counted (N := N) ok caps hA hh hs hZ hY
    have b := gate_one_le_whole_adversary k N A
    push_cast at w ⊢
    linarith
theorem combinedOnCodeFor_of_keepsCombined {win : Verdict} {N : ℕ} {P : (G : Setup) → Program G}
    (hK : ∀ (G : Setup) (k : Kit G), k.Ok → k.Takes → ∀ r M, Reach k M →
      Keeps k N (P G) r M (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) (fun g o w => win k g o w))
    (hC : ∀ (G : Setup) (k : Kit G), k.Ok → (besideProg k (relayPlain k N (finEnd (G := G))) outEnd (lost 0)).SourcedCounted) :
    CombinedOnCodeFor win N P :=
  combinedOnCodeFor_ofCombined fun G k ok tk r A v M hR hv hM =>
    transfer_besideCombined k N (P G) r (relayPlain k N finEnd) outEnd (relayPlain_passes k N _) (hK G k ok tk r)
      (besideProgCombined_sc k _ outEnd (hC G k ok)) A v M hR hv hM
end Refine.MoulinMajorityFull
