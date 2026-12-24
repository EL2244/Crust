import Adaptive.SeedTop
import Adaptive.SeedCca
import Adaptive.End
/-! The end theorems when a corruption reveals the coins of make. -/
namespace Threshold.Moulin.Adaptive
noncomputable def reductionD := reduceD JCode.entry fits
/-- **Unforgeability under adaptive corruption, with the coins of make revealed, on the program text.** -/
theorem secureS : SecureS JCode.entry reductionD := blind.elim fun _ h => secureS_of h.1 h.2
noncomputable def reductionTD := reduceTD JCode.entry fits
/-- **The same with a clock.** -/
theorem secureTS : SecureTS JCode.entry reductionTD := blind.elim fun _ h => secureTS_of h.1 h.2
noncomputable def reductionKD := E2E.AK.ccaA (K := mlkemS)
theorem le_sums {a z : Rat} {k r : Nat} {f g : Nat → Nat → Rat} (e : ∀ u t, f u t = g u t)
    (h : a ≤ Skel.lsum (List.range k) (fun u => Skel.lsum (List.range r) fun t => f u t) + z) :
    a ≤ Skel.lsum (List.range k) (fun u => Skel.lsum (List.range r) fun t => g u t) + z := by
  rwa [show g = f from funext fun u => funext fun t => (e u t).symm]
theorem openedS_of {cca : (k r : Nat) → _ → Nat → Nat → Bytes → Bytes → E2E.AK.Ky → Skel.Prog Bytes E2E.AK.Ky Bool}
    (H : E2E.AK.StmtCca mlkemS cca) : OpenedS cca := fun δ γ G k r c q D a b =>
  ⟨le_sums (fun u t => cca_eq (cca k r D u t)) (H δ γ (goodS G) k r c q D a b).1, (H δ γ (goodS G) k r c q D a b).2⟩
/-- **The game with openings of seeds rests on IND-CCA.** -/
theorem openedS : OpenedS reductionKD := openedS_of (E2E.AK.hopCcaA mlkemS)
end Threshold.Moulin.Adaptive
