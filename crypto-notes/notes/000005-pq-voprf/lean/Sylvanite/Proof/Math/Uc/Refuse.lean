import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Uc.RefuseT9Main
import Sylvanite.Proof.Math.Uc.RefuseCost
import Sylvanite.Proof.Math.Uc.RefuseT11
import Sylvanite.Proof.Math.Uc.RefuseT13
import Sylvanite.Proof.Math.Uc.RefuseRare2Touch
import Sylvanite.Proof.Math.Uc.RefuseRare2Fp
import Sylvanite.Proof.Math.Uc.RefuseRare2Zero
/-! The probability that the functionality refuses for want of a ticket. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {v : Bool} {lim : ℕ∞} {α : Type}
  {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF m : ℕ}

include h
/-- **A missing ticket is a forgery**, if no deviation is allowed (`m = 0`) or requests have one output. -/
theorem refused_le {εS εZ} (hs : SimFull S C εS) (hz : S.ZeroCore (Rom Q A) P.toLast εZ)
    (hm : m = 0 ∨ S.nOut = 1) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (hybA U bytes v lim Z) (Run.Refused m) ≤ S.omuAdv (forger P bytes U.tools lim qH m Z) +
      εS (tRed S.nOut cKey cLoad cEval cVal qH u qU qE qV qS qF m) (qL + u) qS qF +
      εZ (tIn S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF m) u (qS * S.nOut) +
      (qS * S.nOut * (qS * S.nOut + qH) : ℕ) / (Fintype.card O : ℝ≥0∞) +
      (tLast S.nOut qH qV qF m : ℝ≥0∞) ^ 2 / (2 * Fintype.card O) := by
  refine ((refused_g2 h hm hZ).trans g2_audited).trans ?_
  refine (Privacy.Pr_mono (F := fun x => (((x.1.1.short.isSome ∧ ¬ Touch x.1.1 x.1.2.nonces ∧ ¬ x.2.1 ∧ ¬ x.2.2) ∨
    x.2.2) ∨ Touch x.1.1 x.1.2.nonces) ∨ x.2.1) _ fun x _ e => by tauto).trans ?_
  refine (Privacy.Pr_or ..).trans (add_le_add ((Privacy.Pr_or ..).trans (add_le_add ((Privacy.Pr_or ..).trans
    (add_le_add ?_ (zero2_le h hz hZ))) (touch_le h hZ))) (fp_le h hZ))
  exact ((audited_against h).trans (against_sim h hs hZ)).trans (add_le_add (against_omu h) le_rfl)

end Sylvanite.Final.Uc
