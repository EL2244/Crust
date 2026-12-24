import Sylvanite.Proof.Math.Final.ClientTyped
import Sylvanite.Proof.Math.Final.ClientClosed
import Sylvanite.Proof.Math.Final.LawsLast
/-! The hypotheses of the client theorems for a Sylvanite suite. -/
open ENNReal
namespace Sylvanite.Final.Setting
open Bridge Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

theorem closed (hL : T.Lens) {cKey cE cF : ℕ} (hC : T.sch.Costs T.sim cKey (2 ^ 9) (2 ^ 38) cE cF 3)
    {good εs εk} (hs : T.sch.SimCore T.sim T.model εs) (hk : T.sch.KeyCore T.model good εk)
    {l s f v ρ fs fk} (n : 2 ^ 9 ≤ l ∧ 2 ^ 38 ≤ s ∧ cF + P.nMain * 3 ≤ f ∧ P.nMain * (2 ^ 9 + 3) ≤ v)
    (bs : ∀ qH qL qS qF T, qH + l * qL + s * qS + f * qF ≤ T → εs qH qL qS qF ≤ qS * ρ + fs T)
    (bk : ∀ qH qL T, qH + l * qL ≤ T → εk qH qL ≤ fk T) :
    Closed (rom Bytes (RB Bytes Block)) T.β.lower T.sch T.sim good l s f v ρ fs fk :=
  ⟨⟨askStr, askStr_lower T.β, askStr_qbound⟩, T.Ok, _, _, _, _, εs, εk,
    .of T.pointwise (fun _ o => keyLaws T.plain_attempts o) (fun _ _ => honestLaws hL)
      (fun H _ => clientSim_width _ _ H) (clientSim_few _ _) hC hs hk,
    n.1, n.2.1, n.2.2.1, n.2.2.2, bs, bk⟩

end Sylvanite.Final.Setting
