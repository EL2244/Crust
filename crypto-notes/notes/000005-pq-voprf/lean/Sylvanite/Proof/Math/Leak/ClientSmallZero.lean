import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.ClientSmall
import Sylvanite.Proof.Math.Leak.ClientClaim
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Quantum.ClaimKey
/-! The zero core for the parties with leakage, and the quantum cores over strings. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Final Scheme Quantum Bridge
open _root_.Sylvanite.Comp hiding pure bind
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  {Good : P.PkWit → Prop} {X : (typed T.W (parties L T.W) Good).Last}

/-- `X` permits only what `Final.lastT` permits. -/
def Permits (X : (typed T.W (parties L T.W) Good).Last) : Prop :=
  ∀ H ref tag len l, May H (X.permit ref tag len) (l, true) →
    ∃ l', May H ((Final.lastT T.W Good).permit ref tag len) (l', true)

variable {L T}

theorem zeroLaws (h : Permits L T X) (H) : ZeroLaws T.W (parties L T.W) Good X H where
  det := T.costPk.det
  validate pk o h := by
    simp only [May, parties, eval_map] at h
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact ha
  permit kid tag x l e :=
    let ⟨l', e'⟩ := h H _ _ _ l e
    (T.zeroLaws (Good := Good) H).permit kid tag x l' e'

theorem zeroCore (h : Permits L T X) (hp : 2 ^ num(fpBits) ≤ P.p) :
    (typed T.W (parties L T.W) Good).ZeroCore T.model X zeroBound :=
  zeroCore_closed _ T.pointwise (fun H _ => zeroLaws h H) hp

theorem q_zeroCore (h : Permits L T X) (hp : 2 ^ num(fpBits) ≤ P.p) (M : Reg Bytes) :
    (typed T.W (parties L T.W) Good).ZeroCore (T.qmodel M) X Claim.zeroBound := fun A _ u n hA => by
  refine (zero_le_game (T.qpointwise M) (fun H _ => zeroLaws h H) A u n).trans ?_
  obtain ⟨B, hB, e⟩ := claim_apart T.β (zeroPick T.W Good n A) (fun _ => free_liftR _)
    (cost_zeroPick T.W Good hA)
  exact (congrArg (Pr · _) e).trans_le ((Claim.zeroGame_le C.spread hB).trans (Claim.badErr_le hp _))

end Sylvanite.Leak

namespace Sylvanite.Suites
open Final Nizk Quantum Quantum.Claim

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_q_keyCore (s : SuiteId) (L M) : (typed s.setting.W (Leak.parties L s.setting.W)
    s.priv.Good).KeyCore (s.setting.qmodel M) (goodKey s.setting.W s.priv.Good)
    (keyBound s.key.cv) :=
  s.q_keyCore (Leak.loads L _ s.setting.costPk.verify)
    (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel) M

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_q_bindCore (s : SuiteId) (L M) : (typed s.setting.W (Leak.parties L s.setting.W)
    s.priv.Good).KeyCore (s.setting.qmodel M) (fun _ _ => Pure.pure true) bindBound :=
  s.q_bindCore (Leak.loads L _ s.setting.costPk.verify)
    (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel) M

end Sylvanite.Suites
