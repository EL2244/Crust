import Model.TR.CmdEasy
import Model.TR.CmdFirst
import Model.TR.CmdReply
import Model.TR.CmdFin
import Model.TR.CmdPhase
import Model.TR.Ends
namespace E2E.TR
set_option linter.unusedSectionVars false
open Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

theorem keeps (c : Cx) : ∀ q : RCmd K, Keeps c q
  | .first h ns cts rc => keeps_first c h ns cts rc
  | .reply h x sum rc => keeps_reply c h x sum rc
  | .fin h => keeps_fin c h
  | .request h I m => keeps_request c h I m
  | .phase h t x sum => keeps_phase c h t x sum
  | .free h t j x => keeps_free c h t j x
  | .hash _ => keeps_easy c _ trivial | .ro _ => keeps_easy c _ trivial | .ek _ => keeps_easy c _ trivial
  | .setEk .. => keeps_easy c _ trivial | .okRun .. => keeps_easy c _ trivial | .approve .. => keeps_easy c _ trivial
  | .withdraw .. => keeps_easy c _ trivial | .task .. => keeps_easy c _ trivial | .drop _ => keeps_easy c _ trivial
  | .copy _ => keeps_easy c _ trivial | .handed .. => keeps_easy c _ trivial

theorem hopRef (K : Kem1) [Tb K] : StmtRefG K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) := ref_of_keeps K keeps
theorem hopRefS (K : Kem1) [Tb K] : StmtRefSG K (simS K) := refS_of_keeps K keeps
end E2E.TR
