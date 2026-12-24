import Model.SR.CmdEasy
import Model.SR.CmdFirst
import Model.SR.CmdReply
import Model.SR.CmdFin
import Model.SR.CmdPhase
import Model.SR.Ends
namespace E2E.SR
open Skel E2E E2E.RO
variable {K : Kem1}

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

theorem hopRef (K : Kem1) : StmtRef K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) := ref_of_keeps K keeps
theorem hopRefS (K : Kem1) : StmtRefS K (simS K) := refS_of_keeps K keeps
end E2E.SR
