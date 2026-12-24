import Model.AR.CmdEasy
import Model.AR.CmdFirst
import Model.AR.CmdReply
import Model.AR.CmdFin
import Model.AR.CmdPhase
import Model.AR.CmdHear
import Model.AR.Ends
import Model.AR.Adv
import Model.AR.After
import Model.AR.Cor
import Model.AR.Cut
import Model.AR.CorruptionZ
import Model.AR.Lite
import Model.AR.Loop
import Model.AG.Stmt
namespace E2E.AR
open Skel E2E E2E.RO
variable {K : Kem1}

theorem keeps (c : Cx) : ∀ q : RCmd K, Usual q → Keeps c q
  | .first h ns cts rc, _ => keeps_first c h ns cts rc
  | .reply h x sum rc, _ => keeps_reply c h x sum rc
  | .fin h, _ => keeps_fin c h
  | .hear p name q, _ => keeps_hear c p name q
  | .request h ms I m, _ => keeps_request c h ms I m
  | .unseal h t tags, _ => keeps_unseal c h t tags
  | .phase h t x sum lk, _ => keeps_phase c h t x sum lk
  | .check h t j ys, _ => keeps_check c h t j ys
  | .free h t g bit x, _ => keeps_free c h t g bit x
  | .hash _, _ => keeps_easy c _ trivial | .ek _, _ => keeps_easy c _ trivial
  | .setEk .., _ => keeps_easy c _ trivial | .okRun .., _ => keeps_easy c _ trivial | .approve .., _ => keeps_easy c _ trivial
  | .withdraw .., _ => keeps_easy c _ trivial | .drop _, _ => keeps_easy c _ trivial
  | .copy _, _ => keeps_easy c _ trivial | .handed .., _ => keeps_easy c _ trivial
theorem steps (K : Kem1) : AllSteps K := ⟨keeps, uncut_hear, stTask K, stAdv K, stCor K, stCut K, stCorruption0 K, stAfter K, stLoop K, stLite K⟩

theorem hopRefA (K : Kem1) : AG.StmtRefA K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) := refA_of (steps K)
theorem hopRefB (K : Kem1) : AG.StmtRefB K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) := refB K
theorem hopNoCutA (K : Kem1) : AX.StmtNoCutA K := nocutA_of (steps K)
end E2E.AR
