import Rime.Estimates.Repair.Proof.KeyGeneration.Top
import Rime.Estimates.Repair.Proof.MoveClashTop
import Rime.Estimates.Repair.Proof.MoveKemTop
import Rime.Estimates.Repair.Proof.MoveMacTop
import Rime.Estimates.Repair.Proof.MoveSeedTop
import Rime.Estimates.Repair.Proof.MoveWrapTop
import Rime.Estimates.Repair.Proof.MoveZeroTop
import Rime.Estimates.Repair.Proof.OverCd
import Rime.Estimates.Repair.Proof.OverJoin
import Rime.Estimates.Repair.Proof.ToolLastTop
noncomputable section
namespace Rime.Estimates.Repair.Keygen
open Classical Function Shared.Games Shared.GamesRime Common
variable [M : Caps]
theorem claims_of (h : Outlasts) : Claims :=
  ⟨joins solvers tools (Moves.seeds tools) (Moves.clashes tools) (Moves.kems tools h) (Moves.wraps tools) (Moves.zeros tools)
      (Moves.macs tools) (Moves.lids tools) Moves.counts Still.Keygen.claims.1,
    grows solvers, profiled_of tools Still.Keygen.claims.2.2.1, eufShape tools, kemShape_of tools Still.Keygen.claims.2.2.2.2.1,
    prfShape_of tools Still.Keygen.claims.2.2.2.2.2⟩
theorem claims : Claims := claims_of outlasts
namespace Cd
theorem profiled (tl : Tools) : Profiled := profiled_of tl (Still.Keygen.Cd.profiled tl)
end Cd
end Rime.Estimates.Repair.Keygen
