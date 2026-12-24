-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Rust.MoulinMajorityFull.Types.Audit
import Rust.MoulinMajorityFull.Types.Batch
import Rust.MoulinMajorityFull.Types.Circuit
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.CoordinatorInbound
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.CoreSrcMarker
import Rust.MoulinMajorityFull.Types.CoreSrcOpsArith
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.EngineCheck
import Rust.MoulinMajorityFull.Types.EngineDeal
import Rust.MoulinMajorityFull.Types.EngineGauss
import Rust.MoulinMajorityFull.Types.EngineGaussScan
import Rust.MoulinMajorityFull.Types.EngineMod
import Rust.MoulinMajorityFull.Types.Error
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Identify
import Rust.MoulinMajorityFull.Types.Key
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkLine
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Moved
import Rust.MoulinMajorityFull.Types.Ntt
import Rust.MoulinMajorityFull.Types.Open
import Rust.MoulinMajorityFull.Types.PackedCheck
import Rust.MoulinMajorityFull.Types.PackedClaims
import Rust.MoulinMajorityFull.Types.PackedCover
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.PackedSizes
import Rust.MoulinMajorityFull.Types.PackedSlots
import Rust.MoulinMajorityFull.Types.PackedSums
import Rust.MoulinMajorityFull.Types.Params
import Rust.MoulinMajorityFull.Types.Participant
import Rust.MoulinMajorityFull.Types.ParticipantRuns
import Rust.MoulinMajorityFull.Types.Pick
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Replay
import Rust.MoulinMajorityFull.Types.Resharing
import Rust.MoulinMajorityFull.Types.ResharingApproval
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Shamir
import Rust.MoulinMajorityFull.Types.SignerParty
import Rust.MoulinMajorityFull.Types.SignerSession
import Rust.MoulinMajorityFull.Types.SignerValues
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

end moulin_majority_full
