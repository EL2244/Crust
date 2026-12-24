import Refine.Yedoma.Statement
import Refine.Yedoma.Proof.Code.Builds
import Refine.Yedoma.Proof.Code.Passes
import Refine.Yedoma.Proof.Code.Sealing
import Refine.Yedoma.Proof.Code.Serves
import Refine.Yedoma.Proof.Coordinator
import Refine.Yedoma.Proof.Families
import Refine.Yedoma.Proof.Forms.Digits
import Refine.Yedoma.Proof.Forms.Gates
import Refine.Yedoma.Proof.Forms.Mixes
import Refine.Yedoma.Proof.Forms.Nonces
import Refine.Yedoma.Proof.Forms.Rounding
import Refine.Yedoma.Proof.Forms.Slots
import Refine.Yedoma.Proof.Import
import Refine.Yedoma.Proof.Joins
import Refine.Yedoma.Proof.Keygen
import Refine.Yedoma.Proof.Keygen.Lines
import Refine.Yedoma.Proof.Layout
import Refine.Yedoma.Proof.Lines.Rows
import Refine.Yedoma.Proof.Linked
import Refine.Yedoma.Proof.Party
import Refine.Yedoma.Proof.Picked
import Refine.Yedoma.Proof.ProfileModel
import Refine.Yedoma.Proof.Small
import Refine.Yedoma.Witness
/-! # The claims on yedoma -/
namespace Refine.Yedoma
open Proof
theorem settings : Settings := ⟨onProfiles, onSeals, profileOfModel, onSets, onShort, onCodes, mixes, rowsOfModel, shapes, rows⟩
theorem circuits : Circuits := ⟨membersFollow, addersFollow, addersHold, linesFollow, linesHold, linesTie, sortFollows, sortHolds,
  builderFollows, builderClear, builderKeeps⟩
theorem items : Items :=
  ⟨onOrders, onRequests, startReads, poolReads_of onOrders, poolChanges_of onOrders, poolKeeps, rulesOfModel, tables, countCalls, countsAsModel⟩
theorem batches : Batches := ⟨onLanes, dealBuilds, dealPlays, dealLasts, dealBuilt, dealPlayed, piecesFollow, piecesReturn,
  layoutFollows_on dealBuilds onLanes, repliesFollow, layoutReturns, repliesReturn, layoutTrue, batchFollows, watchFollows, batchReturns,
  watchReturns, startsOwn⟩
theorem sums : Sums := ⟨linesTied, mixesRows, gatesTied, picksFresh, nonceForms, roundingForms, slotForms, gateForms, stepForms⟩
theorem keys : Keys := ⟨onGroups, onShares, onImports, importCompletes, keygenFollows_of dealBuilds dealPlays onLanes onGroups onShares,
  programReturns_of dealBuilt, keygenReturns_of dealBuilt dealPlayed, keyForms, keyLines, joinsOwn_of dealBuilt, offFamilies⟩
theorem signing : Signing := ⟨scriptFollows, scriptReturns, scriptWaits, scriptAsModel, giveFollows, giveReturns, givesForms, givesDots⟩
theorem holders : Holders := ⟨partyFollows_of batchFollows, partyReturns_of batchReturns, partyRuns_of batchFollows batchReturns,
  startsAsModel, joinsAsModel, readable, approvesOnMacs, heldAsModel_of batchReturns, sealedHolder, Joined.sealsLow, freshSalts⟩
theorem coordinates : Coordinates := ⟨coordinatorFollows, coordinatorReturns, coordinatorRuns, plansFit, signsValid, signsBegun⟩
theorem engine : Joined.Claim := ⟨fun W _ aes => ⟨Joined.builds W, Joined.passes W aes⟩, Joined.servesOnDense⟩
theorem claim : Claim := ⟨settings, circuits, items, batches, sums, keys, signing, holders, coordinates, engine⟩
end Refine.Yedoma
