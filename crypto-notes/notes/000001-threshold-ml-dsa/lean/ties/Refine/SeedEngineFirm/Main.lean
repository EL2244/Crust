import Refine.SeedEngineFirm.Statement
import Refine.SeedEngineFirm.Proof.Account
import Refine.SeedEngineFirm.Proof.Builder
import Refine.SeedEngineFirm.Proof.BuiltRules
import Refine.SeedEngineFirm.Proof.Claiming
import Refine.SeedEngineFirm.Proof.Claims
import Refine.SeedEngineFirm.Proof.Dispute.Bounds
import Refine.SeedEngineFirm.Proof.Filling
import Refine.SeedEngineFirm.Proof.Fit
import Refine.SeedEngineFirm.Proof.Honest.Whole
import Refine.SeedEngineFirm.Proof.HonestSearch
import Refine.SeedEngineFirm.Proof.Origin
import Refine.SeedEngineFirm.Proof.Origin.Name
import Refine.SeedEngineFirm.Proof.Party
import Refine.SeedEngineFirm.Proof.Probe
import Refine.SeedEngineFirm.Proof.Prove.Book
import Refine.SeedEngineFirm.Proof.Prove.Piles
import Refine.SeedEngineFirm.Proof.Prove.Star.Lay
import Refine.SeedEngineFirm.Proof.Prove.Told
import Refine.SeedEngineFirm.Proof.Replay
import Refine.SeedEngineFirm.Proof.Rest
import Refine.SeedEngineFirm.Proof.SearchEnds
import Refine.SeedEngineFirm.Proof.SearchOwner
import Refine.SeedEngineFirm.Proof.Sweep
import Refine.SeedEngineFirm.Proof.Trace.Last
import Refine.SeedEngineFirm.Proof.Honest.Account
import Refine.SeedEngineFirm.Proof.Honest.Batch
import Refine.SeedEngineFirm.Proof.Honest.Blame
import Refine.SeedEngineFirm.Proof.Honest.Check
import Refine.SeedEngineFirm.Proof.Honest.Desk
import Refine.SeedEngineFirm.Proof.Honest.Fit
import Refine.SeedEngineFirm.Proof.Honest.Gap
import Refine.SeedEngineFirm.Proof.Honest.Hands
import Refine.SeedEngineFirm.Proof.Honest.Joins
import Refine.SeedEngineFirm.Proof.Honest.Round
import Refine.SeedEngineFirm.Proof.Honest.Rows
import Refine.SeedEngineFirm.Proof.Honest.Run
import Refine.SeedEngineFirm.Witness.Audits
import Refine.SeedEngineFirm.Witness.Keys
import Refine.SeedEngineFirm.Witness.Parts
import Refine.SeedEngineFirm.Witness.Last
import Refine.SeedEngineFirm.Witness.Plans
import Refine.SeedEngineFirm.Witness.Plays
import Refine.SeedEngineFirm.Witness.Rounds
import Refine.SeedEngineFirm.Witness.Run
import Refine.SeedEngineFirm.Witness.Search
import Refine.SeedEngineFirm.Witness.Sheets
import Refine.SeedEngineFirm.Witness.Whole
/-! # The claims on the feature firm of seed-engine -/
namespace Refine.SeedEngineFirm.Main
open Proof

theorem streams : Streams := ⟨padStreams_holds, padUnits_holds, unitTables_holds, rowSizes_holds, sweeps_holds, takesRows_holds, packs_holds,
  wordCalls_holds, wordsJoined_holds, probes_holds, masks_holds⟩
theorem keys : Keys := ⟨crews_holds, crewed_holds, keyCalls_holds, keysJoined_holds, rosters_holds, signers_holds, fitCalls_holds,
  fitCounts_holds, agreed_holds⟩
theorem evidence : Evidence := ⟨signedLists_holds, spots_holds, opensKeys_holds, showsKey_holds, sketches_holds, attests_holds,
  certifies_holds, judges_holds⟩
theorem programs : Programs := ⟨Builder.starts_holds, Builder.firstCalls_holds, Builder.laterCalls_holds, Builder.firmCalls_holds, Builder.imports_holds,
  Builder.finishes_holds, Builder.closes_holds, Builder.grown_holds, Builder.ranged_holds, Builder.keeps_holds,
  Builder.batchRules, Builder.runRules, Builder.draftRules, loads_holds, reads_holds, counts_holds, listed_holds, onFirm_holds⟩
theorem rounds : Rounds := ⟨factors, scales, parts, vectors, births_holds, commitCalls_holds, entryCalls_holds, wholes_holds, spreads_holds,
  evenLifts⟩
theorem parties : Parties := ⟨startsFirm_holds, growsFirm, takesFirm_holds, sendsFirm_holds, endsFirm_holds, takesGiftsFirm, tellsFirm, opening,
  safeFirm_holds, phases⟩
theorem desks : Desks := ⟨desksStart_holds, relaysFirm_holds, desksServe_holds, oneChainFirm, getters⟩
theorem cases : Cases := ⟨firmMirrored_holds, blanks_holds, mirrors_holds, given_holds, givenInRange_holds, formsWires_holds,
  laneCalls_holds, readers_holds, named_holds, origins_holds, originsName_holds, records_holds, sources_holds, namesAudit_holds, drafts_holds,
  finished_holds, audits_holds, pours_holds⟩
theorem accounts : Accounts := ⟨grows_holds, lays_holds, books_holds, piled_holds, tolds_holds, plains_holds, wordRows_holds, runRows_holds,
  rowsTotal_holds, rowsFit_holds, proves_holds, summaries_holds, total_holds, decides_holds⟩
theorem disputes : Disputes := ⟨replays_holds, traces, responds_holds, searches_holds, bounds_holds, claiming_holds, basics_holds⟩
theorem sparing : Sparing := ⟨setupsAgree, fitKeeps, keysShared, wordsCancel, veilsFit, decisionSpares, keySpares, pointGuarded, judgeSpares,
  sketchSpares, signsHold⟩
theorem passing : Passing := ⟨entriesOpen, deskSpares, partyFollows, joinPasses, drawsShare, padsCancel,
  coversVanish, wordsVanish, roundShows, firstTracks, levelTracks, endCancels, commitWords,
  entriesCancel, tallyPasses, repliesShow, placeRows, wiresShared, linkHolds, batchPasses,
  runWiresShared, runRowsHold, runPasses⟩
theorem clearing : Clearing := ⟨partsAdd, rowsZero, formsFit, sheetsFit, plainFits, answersFit, proverFits,
  deskMatches, proverSends, mirrorsSplit, mirrorsFit, copiesFit, fillsKeep, rulesFollow⟩
theorem describing : Describing := ⟨batchPartsAdd, probedAdds, batchKeeps⟩
theorem searching : Searching := ⟨spared_holds, keySpared_holds, publicSteps_holds, opened_holds, logs_holds, stood_holds,
  faithfully_holds, ownersSpared_holds, dealerTrue_holds, wiresFit_holds, unnamed_holds, searchEnds_holds⟩
theorem canHold : CanHold := ⟨crewsMet, signingMet, certificatesMet, plansMet, playsMet, partsMet, auditsMet, roundsMet,
  checksMet, wholeMet, passesMet, Met.runMet, statementsMet, searchesMet, endsMet, unnamedMet⟩
theorem refines : Claim := ⟨streams, keys, evidence, programs, rounds, parties, desks, cases, accounts, disputes, sparing, passing, clearing,
  describing, searching, canHold⟩

end Refine.SeedEngineFirm.Main
