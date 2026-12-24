import Refine.SeedEngineFirm.Statement.BuiltRules
import Refine.SeedEngineFirm.Statement.Filling
import Refine.SeedEngineFirm.Statement.HonestBatch
import Refine.SeedEngineFirm.Statement.HonestCheck
import Refine.SeedEngineFirm.Statement.HonestGap
import Refine.SeedEngineFirm.Statement.HonestHands
import Refine.SeedEngineFirm.Statement.HonestJoins
import Refine.SeedEngineFirm.Statement.HonestRound
import Refine.SeedEngineFirm.Statement.HonestRun
import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Statement.HonestWhole
import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Statement.MetLast
import Refine.SeedEngineFirm.Statement.MetRound
import Refine.SeedEngineFirm.Statement.MetRun
import Refine.SeedEngineFirm.Statement.MetWhole
import Refine.SeedEngineFirm.Statement.Origin
import Refine.SeedEngineFirm.Statement.Rest
import Refine.SeedEngineFirm.Statement.SearchEnds
import Refine.SeedEngineFirm.Statement.SearchOwner
/-! # The feature firm of seed-engine computes its specification

The namespace seed_engine holds the translation of the crate with the features firm and sealed. The files of this folder write sections 2 to 6 and parts of sections 1 and 7
of specs/exact-robust.md and sections 2 to 4 of specs/frazil-robust.md as functions and machines, on those of Refine.SeedEngine.
There are three kinds of claims. Claims on calls say that the code returns and gives the values of these functions. They are transcriptions,
and say nothing of who cheats. Claims in the namespace Honest read no code, and say what these functions do on honest parties. Claims in the
namespace Met show that the premises can be met.

*What protects an honest party.* With at most f other holders, points that fit keep all honest points, and a decision on an account, a key
dispute, an opened sketch and a certificate on an account or a key name no holder that gave true values. Beside an honest coordinator a party is not named in Join,
in a round or at the lock, whatever the others send. Among honest preparers Join on one request and the same held bytes passes. If all have come to a reveal with no refusal and were
given the same public vectors and values on sets, a batch passes its tally if given wires are shared and own claims and ties hold, and a run
or an audit passes that tally if given wires are shared and copied lines hold. The rows of an honest prover of a run or an audit are zero, and
honest answers to an account fit, with zero at an honest prover that sends its message, which it can refuse only in a level. No step of the
search of a dead batch names a preparer that answers truly and holds true claims and ties, if all but at most f do so beside an honest coordinator, where the
step on a key asks that at most f of all holders deviate and is not
joined to the machines. After a failed tally on well-formed messages the search ends within 32 questions on named or late holders, or on
claims that do not cancel or do not fit, if the claims of more than f preparers keep three facts on true points, 2f + 1 points fit at each
request for a key (Sound), and public vectors are the replies to the logged messages (Replied). On plans under FirmOk an origin fixes the
stream, family, slot, ring, count and place of a drawn wire, and so its points at each holder in batches under one name on equal terms and
preparers, whatever number the plan gives it. All other claims on honest parties take one plan at all parties and the coordinator, and none
protects a holder on another numbering from being late or named.
*Joined to the model* RobustTools are keys of sets with their points, the weights of words and the notion of a fit. Veils, masks,
covers, tallies, accounts, certificates and searches are held against the specification by reading alone. The model gives each input a row
and each row two weights, where the code joins inputs into rows and lays a grid under one weight. Statement/Labels.lean lists labels of H' and says that
they differ.

*Not claimed.* No game is claimed, and no bound of the model is carried to the code. No claim says that masks, words, covers or veils hide a
value, that a false message makes a tally fail, that a false row survives an account only by chance, or that a signature cannot be forged. No
claim joins the steps into the whole course of a coordinator, says that honest parties come to a reveal, or leads from an honest run to the
shared wires and true lines of its audit. None leads from the machines to Sound, to Replied, to the ring that failed, to a true answer under a
claim on a key, to the point of a key or to the bound on its set. None says that the rows of Join, words, lanes or carried values of a dead
batch are zero at an honest party, so none clears it in the account that a search asks for. None says that the rows of plain_in and row fit among honest
holders. The rows on lanes of a dead batch are made by the
caller, who names the value of a set beyond its set, slot and count. In a key dispute of a search a point of a wrong length names its
sender beside a missing point too. No witness has a link, since its draws need values of the hash.
Whole plays have checks in K alone and no level, and the witness of a whole run has no early place or copied line.
Witnesses of searches lie in K, and none has true answers past the first question or reaches levels, ties, a key or an owner. That of Unnamed
names the sender of an empty answer at the first step.
*Calls with no claim on firm programs, plans and runs:* source_up, source_down, source_small, check, verdict, guard, seal, on_covering,
in_parts and outside of Program, targets, rings, verdict_bytes, ring_bundles and sealers of Plan, give_primes, give_large, give_factors, hand_k and hand_f of
Run, which find no such wire or place in a firm
plan, and the readers of Data. Setup::firm, the refusal of firm plans by Run::start and Run::open, the panic of Run on residues out of range,
the calls that read a field of a plan and the arithmetic of Lam are claimed in Refine.SeedEngine.

*Premises.* Words have 64 bits where Words64 stands. AES-256 and the call on alignment keep the laws Aes and Aligns. What a caller passes as
Outer, Held or Sent keeps IsOuter, IsHeld or Tells. Plans keep FirmOk, which the builder gives (Closes, Grown). A draw below a modulus returns
if its stream holds enough such strings, and no proof shows Coined of the real hash. A signer returns if some later use gives a signature. ML-DSA-87 is read at
the bounds on loops of the crate mldsa (Mldsa.used).
Counts lie under the stated caps. Some claims on honest parties take further rules on plans, which built plans keep (BatchRules, RunRules,
DraftRules) but for rules on copies and picks, which rest on callers. An honest prover that sends its message is cleared if 1 + ζ^256 is a unit for
each weight ζ of its stars (StarUnits).
*Duties of callers,* on which the claims on honest parties rest and which no call tests. All parties and the coordinator run one plan. No call hands in a note
of the lock. Before a send the caller has given, as values and not as lanes, the public vectors that lines read and that stand by then (Supplied).
Honest holders have equal seeds, and a crew comes
from these seeds. Each name g_0 is taken once, with secret coins. Messages arrive as they were sent, and a late party is not passed on as an
empty message. A vector is given once, as a sharing of degree f, and is split truly between a mirror and its shadow. Labels of who knows a
wire are true, and Outer and Held give the stored points. Given wires read lanes of basic or shown wires, under factors that clear the bits
that are not held. A sum place has more than f senders, lists of picks are given as lanes, and a batch has under 2^56 lanes. The side of a
sum place is given as μ plus the reply, its senders hand in their summands, no wire of the link is given, lines of a batch read no lane
numbers, and the coordinator is given the public vectors that the parties are given. An audit is filled from the runs whose attempts it took,
its mirrors from mirrors of closed runs, with copies in their slots. A digest of a sketch binds its pair. A holder signs values only as its
answer gave them, and a case fixes all rows.
*Outside.* The loop of counter mode in ext.rs, clmul on the processor's instruction, Keccak on eight lanes, the features lab, whitened
and zeros, the single use of salts, coins and names, time, wiping and the success of allocation. The compiler, the translators and the models
of Rust's library are trusted. -/
namespace Refine.SeedEngineFirm

/-- Pads, one pass over the seeds, words, masks and veils. -/
def Streams : Prop := PadStreams ∧ PadUnits ∧ UnitTables ∧ RowSizes ∧ Sweeps ∧ TakesRows ∧ Packs ∧ WordCalls ∧ WordsJoined ∧ Probes ∧ Masks
/-- Keys of sets, keys for claims, and points that fit. -/
def Keys : Prop := Crews ∧ Crewed ∧ KeyCalls ∧ KeysJoined ∧ Rosters ∧ Signers ∧ FitCalls ∧ FitCounts ∧ Agreed
/-- Spots, sketches and certificates. -/
def Evidence : Prop := SignedLists ∧ Spots ∧ OpensKeys ∧ ShowsKey ∧ Sketches ∧ Attests ∧ Certifies ∧ Judges
/-- The builder, the rules of its plans, and the calls that read a plan. -/
def Programs : Prop := Builder.Starts ∧ Builder.FirstCalls ∧ Builder.LaterCalls ∧ Builder.FirmCalls ∧ Builder.Imports ∧ Builder.Finishes ∧
  Builder.Closes ∧ Builder.Grown ∧ Builder.Ranged ∧ Builder.Keeps ∧ Builder.BatchRules ∧ Builder.RunRules ∧ Builder.DraftRules ∧
  Loads ∧ Reads ∧ Counts ∧ Listed ∧ OnFirm
/-- Bundles, covers, tallies and the check on slots. -/
def Rounds : Prop := Factors ∧ Scales ∧ Parts ∧ Vectors ∧ Births ∧ CommitCalls ∧ EntryCalls ∧ Wholes ∧ Spreads ∧ EvenLifts
/-- A party. -/
def Parties : Prop := StartsFirm ∧ GrowsFirm ∧ TakesFirm ∧ SendsFirm ∧ EndsFirm ∧ TakesGiftsFirm ∧ TellsFirm ∧ Opening ∧ SafeFirm ∧ Phases
/-- The coordinator. -/
def Desks : Prop := DesksStart ∧ RelaysFirm ∧ DesksServe ∧ OneChainFirm ∧ Getters
/-- Mirrors, origins, records and audits. -/
def Cases : Prop := FirmMirrored ∧ Blanks ∧ Mirrors ∧ Given ∧ GivenInRange ∧ FormsWires ∧ LaneCalls ∧ Readers ∧ Named ∧ Origins ∧ OriginsName ∧
  Records ∧ Sources ∧ NamesAudit ∧ Drafts ∧ Finished ∧ Audits ∧ Pours
/-- Rows, sheets and accounts. -/
def Accounts : Prop := Prove.Grows ∧ Prove.Lays ∧ Prove.Books ∧ Prove.Piled ∧ Prove.Tolds ∧ Plains ∧ WordRows ∧ RunRows ∧
  RowsTotal ∧ RowsFit ∧ Proves ∧ Summaries ∧ Total ∧ Decides
/-- The search of a dead batch. -/
def Disputes : Prop := Replays ∧ Traces ∧ Dispute.Responds ∧ Dispute.Searches ∧ Dispute.Bounds ∧ Dispute.Claiming ∧ Dispute.Basics
/-- Points of honest holders fit, and decisions, key disputes and certificates on an account or a key name none of them. -/
def Sparing : Prop := Honest.SetupsAgree ∧ Honest.FitKeeps ∧ Honest.KeysShared ∧ Honest.WordsCancel ∧ Honest.VeilsFit ∧
  Honest.DecisionSpares ∧ Honest.KeySpares ∧ Honest.PointGuarded ∧ Honest.JudgeSpares ∧ Honest.SketchSpares ∧ Honest.SignsHold
/-- The coordinator names no honest sender, and Join and the tallies of honest parties pass. -/
def Passing : Prop := Honest.EntriesOpen ∧ Honest.DeskSpares ∧ Honest.PartyFollows ∧ Honest.JoinPasses ∧
  Honest.DrawsShare ∧ Honest.PadsCancel ∧ Honest.CoversVanish ∧ Honest.WordsVanish ∧ Honest.RoundShows ∧
  Honest.FirstTracks ∧ Honest.LevelTracks ∧ Honest.EndCancels ∧ Honest.CommitWords ∧ Honest.EntriesCancel ∧
  Honest.TallyPasses ∧ Honest.RepliesShow ∧ Honest.PlaceRows ∧ Honest.WiresShared ∧ Honest.LinkHolds ∧ Honest.BatchPasses ∧
  Honest.RunWiresShared ∧ Honest.RunRowsHold ∧ Honest.RunPasses
/-- The rows of an honest prover are zero, and the sheets and answers of honest holders fit. -/
def Clearing : Prop := Honest.PartsAdd ∧ Honest.RowsZero ∧ Honest.FormsFit ∧ Honest.SheetsFit ∧ Honest.PlainFits ∧
  Honest.AnswersFit ∧ Honest.ProverFits ∧ Honest.DeskMatches ∧ Honest.ProverSends ∧ Honest.MirrorsSplit ∧ Honest.MirrorsFit ∧
  Honest.CopiesFit ∧ Honest.FillsKeep ∧ Honest.RulesFollow
/-- The parts that mirrors give of the points of a batch add up. -/
def Describing : Prop := Honest.BatchPartsAdd ∧ Honest.ProbedAdds ∧ Honest.BatchKeeps
/-- The search names no preparer that answers truly and holds true claims and ties, and it does not stall. -/
def Searching : Prop := Dispute.Spared ∧ Dispute.KeySpared ∧ Dispute.PublicSteps ∧ Dispute.Opened ∧ Dispute.Logs ∧ Dispute.Stood ∧
  Dispute.Faithfully ∧ Dispute.OwnersSpared ∧ Dispute.DealerTrue ∧ Dispute.WiresFit ∧ Dispute.Unnamed ∧ Dispute.SearchEnds
/-- The premises can be met. -/
def CanHold : Prop := Met.CrewsMet ∧ Met.SigningMet ∧ Met.CertificatesMet ∧ Met.PlansMet ∧ Met.PlaysMet ∧ Met.PartsMet ∧ Met.AuditsMet ∧
  Met.RoundsMet ∧ Met.ChecksMet ∧ Met.WholeMet ∧ Met.PassesMet ∧ Met.RunMet ∧
  Met.StatementsMet ∧ Met.SearchesMet ∧ Met.EndsMet ∧ Met.UnnamedMet
/-- All claims. -/
def Claim : Prop := Streams ∧ Keys ∧ Evidence ∧ Programs ∧ Rounds ∧ Parties ∧ Desks ∧ Cases ∧ Accounts ∧ Disputes ∧
  Sparing ∧ Passing ∧ Clearing ∧ Describing ∧ Searching ∧ CanHold

end Refine.SeedEngineFirm
