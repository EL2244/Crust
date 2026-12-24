import Refine.FrazilRobust.Statement.Safe
/-! # The crate frazil-robust computes its specification

The namespace frazil_robust holds the translation of the crate, over those of mldsa, moulin-core, clmul, seed-engine with the features firm and
sealed, and frazil with levers and sealed, and with parts for three further calls (cargo also turns on inner, which only opens calls). The files of this folder write specs/frazil-robust.md as functions on numbers, bytes and the rings
of Refine.SeedEngine. Read Profile, Letter, Items, Draw, Commit, Audit, Batch, Story, Holder, Certificate, Calls, Rebuild, Rows, Case, List, Held, Ahead,
Audited, Party, Watch, Books, Course, Office, Coordinator, Rules and Safe in this order.

*Claims on code* say that a call returns and gives the reply, the refusal and the new state of the specification. Up to Certificate they need no more than
words of 64 bits, the laws of the calls on AES and hashes, values and replies of the stated shapes, caps on counts and lengths, and enough good strings in
streams. From Rebuild on the specification is a
script, which calls the engine for programs, runs, relays, mirrors, sheets, accounts, the search and signatures. These calls are taken as they return, and
a claim on a single call holds where they return with the shapes that demand names and the state has what demand asks of it. The same holds for the calls lifted and kits of the builder of
Frazil, for Setup::firm and for key generation. **Returning shows that they do return** in the states that calls reach, on dense streams (not proved of the
hashes, and false of a random oracle), under caps on counts and lengths, with a signature
among each 256 uses of the key for claims, if no two batches with one name have two sources and no last digest is zero. Of set-up and key
generation it covers the start alone. Held lists are read without their chain, points, numbers, picks and the reply to a first Step that was refused. After the end
of a batch only its source and last digest are fixed. Approvals, numbers of letters, senders of answers, new links, fresh bytes and timers are any values from the
caller, whose duties are not claimed. Shares, keys, terms and groups are taken in shape. For key, t, A and tr of a group this rests on private fields. Origins are the
function of Refine.SeedEngineFirm, and no claim here says what they fix.

*No game is claimed.* Modelled joins the level, the chains of noise, the digits and sums of Commit, the points of (Z2), the sums of (Z1) and the queue of late
holders to RobustTables. No claim shows that honest parties and an honest coordinator fit one another, that an honest account is cleared, that
the rows of a shadow are not refused, or that only cheaters are named. No reached state with a list or a passed batch is shown. *Outside* are the features
lab and instruction (so the default build), the feature whitened below,
keys with a seal or on a family, the circuits of lifted and kits, Keccak on eight lanes, time, wiping, the stack and the success of allocation. -/
namespace Refine.FrazilRobust
open frazil_robust (Ext)
variable [X : Ext]

/-- Rows, byte forms, sources, memory and holders. -/
def Forming : Prop := Rows ∧ Readers ∧ Letters ∧ Rereads ∧ Orders ∧ Sources ∧ Stocks ∧ Rosters ∧ Starts ∧ NewHolders
/-- The values of a batch and of its audit. -/
def Values : Prop := Draws ∧ Responds ∧ Sites ∧ Centres ∧ Commits ∧ Adds ∧ Sets ∧ Openings ∧ Blends ∧ Answers ∧ Tests ∧
  Programs ∧ Hearing ∧ Describes ∧ Nonces ∧ Cuts
/-- The view of a list, certificates and cases. -/
def Telling : Prop := Tales ∧ Cases ∧ Tags ∧ Opens ∧ Prefaces ∧ Judges ∧ Redraws ∧ Forms ∧ Reruns ∧ LateCases ∧ EarlyCases ∧ DeadCases ∧ Holding
/-- A party. -/
def Parties : Prop := Lists ∧ Steps ∧ Showings ∧ Disputes ∧ Prepares ∧ Audits ∧ Starting ∧ Answering ∧ Timers
/-- The coordinator. -/
def Coordinators : Prop := Watches ∧ Opens' ∧ Rounds ∧ Starts' ∧ Tells
/-- In a state that is reached no call that changes a party panics, and together with Coordinators no call of the coordinator does. -/
def Returning : Prop := Accepts ∧ PartyRuns ∧ CoordinatorRuns ∧ StartsReturn ∧ Entered ∧ Lives ∧ Tasks
/-- Rules of the specification. -/
def Rules : Prop := Keeps ∧ Unmarked ∧ Repeats ∧ Withdrawn ∧ Begins ∧ Approves ∧ StaysHeld ∧ Shown' ∧ MaskedStays ∧ OneUse ∧ Verifies
omit X in
/-- The functions of the model. -/
def Modelled : Prop := Levels ∧ PlacesJoined ∧ CommitJoined ∧ LanesJoined ∧ QueueJoined

omit X in
def Claim : Prop := Met ∧ Staged ∧ Modelled ∧ ∀ [Ext], Forming ∧ Values ∧ Telling ∧ Parties ∧ Coordinators ∧ Returning ∧ Rules

end Refine.FrazilRobust
