import Refine.Frazil.Statement.Chained
import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Statement.Dense
import Refine.Frazil.Statement.Ends
import Refine.Frazil.Statement.Fit
import Refine.Frazil.Statement.Gates
import Refine.Frazil.Statement.Honest
import Refine.Frazil.Statement.KeyMet
import Refine.Frazil.Statement.KeyShared
import Refine.Frazil.Statement.Layout
import Refine.Frazil.Statement.MadeShared
import Refine.Frazil.Statement.Options
import Refine.Frazil.Statement.Owed
import Refine.Frazil.Statement.Party
import Refine.Frazil.Statement.Profiled
import Refine.Frazil.Statement.Ready
import Refine.Frazil.Statement.Second
import Refine.Frazil.Statement.Shown
import Refine.Frazil.Statement.Sources
import Refine.Frazil.Statement.StepMet
/-! # The crate frazil computes its specification

The namespace frazil holds the translation of the crate with its default features levers and sealed, over those of mldsa,
moulin-core, clmul and seed-engine (with firm and sealed). The files of this folder write specs/frazil.md as functions on numbers,
bytes, the rings of Refine.SeedEngine and the vectors of FIPS 204. Claims on code say that calls return and give the values of these
functions (the reply, the refusal and the new state), or that they equal a script of calls. The other claims speak of the specification
alone. Read Profile, Families, Keys, Items, View, Forms, Sources, Draw, Moved, SecondDraw, Tables, Levers, Commit, Small, Garble, Stock, List,
Party, Coordinator, Honest, Shown, Fit, Owed, Round, Ready, Ends and StepMet in this order, and then Script, Batch, Gates, Layout, MadeShared, Options,
Digits, Keygen, Second, KeyShared, KeyMet, Chained, Joined, Dense and Profiled.

*No game is claimed.* The model MoulinTables plays on ideal batches, pads and digests, and no theorem carries its bound to the
code. Modelled joins single functions of the specification to those of the model. It leaves out marks, w*, the signature, keys, seeds,
pads, chains of hashes and the messages of two rounds. Profiled reads the parameters of each row on all sets, off the robust form and (H), as a profile of the model. This model has no late
approval, no seal and no lever. No claim bounds late approval. The code takes the option on the eleven rows and on the four further rows on all sets. The five
bytes of a profile name each option, and kid holds them through hashes.
*Rows.* Tabled is what valid accepts: the eleven rows of specs/frazil.md, the eight of specs/moulin-on-coverings.md, the eight of
specs/frazil-robust.md (firmTable, from its section 1), and the options late approval, guards (section 11) and levers (section
12). Served adds that fixed signers are named, and Loose that none are fixed. Listed rows are the eleven in the *bare* form, with no guard and no lever.
Single calls are claimed on Tabled, Served or Loose rows: those of a batch and of key generation on Loose rows and seeded keys, plain or sealed, and those of
the coordinator and of a holder on Served rows, with helpers left out. Parties, coordinators and the layout of a batch refuse the robust rows, whose claims end
with profiles, keys, draws and key generation. The layout, the plan and the three calls that make a coordinator refuse profiles that are not Tabled. No claim says so of parties, whose code tests the profile too, or of start, which the private fields of a share keep from such profiles. Runs of the engine that are firm are left out. Joined takes batches, holders and the coordinator
on the eleven rows under all options (Eleven), and key generation also on the robust rows (OnAllSets). Fitting, Keying and Running keep Listed rows, but for
FormsOn, and Optional gives single steps under the options. Levels leaves out the robust rows, and ChainsJoined also (H).
*Fixed signers and coverings.* Listing leaves out the helpers of fixed signers. A fixed signer hands its second keys to step and Commit, and no claim says what step does with them. With fixed signers
Tables.AtBuilder covers the circuits at the builder, and no claim covers the layout, its size, step or finish of a batch, or gives FitMade. Second.Enters leads from for_signers to FitParty at a signer, on premises
on both keys that this call does not test. No claim tells second keys from first ones. The digests of the coverings are read from the crate, Seeded does not follow
from FitOn among 25, and no claim fixes the degree f of s₁ after a move. On these eight rows only RowsMet and Signed (seeded keys on the terms of a row with fixed signers) have
a witness, and DealtOn is not derived from a set-up. That the two coverings pass the engine's test, their stored digests and the sizes of
the families (Seeded asks for 2^22 seeds or fewer) are tested, and not proved. The model has one f, no covering and no helpers, so on these
rows Modelled compares single formulas.
*The sealed form and the levers.* A sealed share fixes δ of its keys and not their stored form. The rules on items, the wait and named
signers bind one memory. No claim speaks of copies of a holder, which the sealed form is for, of the budget of section 11, or of what a seal or
a tag hides. DeeperLaws gives the deeper tables the masses of their alias tables and no law, and no claim bounds what the cut at five coins changes.
Under (Y) Cuts bounds the error of e, and no claim bounds that of w*. No claim runs a sealed or levered list to a signature.
*Premises.* Words have 64 bits. AES-256 is an outside call that computes some cipher, and the hashes are the standard ones (Real). A
draw returns if its stream holds enough good strings. Rich asks this for Commit, lists and the coordinator's rounds, and Dense for the
engine. Neither is proved of the hashes, and Dense is false of a random oracle (Statement.Dense gives a count for the sponge). Lists and
counts lie under the stated caps. The rules by name ask that each batch at a holder ends with a new digest, which the code tests
on held batches alone (one Spend of a whole batch, which the coordinator may send, makes its digest unknown, and so do discard, the use of its last item and Commit if the batch names other signers), and the claims on entries that eight bytes find one batch, which Singles gives for the held batches of a holder, and not for open lists or the coordinator. They bind names and not values, so fresh bytes (a holder refuses only a salt that equals its newest one), a party that is never restored, one list for each approval or late approval, the caller's rules of section 10,
the cap on attempts, an authentic list of ML-KEM keys for key generation (its test reads the digest in the terms alone, and no claim says that a set-up of the robust form fails it), and equal terms at holders and coordinator stay duties of the caller. So do those of
section 11, among them one process for each start, the sets that a holder admits, no share under a kid that it holds or has held, and counts of attempts and of key generations that no restore rolls back.
An attempt that a Show or a Respond frees may send a body again.
*The engine.* Batch, Keygen and Chained take the calls on programs, runs and relays as they return, with premises on what they give.
Joined speaks of the states that calls reach from new or start, on any bytes and in key generation with the keys of the first call, and also asks that the call on alignment returns. There the runs and
relays hold states of the machines of Refine.SeedEngine on the plans of the scripts, whose claims give their messages and refusals, the premises on shapes and on
rounds hold, a holder that does not refuse a reply gives each wire that is due, and all calls that change a state return if the streams hold enough good strings. Tables.AtBuilder shows that the gates of the builder compute as Tables.Values asks, on records in the clear in which sums and rows are true. No claim says that the shared values of a run form such a record,
what its kept and opened values are, that they stay to the pass, that its lanes compute as LeverValues asks, that a step after Join is not refused, or that a run passes.
*Honest runs.* Fitting, Keying, Running and Optional speak of holders whose points are sharings and whose kept and opened values are true. These
premises (Ready, Kept, Sound, Clear, True, Steady, AllMade, UnderLifts, TrueLift) are not derived from the engine. Supplies gives the part
Holds of Ready at one position, and Resumes the view of a new list. No invariant carries Ready, or that items are free at both sides,
from one list to the next. Gathers, Supplies, Assembles, Owes with debts and most of these premises have no witness, those of Optional have
one (StepsMet, with cut terms and bits 0), Running and the claims on code share none, and no claim shows that an honest run signs. The script test/frazil-run.sh runs the translated code on
the vectors, from key generation to signatures, and tests the premises on shapes (Batch, Keygen, Second) along these runs, and none on values. On runs of the Rust code under lab, in the bare form, code/frazil/tests/values.rs tests Clear, True, UnderLifts, the squares of TrueLift (not its replies), the sharing of verdict bits and, of Steady, that values stay. The script also plays the runs with late approval, of the sealed form, of the levers and on coverings.
The invariant of an honest list does not read the wait (Unheld), and no claim follows a list from its announcement to a signature.
*Outside* are each build without levers or sealed, whose own branches have no claim, each build with lab, or with whitened or locks of the engine, the calls Keygen::named,
Host::named, Share::points and Builder::lifted with the states that they make, and calls of the public modules off the stated premises, which can panic.
So are the instruction form of clmul (the default build), Keccak on eight lanes, time, wiping, the success of allocation, the types that keep an announcement apart from an approval, and the private fields of shares and of groups, which keep key, t, A and tr as new and decode made them. The features inner
and parts open calls to other crates and change no code that has a claim, and parts adds Keygen::named, Host::named and Share::points. The
compiler, the translators and the models of Rust's library are trusted. -/
namespace Refine.Frazil
variable [X : frazil.Ext]

/-- Profiles, requests, groups, shares and reports, and the coverings and arcs of the rows off all sets. -/
def Stored : Prop := Rows ∧ Options ∧ Numbers ∧ Arcs ∧ Orders ∧ Groups ∧ Shares ∧ Reports ∧ Families ∧ Circles ∧ Unnamed
/-- Pieces and forms, the sources of a batch, and the masks for fixed signers. -/
def Sourced : Prop := Positions ∧ Signed ∧ Weights ∧ Spares ∧ Expands ∧ Moduli ∧ RingWeights ∧ Draws ∧ DrawsSigned ∧ Moves ∧
  MoveMasks ∧ MoveSums ∧ VerdictMasks
/-- The circuits, and the program and the calls of a batch. -/
def Prepared : Prop := Tables.Scripts ∧ Tables.Digits ∧ Tables.Values ∧ Tables.AtBuilder ∧ Tables.Factors ∧ Tables.LeverScripts ∧ Tables.LeverValues ∧ Tables.DeeperLaws ∧ Tables.Signs ∧
  Batch.Layouts ∧ Batch.LayoutsOn ∧ Batch.PlansOn ∧ Batch.OffTable ∧ Batch.Starts ∧ Batch.Steps ∧ Batch.Forms ∧ Batch.Finishes
/-- Key generation. -/
def Generates : Prop := Keygen.Roots ∧ Keygen.Trees ∧ Keygen.Lists ∧ Keygen.Starts ∧ Keygen.Steps ∧ Keygen.Finishes ∧ Keygen.Hosts ∧ Keygen.StartsOn ∧ Keygen.StartsSealed ∧ Keygen.LaterOn
/-- The move of the key to fixed signers, and the first calls of their parties and coordinator. -/
def Moving : Prop := Second.Stores ∧ Second.Serve ∧ Second.Meets ∧ Second.Enters ∧ Second.Starts ∧ Second.Draws ∧ Second.Steps ∧ Second.Finishes ∧ Second.Hosts
/-- A run counts its rounds, and the earlier calls of a batch and of key generation give what the later ones ask. -/
def Linked : Prop := Chained.Counts ∧ Chained.Keeps ∧ Chained.Batches ∧ Chained.Keygens
/-- Commit, and the tables of two rounds. -/
def Committing : Prop := Commits ∧ Sums ∧ Residues ∧ Vectors ∧ Walks ∧ Garbles ∧ Answers ∧ Opens ∧ WalkFinds ∧ SeedsOpen ∧ RowsOpen
/-- Digests, Pick and the steps of a list. -/
def Listing : Prop := Digests ∧ Picks ∧ Signers ∧ Starts ∧ Steps ∧ Keeps ∧ Waits ∧ Unmoved ∧ Rests
/-- The public calls of a holder. -/
def Holders : Prop := Stocks ∧ Holder.Starts ∧ Holder.Joins ∧ Holder.Rounds ∧ Holder.Takes ∧ Holder.Signing ∧ Holder.Showing ∧ Holder.Late
/-- The rules on items. -/
def Rules : Prop := Holder.Rules ∧ Holder.Spends ∧ Holder.Singles ∧ Holder.Final ∧ Holder.Withheld ∧ Holder.Declines ∧ Holder.Bound ∧ Holder.Hedged ∧ Holder.Distinct
/-- The public calls of the coordinator. -/
def Coordinators : Prop := Desk.Entries ∧ Desk.Fields ∧ Desk.Enters ∧ Desk.OffTable ∧ Desk.Batches ∧ Desk.Lists ∧ Desk.Verifies ∧ Desk.Keeps
/-- The premises on shapes and rounds hold, and batches and key generation return on all bytes. -/
def Returning : Prop := Joined.Plans ∧ Joined.KeyPlans ∧ Joined.Accepts ∧ Joined.Flows ∧ Joined.RunsOn ∧ Joined.LeadsOn ∧ Joined.MakesOn ∧
  Joined.Follows ∧ Joined.Wets
/-- The functions of the model. -/
def Modelled : Prop := Levels ∧ Tables.Written ∧ Tables.Laws ∧ Tables.Joined ∧ Scalings ∧ ChainsJoined ∧ PickJoined ∧ ListJoined ∧ WalkJoined ∧
  Batch.Values ∧ Keygen.Digits ∧ Keygen.Compares ∧ Keygen.Decides
/-- The messages of holders and the sums of the coordinator fit one another. -/
def Fitting : Prop := Honest.Forms ∧ Honest.FormsOn ∧ Honest.Moves ∧ Honest.Coins ∧ Honest.Numbers ∧ Honest.Bodies ∧ Honest.Commits ∧
  Honest.Shown ∧ Honest.Walks ∧
  Honest.MadeShared ∧ Honest.LiftsShared ∧ Honest.GiftsShared ∧ Honest.OneNonce ∧ Honest.Places
/-- An honest set-up deals keys, and an honest key generation shares a key that passes its test. -/
def Keying : Prop := Honest.Deals ∧ Honest.Mirrors ∧ Honest.KeyValues ∧ Honest.Passes ∧ Honest.KeyHeld
/-- A holder reads what the coordinator writes. -/
def Reading : Prop := Fit.Requests ∧ Fit.Commitments ∧ Fit.Lists ∧ Fit.Entries ∧ Fit.Answers ∧ Fit.Ends ∧ Fit.Owes ∧ Fit.Settles
/-- Commit, the items of one position, and a list that runs to a pass or to its end, each on its own premises. -/
def Running : Prop := Honest.Gathers ∧ Honest.Supplies ∧ Honest.Resumes ∧ Honest.Begins ∧ Honest.Unheld ∧ Honest.Rounds ∧ Honest.Assembles
/-- Single steps of honest holders under the sealed form and the levers. -/
def Optional : Prop := Honest.Tags ∧ Honest.Opens ∧ Honest.Cuts ∧ Honest.Levered
omit X in
/-- Under the eleven bare rows, states that meet the premises on holders, lists, the coordinator, signers, batches (in each form on one row whose check folds
and one whose check does not) and key generation (on one row in one form) exist. RowsMet,
OptionsMet, StepsMet and Entered also take other rows or options, and on Served rows the draws end on rich streams. A first Step is reached only where Pick passes on the commitment 0, and the scene of RunMet has s₁ = 0 and the bit 1 alone.
A batch and a key generation are entered, and no state after the reply to Join is shown. -/
def CanHold : Prop := RealMet ∧ RowsMet ∧ Honest.OptionsMet ∧ Honest.StepsMet ∧ Ends ∧ Holder.Met ∧ Holder.Waited ∧ Holder.HeldBack ∧ (∀ [frazil.Ext], Holder.Through) ∧ (∀ [frazil.Ext], StepMet) ∧ (∀ [frazil.Ext], Desk.Met) ∧ Honest.RunMet ∧
  (SeedEngine.Words64 → ∀ [frazil.Ext], ∀ p, Listed p → ∃ g all S s d o, Honest.Team g all S s d o ∧ g.profile = p) ∧
  ∀ [frazil.Ext], Batch.Met ∧ Keygen.Met ∧ Joined.Entered

def Claim : Prop := CanHold ∧ ∀ [frazil.Ext],
  Stored ∧ Sourced ∧ Prepared ∧ Generates ∧ Moving ∧ Linked ∧ Committing ∧ Listing ∧ Holders ∧ Rules ∧ Coordinators ∧ Returning ∧ Fitting ∧ Keying ∧ Reading ∧ Running ∧ Optional ∧ Modelled

end Refine.Frazil
