import Refine.LargeEngine.Statement.Model
import Refine.LargeEngine.Statement.Witnessed
import Refine.LargeEngine.Statement.Apart
import Refine.LargeEngine.Statement.Honest
import Refine.LargeEngine.Statement.Supplies
import Refine.LargeEngine.Statement.Checked
import Refine.LargeEngine.Statement.Folded
import Refine.LargeEngine.Statement.Run
import Refine.LargeEngine.Statement.Reached
/-! # The crate large-engine computes its specification

The namespace large_engine holds the translation of the crate in six parts, over those of mldsa, clmul and seed-engine. The files of this folder
write specs/large-engine.md as functions on integers, bytes, strings of bits and the rings of Refine.SeedEngine. Claims on code say that calls
return and give the values of these functions: the reply, the refusal and the new state. The other claims speak of the specification alone. Read
Rings, Readings, Base, Plan, Program, Keys, Macs, List, Setup, Frames, Supply, Wedge, Dealing, Places, Ring, Rows, Side, Check, Run, Relay and
Model in this order, and then the other files, which hold claims on the specification and witnesses.

*No game is claimed.* No claim says that anything is hidden, that the check catches a false value or that an honest batch passes. Each claim on
code speaks of one end, and only the claims that say so join two ends. The laws of ML-KEM fix two lengths, so a KEM that sends its secret in the
clear, or whose ends never agree, meets them. The model LargeTables plays on any rings, layouts and dealings, with ideal keys, streams and
digests, and no theorem carries its bound to the code. Modelled joins the rings of points modulo 2, 2^17, 2^64 and q, their slots, trace, lanes
and weights to the model, and nothing else.
*Against the text.* Only reading ties these functions to the text of specs/large-engine.md, so no theorem sees a slip that code and functions share. The code computes
modulo 2^32, 2^64 and 2^128 where the text reads 17 or 104 digits, and the functions follow it, so points fit their polynomials in these digits
alone, to which a pass cuts them. Where the text is silent, as on kinds of refusals, relays and the merge, the functions follow the code. The tables in, out and that of the
polynomial of x are read from the crate.
*Premises.* Words have 64 bits. ML-KEM-1024 is an outside call that computes some functions, and the hashes are the standard ones. A draw of
residues returns if its stream holds enough strings under q, which is not proved of the hashes, and no claim covers a call whose stream runs dry.
Plans keep the rules of shape (Formed) that the builder gives on valid terms, with a weighed sum of all counts under 2^34. These rules keep neither
the words of two places apart nor the source of a lift from the open vectors, which Apart says of the plans of the builder alone, and no claim says that the digest of a plan fixes the plan.
Keys are in shape, and keys with the digest that a run has kept have its terms and number, which fails only if two strings have one digest.
Lengths lie under the stated caps. The witnesses on code play one holder on replies made from its own state, and on residues they know the stream of zeros
alone. No run of a party is shown to pass a level, since a coin must miss the nodes, and none uses residues. The duties of sections 3 and 9,
among them fresh bytes (calls test only that they are not all zero), wires of the own program, salts that serve once and a party that is never restored, stay with the caller.
*Outside* are the default build on x86-64, which takes the instruction form of clmul for products in K, each build with the feature lab, calls of
the crate off the stated premises, which can panic, time, wiping, the depth of the stack and the success of allocation. The compiler, the
translators and the models of Rust's library are trusted. -/
namespace Refine.LargeEngine

/-- Rings, planes, matrices, terms, points and texts. -/
def Based : Prop := Numbers ∧ Lawful ∧ Faithful ∧ OnPlanes ∧ OnMatrices ∧ OnTerms ∧ OnPoints ∧ OnHuge ∧ OnTexts ∧ Copies
/-- The rings of the specification. -/
def Ringed : Prop := Pointed ∧ Laned ∧ Traced ∧ CheckRings ∧ Splits ∧ Rooted
/-- The builder of programs. -/
def Building : Prop := Build.Calls ∧ Build.Refusals ∧ Build.Keeps ∧ Build.Closes ∧ Build.Apart ∧ Build.Layouts ∧ Build.Reading
/-- Keys, requests, MACs, pads and lists. -/
def Keyed : Prop := Grouped ∧ Stored ∧ Kept ∧ Derives ∧ Requests ∧ OnMacs ∧ OnPads ∧ OnLists
/-- The two set-ups. -/
def SetUp : Prop := Paired ∧ Joined3
/-- Both ends fit, in the specification. -/
def Fitting : Prop := MacsPass ∧ ListPasses ∧ PadsCancel ∧ PairsAgree ∧ GroupsAgree ∧ JointMatched
/-- Deal, slices and places. -/
def Supplying : Prop := OnFrames ∧ OnSupply ∧ OnDeal ∧ OnPlaces
/-- The check at a party. -/
def Checking : Prop := CheckLawful ∧ OnRings ∧ OnSide ∧ OnCheck ∧ Folds ∧ OneLeft
/-- A batch at a party and at the coordinator. -/
def Running : Prop := Starts ∧ Steps ∧ Outputs ∧ Owned ∧ Padded ∧ Relays ∧ Agree
/-- The premises can be met. -/
def CanHold : Prop := TermsMet ∧ TermsExist ∧ KeysCanHold ∧ SetUpsMet ∧ ListMet ∧ SupplyMet ∧ CanCheck ∧ RunCanHold
/-- All claims. -/
def Claim : Prop := Based ∧ Ringed ∧ Modelled ∧ Building ∧ Keyed ∧ SetUp ∧ Fitting ∧ Supplying ∧ Checking ∧ Running ∧ CanHold

end Refine.LargeEngine
