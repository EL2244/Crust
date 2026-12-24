import Refine.SeedEngine.Statement.Apart
import Refine.SeedEngine.Statement.Getters
import Refine.SeedEngine.Statement.CheckOn
import Refine.SeedEngine.Statement.CheckSlots
import Refine.SeedEngine.Statement.CheckWide
import Refine.SeedEngine.Statement.Guarded
import Refine.SeedEngine.Statement.HonestAll
import Refine.SeedEngine.Statement.HonestSealed
import Refine.SeedEngine.Statement.PadsWide
import Refine.SeedEngine.Statement.Levels
import Refine.SeedEngine.Statement.LevelsModel
import Refine.SeedEngine.Statement.LinkJoined
import Refine.SeedEngine.Statement.LinkModel
import Refine.SeedEngine.Statement.OnBuilt
import Refine.SeedEngine.Statement.PartCalls
import Refine.SeedEngine.Statement.Program
import Refine.SeedEngine.Statement.Reaches
import Refine.SeedEngine.Statement.Relay
import Refine.SeedEngine.Statement.Safe
import Refine.SeedEngine.Statement.Serving
import Refine.SeedEngine.Statement.Spreads
import Refine.SeedEngine.Statement.Unsealing
import Refine.SeedEngine.Statement.UnseenRelay
/-! # The claims on batches, for plain plans

Plain plans are not firm and may have guards. They hold bits, residues modulo q, P, p and the large prime, values modulo 2^n and elements of their six check rings, with dots,
picks and parts, on all sets of holders, with no parts of replies and no claims by slot (Plan.lean). The groups Spreading and Spreads go
beyond them. The claims on honest batches cover the simple plans on fields, with no seal or with guards and sealed keys. The builder in this file leaves out p, dots,
picks, parts and runs. A party in a run and the builder of sections 10 and 11 follow in Later.lean. -/
namespace Refine.SeedEngine.Batch

/-- Sizes, byte forms of vectors, local operations, terms and parts. -/
def Pieces : Prop := Getters ∧ Sizes ∧ Ties ∧ Draws ∧ Decodes ∧ Exact ∧ Forms ∧ Weighs ∧ Weighed ∧ WeighedWide ∧ WeighedLarge ∧
  WeighedParts ∧ Lists ∧ Blinds ∧ PadsParts ∧ PutsParts ∧ Covers ∧ Cuts ∧ Helps ∧ LastReads ∧ SealSizes
/-- Sources, masks and blinds from seeds. -/
def Sources : Prop := KeysServe ∧ ServesKeys ∧ OnlyServed ∧ DrawsAll ∧ DrawsAmong ∧ DrawsOutside ∧ Pointed ∧ PointedOn
/-- Bundles and their covers. -/
def Bundles : Prop := SlotsJoined ∧ SlotsShort ∧ CoversJoined ∧ CoversJoinedOn ∧ SendsBundles ∧ Opens
/-- The coordinator, also with parts of replies and with seals. -/
def Relaying : Prop := Relays ∧ OneChain ∧ SizesParts ∧ RelaysParts ∧ OneChainParts ∧ PartedMet ∧ Unseals ∧ SealedMet
/-- The check, and its calls on plans that fold on slots. -/
def Checks : Prop := Check.Checked ∧ Check.Wide.RingChecked ∧ Check.Layouts ∧ Check.Weighs ∧ Check.Ends ∧ Check.CheckedOn ∧ Check.Slots.Spread ∧
  Check.Slots.Weighs ∧ Check.Slots.Met
/-- The link. -/
def Links : Prop := LinkStarts ∧ LinkWeighs ∧ LinkSums ∧ LinkSlack ∧ LinkProves ∧ LinkRows ∧ LinkGaps ∧ LinkModel ∧ LinkHonest
/-- A target in a batch. -/
def Targets : Prop := Joins ∧ TakesReplies ∧ ChainsEntries ∧ SendsMessages ∧ Finishes ∧ TakesGifts ∧ Tells ∧ Safe
/-- A target on plans with parts, with claims by slot and on coverings: the new calls, and the machine that makes them. -/
def Spreading : Prop := TakesParts ∧ OnSlots.ReadsParts ∧ Slots.AddsAt ∧ Slots.HandsIn ∧ Slots.Blinds ∧ Slots.OnClaims ∧ Slots.Divides ∧ Slots.Met ∧
  OnSlots.Pairs ∧ OnSlots.Widens ∧ OnSlots.Built ∧ OnSlots.Steps ∧ OnSlots.Stops ∧ OnSlots.Serves ∧ OnSlots.Safe ∧ OnSlots.Met
/-- The builder of plans. -/
def Builds : Prop := Build.Calls ∧ Build.Grows ∧ Build.Closes ∧ Build.Apart ∧ Build.Guards ∧ Build.Packs
/-- The builder on a covering, with parts of replies and with checks that fold on slots. -/
def Spreads : Prop := Spread.Calls ∧ Spread.Finishes ∧ Spread.Agrees ∧ Spread.Rules ∧ FitsSlots ∧ Spread.Met
/-- Honest steps, and Verdict of a run that went through all rounds, on the specification. Runs are on fields. On the other rings single
steps alone are shown, which do not chain into a batch and have no witness. -/
def Passing : Prop := HonestSteps ∧ HonestChecks ∧ HonestLinks ∧ HonestRuns ∧ HonestWide ∧ PadsWide ∧ Check.ChecksWide
/-- Where the plans of the builder draw their wires, and over which sets. -/
def KeptApart : Prop := Build.LaidApart ∧ OneBlind ∧ BuiltPasses
/-- Honest messages and the end of an honest batch, in the code. -/
def Reaching : Prop := SendPrepared ∧ SendReaches ∧ CodePasses
/-- The tests of Join and Verdict pass on one reply at most, on the specification. -/
def Refusing : Prop := JoinRefuses ∧ FinishRefuses
/-- finish accepts a program that folds, with a star modulo 2^17, a row modulo P and a place under the low bit of a source, one with a star modulo the
large prime, and one on two slots with a given wire, an open place and a row with a product modulo this prime. outside accepts sources over K, F and P. -/
def WideCanHold : Prop := (∃ c n, Build.Built c n ∧ (Build.finish c).isSome ∧ c.plan.parties.folds ∧
    (∃ L ∈ c.plan.lines.val, L.ring = zRing 17 ∧ L.form.star.isSome) ∧ (∃ L ∈ c.plan.lines.val, L.ring = .P) ∧
    ∃ s ∈ c.plan.steps.val, ∃ a ∈ s.mask, ∃ w, (node c.plan a.val).op = .Low w) ∧
  (∃ c n, Build.Built c n ∧ (Build.finish c).isSome ∧ c.plan.parties.folds ∧ ∃ L ∈ c.plan.lines.val, L.ring = .Large ∧ L.form.star.isSome) ∧
  (∃ c n, Build.Built c n ∧ (Build.finish c).isSome ∧ c.plan.terms.slots.val = 2 ∧ (∃ x ∈ c.plan.nodes.val, x.ring = .Large ∧ x.op = .Given) ∧
    (∃ s ∈ c.plan.steps.val, s.ring = .Large ∧ s.kind = .Open) ∧ ∃ L ∈ c.plan.lines.val, L.ring = .Large ∧ L.form.products.val ≠ []) ∧
  ∃ c n, Build.Built c n ∧ (Build.outside c).isSome ∧ c.plan.nodes.val.map (·.ring) = [.K, .F, .P]
/-- The premises can be met: outside calls that keep their laws, a whole honest run, programs that finish accepts, and a state after Join. -/
def BatchCanHold : Prop := BatchMet ∧ WideCanHold ∧ ∀ aes, (∃ X : seed_engine.Ext, Aes X aes ∧ Aligns X) ∧
  ∃ x, Reached aes x ∧ x.stage = .Ready ∧ x.plan.link.isSome

/-- All claims on batches. -/
def Claim : Prop := Pieces ∧ Sources ∧ Bundles ∧ Relaying ∧ Checks ∧ Links ∧ Targets ∧ Spreading ∧ Builds ∧ Spreads ∧ Passing ∧ KeptApart ∧ Reaching ∧
  Refusing ∧ BatchCanHold ∧ HonestSealed ∧ SealedRunMet

end Refine.SeedEngine.Batch
