import Refine.SeedEngine.Statement.Build
import Refine.SeedEngine.Statement.LinkRun
/-! # The drawn wires of the builder's plans read each piece of a stream once, over the right sets

These claims read no code. They say where drawn wires lie in their streams and which sets draw them. A second form reads the pieces of
its first form again. They do not say that a mask hides a value, or that the residues ν of the link take all sets without their owner. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The block of 16 bytes at which a region ends. -/
def endOf (G : Region) : ℕ := G.start.val + blocksOf G.unit G.len.val
/-- Region r reads the pieces of the earlier region i of slot 0, over all sets, in another slot. -/
def CopyOf (P : Plan) (r i : ℕ) : Prop :=
  let G := region P r
  let H := region P i
  i < r ∧ H.copy = none ∧ H.slot.val = 0 ∧ G.slot.val ≠ 0 ∧ G.family = .All ∧ H.family = .All ∧ G.stream = H.stream ∧ G.unit = H.unit ∧
    G.start = H.start ∧ G.len = H.len
/-- Wire w is drawn from a region of the stream u that is no copy, over the sets U with S U. -/
def DrawnOver (P : Plan) (w : ℕ) (u : Use) (S : ℕ → Prop) : Prop := w < P.nodes.val.length ∧ ∃ r a, (node P w).op = .Drawn r a ∧
  r.val < P.regions.val.length ∧ (region P r.val).stream = u ∧ (region P r.val).copy = none ∧ ∀ U, InFamily (region P r.val).family U ↔ S U
/-- The sets that draw the mask of a place: those without the sender at an input, and else all. -/
def Masking (s : Step) (U : ℕ) : Prop := ∀ j, s.kind = .Input j → ¬ U.testBit j.val
/-- Where wires lie in their streams, and which sets draw masks, blinds and coins. -/
structure Apart (P : Plan) : Prop where
  /-- Regions of one stream that are no copies follow each other. -/
  regions : ∀ r r', r < r' → r' < P.regions.val.length → (region P r).stream = (region P r').stream → (region P r).copy = none →
    (region P r').copy = none → endOf (region P r) ≤ (region P r').start.val
  /-- A copy covers the blocks of its original, and two copies of one region lie in two slots. -/
  copies : ∀ r < P.regions.val.length, ∀ i ∈ (region P r).copy, CopyOf P r i.val ∧
    ∀ r' < r, (region P r').copy = some i → (region P r').slot ≠ (region P r).slot
  /-- Drawn wires lie inside their region and follow each other there. -/
  wires : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → r.val < P.regions.val.length ∧
    a.val + pieces (node P w) ≤ (region P r.val).len.val ∧
    ∀ w' < P.nodes.val.length, w < w' → ∀ a', (node P w').op = .Drawn r a' → a.val + pieces (node P w) ≤ a'.val
  /-- A mask is drawn, or at a kept place it is the low bit of a wire that all sets draw as a whole number. -/
  masks : ∀ s ∈ P.steps.val, ∀ a ∈ s.mask, DrawnOver P a.val .Mask (Masking s) ∨ s.kind = .Kept ∧ ∃ b r i k, (node P a.val).op = .Low b ∧
    (node P b.val).op = .Drawn r i ∧ (region P r.val).unit = .Number k ∧ (region P r.val).family = .All
  last : ∀ f ∈ P.folds.val, ∀ a ∈ f.last, DrawnOver P a.1.val .Mask fun _ => True
  /-- The first blinds take all sets, and the further ones start copies of their region. -/
  blinds : ∀ f ∈ P.folds.val, DrawnOver P f.blinds.val .Blind (fun _ => True) ∧ ∃ i, (node P f.blinds.val).op = .Drawn i 0#usize ∧
    ∀ w ∈ f.further.val, ∃ r, (node P w.val).op = .Drawn r 0#usize ∧ (region P r.val).copy = some i
  /-- Each coin of the link opens a source over all sets. -/
  coins : P.link.isSome → ∀ i < 2, ∃ f ∈ (step P (coinPlace P i)).form, f.products.val = [] ∧
    ∃ a ∈ f.linear, DrawnOver P a.val .Source fun _ => True

/-- **Each plan that finish gives on a program of Build.Built keeps these rules.** -/
def Build.LaidApart : Prop := ∀ c n, Build.Built c n → ∀ P ∈ Build.finish c, Apart P
/-- **The blinds of a ring hold one value in all slots**, in a run on fields up to the messages of Verdict on a table that shares all wires. This
is the premise on blinds of HonestBatch. -/
def OneBlind : Prop := ∀ aes P k (T : Table) c z x' m, RunOk P → Placed P → Apart P → T.Wired P →
  Before aes P k T (rounds P + 1) c z x' m → (∀ j ∈ allTargets P, T.Covers j ((z j).withBlinds aes (k j)).mem) →
  ∀ f ∈ P.folds.val, ∀ w ∈ f.further.val, T.values w.val = T.values f.blinds.val
/-- **An honest batch on a plan that finish gives on a program of Build.Built passes if the claims and ties of its callers hold.** This is HonestBatch with no
premise on the rules of the plan or on blinds. The run is on fields, as Before says, so the premise on ties asks nothing for m = 1.
Witness/OnBits.lean has a plan on fields that finish gives, and no witness shows a run on such a plan. -/
def BuiltPasses : Prop := ∀ b n, Build.Built b n → ∀ P ∈ Build.finish b, ∀ aes k (T : Table) c z x' m, T.Wired P →
  Before aes P k T (rounds P + 1) c z x' m → (∀ j ∈ allTargets P, T.Covers j ((z j).withBlinds aes (k j)).mem) → ClaimsHold P T.mem →
  (P.link.isSome → ∃ y, HoldAll P z y ∧ (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ ∀ m ≤ 1, TiesHold P y T.mem m) →
  ∃ reply : ℕ → Common.Bytes, (coordinate P c ((allTargets P).map m)).1 = .ok ((allTargets P).map reply) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok c.g

end Refine.SeedEngine.Batch
