import Refine.SeedEngine.Statement.Online
/-! # No reply makes a party in a run read what is not there

The states that a party reaches from the start of a run, on any replies and keys, while its caller keeps its duties. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- No Verdict up to round r erases wire w. -/
def Lives (P : Plan) (w r : ℕ) : Prop := ∀ c ∈ P.checks.val, c.wires.1.val ≤ w → w < c.wires.2.val → r < c.verdict.val
/-- Wire w is given, shown or formed, and no wire of a check. -/
def Stays (P : Plan) (w : ℕ) : Prop :=
  w < P.nodes.val.length ∧ ((node P w).op = .Given ∨ (node P w).op = .Shown ∨ Local (node P w).op) ∧ ∀ r, Lives P w r
/-- Wire w is drawn as a mask. -/
def IsMask (P : Plan) (w : ℕ) : Prop := w < P.nodes.val.length ∧ ∃ G a, (node P w).op = .Drawn G a ∧ (region P G.val).stream = .RunMask
/-- All wires that a line reads. -/
def rowWires (L : Line) : List ℕ :=
  reads L.form ++ nats (L.wire.toList ++ L.parts.val ++ L.dot.toList.flatMap fun d => [d.left.wire, d.right.wire])
/-- The order within one ring of the check c: what its rows read stands before its weights, and its levels and Open come before Verdict. -/
structure InTime (P : Plan) (c : runs.Checked) (f : Folds) : Prop where
  weighed : 1 ≤ f.weighed.val ∧ f.weighed.val + f.blocks.val.length < c.verdict.val
  rows : ∀ i ∈ Check.order f, (∀ w ∈ rowWires (line P i), Stays P w ∧ (node P w).ready.val ≤ f.weighed.val) ∧
    ∀ u ∈ (line P i).public, ∃ s ∈ P.steps.val, s.kind = .Open ∧ s.public = some u ∧ s.round.val ≤ f.weighed.val
  last : ∀ a ∈ f.last, IsMask P a.1.val ∧ Lives P a.1.val f.weighed.val ∧ (∀ s ∈ P.steps.val, s.mask ≠ some a.1) ∧
    (step P a.2.val).round.val < c.verdict.val
  blinds : ∀ w ∈ f.blinds :: f.further.val, ∃ G a, (node P w.val).op = .Drawn G a ∧
    Among P .RunBlind c.«name».val c.regions.1.val c.regions.2.val G.val
/-- The rules on the order of wires, places and checks that grow keeps. A region ends with its last wire, so no later plan adds one.
The rule on senders (Full.Admitted), and that a check starts after the last Verdict, are not among them. -/
structure FlowRun (P : Plan) : Prop where
  filled : ∀ r < P.regions.val.length, ∃ w < P.nodes.val.length, ∃ G a, (node P w).op = .Drawn G a ∧ G.val = r ∧
    a.val + pieces (node P w) = (region P r).len.val
  shown : ∀ w < P.nodes.val.length, (node P w).op = .Shown → ∃ s ∈ P.steps.val, s.out.map (·.val) = some w
  masks : ∀ p < P.steps.val.length, (step P p).also.val = [] ∧ ∀ a ∈ (step P p).mask, IsMask P a.val ∧ Lives P a.val (step P p).round.val ∧
    ∀ p' < P.steps.val.length, (step P p').mask = some a → p' = p
  forms : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, f.star = none ∧ ∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Stays P w
  checks : P.checks.val.length < 2 ^ 30 ∧ (P.checks.val.map (·.verdict)).Nodup ∧
    ∀ c ∈ P.checks.val, c.folds.val ≠ [] ∧ ∀ f ∈ c.folds.val, InTime P c f

namespace Online
/-- One call of the caller that gives values, within its duties. -/
inductive Gift (x : Online) : Online → Prop
  | give w ring c d v : x.MayGive w ring c → IsVec (deg x.plan) (deg x.plan) ring c d v → v.There →
      (∀ h l, v = .two h l → h = heldBits x.plan w) → Gift x (x.give w v)
  | «show» p c d v : x.MayShow p c → IsVec (deg x.plan) 1 .Bit c d v → v.There → Gift x (x.show p v)
  | picks p (l : alloc.vec.Vec U32) : x.MayPick p l.val.length → Gift x (x.show p (.lanes (nats l.val)))
/-- The states that a party reaches. -/
inductive Reached (aes : Cipher) : Online → Prop
  | start k (id : Array U8 64#usize) (names : Slice (Array U8 64#usize)) P x : Either k → Running P → FlowRun P →
      start aes k (bytes id.val) (names.val.map (bytes ·.val)) P = .ok x → Reached aes x
  | grow x k P : Reached aes x → Either k → Running P → FlowRun P → Reached aes (x.grow aes k P).2
  | take x k (reply : Slice U8) a : Reached aes x → Either k → x.take k (bytes reply.val) = .ok a → Reached aes a.2
  | send x k a : Reached aes x → Either k → x.send aes k = .ok a → Reached aes a.2
  | settle x : Reached aes x → Reached aes x.settle.2
  | stop x : Reached aes x → Reached aes x.stop
  | gift x x' : Reached aes x → Gift x x' → Reached aes x'
end Online

/-- **No panic in a run.** In a state that is reached, take on any bytes and send find all that they read. So by RunsRounds they
return, if the streams hold enough good strings (for pads of rounds and covers within a cap of 2^56 bytes). -/
def SafeRuns : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ x, Online.Reached aes x →
  Running x.plan ∧ Settled x ∧ (∃ r, Drives r x) ∧
  ∀ k, Either k → x.send aes k ≠ .error .missing ∧ ∀ reply : Slice U8, x.take k (bytes reply.val) ≠ .error .missing

end Refine.SeedEngine.Batch
