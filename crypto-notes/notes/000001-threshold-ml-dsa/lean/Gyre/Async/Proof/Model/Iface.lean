import Gyre.Async.Statement.Model.Knowledge
/-! # Facts that several proofs share

The claims of the asynchronous protocol rest on each other. Each proof may take another claim as a hypothesis in the
form of its own theorem, `c.Always Q` or `c.AlwaysNoLuck Q`, and a later module combines the theorems. This module
names nine more facts, each a property of states. `UsedPrescribed`, `GivesTrue` and `SharesDecoded` rest on `NoLuck`.
The other six hold in every reachable state with every flag off. -/

namespace Gyre.Async

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (σ : State P A)

/-- Rule D12 makes a DEAL valid when T or more of its dealings count. Each step that an honest process ran read DEALs that
each count at least `s.t` dealings. The step belongs to the session's plan and runs on the values it read. It is
either a first run on DEAL 1 alone, or a second run of a Multiply step on the DEALs that box M reads. -/
def UsedCounted : Prop :=
  ∀ s st run pub, σ.Had (.used s st run pub) →
    (∀ (b : ℕ) (D : Stmts P A), pub.deals[b]? = some D → s.t ≤ (counted F s (b + 1) D).length) ∧
    c.hasStep F s pub st = true ∧ c.runsOn F s pub st = true ∧
    ((run = 1 ∧ pub.deals.length = 1) ∨
      (run = 2 ∧ c.modeOn F s pub st = .mul ∧ c.readsM s (c.shapes F s pub.deals) = true))

/-- Rule D12 makes a DEAL valid when T or more of its dealings count. An honest process echoed every DEAL that an honest
process holds, and that DEAL counts at least `s.t` dealings. -/
def HeldCounts : Prop :=
  ∀ s b D, σ.Had (.held (.deal s b D)) → σ.Had (.echoed (.deal s b D)) ∧ s.t ≤ (counted F s b D).length

/-- Rule S2 requires a FIX to hold acknowledgements from at least `n' - a'` positions of the target. A FIX that an honest
process holds names distinct positions of the target, at least `s.n' - s.a'` of them. The statement covers neither the
session's kind nor the signatures. `Ctx.fixOk` tests those, and the proofs on outputs read them. -/
def FixCounted : Prop :=
  ∀ s acks, σ.Had (.held (.fix s acks)) → positionSet s.n' (acks.map (·.1)) = true ∧ s.n' - s.a' ≤ acks.length

/-- Rule S1 says that a process that decodes its share with binary openings encrypts it. An honest acknowledgement carries
the share that a process of its signer decoded. `encryptShare` encrypts it under the pad of the signer's position in
the target and the fresh bytes `r`. The statement does not say that the openings are binary. -/
def AcksEncrypted : Prop :=
  ∀ p s r z, σ.SignedBy p (.ack s r z) → ∃ x ∈ σ.procs, x.party = p ∧ ∃ j v, positionIn s.hd.target p = some j ∧
    .decoded s v ∈ x.mem ∧ z = c.encryptShare p s j r v

/-- Rule K2 says that a pad reads the keys under a counted header. For a process that joined at position `j`, two kinds of
key equal `c.boundKey` under their header and have value `hashedKey` at index 0. These are a good key from another
position and a dealer's own key for another member. A keyed record carries `hashedKey s H j`. -/
def KeysBound : Prop :=
  ∀ x ∈ σ.procs, ∀ s j sh, .joined s j sh ∈ x.mem →
    (∀ i H key item, .good s i H key item ∈ x.mem → i ≠ j →
      key = c.boundKey s H j ∧ key.headD 0 = hashedKey s H j) ∧
    (∀ keys H, .dealt s keys H ∈ x.mem → ∀ l ∈ s.members, l ≠ j →
      keyOf keys l = c.boundKey s H l ∧ (keyOf keys l).headD 0 = hashedKey s H l) ∧
    ∀ i H k, .keyed s i H k ∈ x.mem → k = hashedKey s H j

/-- Under rules D5 and R8, call 0 of dealing b hashes the hashes of DEAL 1 to b - 1, meaning the held DEALs. A process has
points under a header only if the header's `prev` names the shapes of DEALs that the process holds, numbered from 1. -/
def PointsOnHeld : Prop :=
  ∀ x ∈ σ.procs, ∀ s i H xs, .pts s i H xs ∈ x.mem → ∃ ds : List (Stmts P A),
    (∀ (b : ℕ) (D : Stmts P A), ds[b]? = some D → .held (.deal s (b + 1) D) ∈ x.mem) ∧ H.prev = c.shapes F s ds

/-- Rule R8 says that each run of a step follows what the process read, with true values taken. For each run of a step
that an honest process started, a first run satisfies `Prescribed` and a second run satisfies `PrescribedM`. This fact
rests on `NoLuck`. -/
def UsedPrescribed : Prop :=
  ∀ s st run pub, σ.Had (.used s st run pub) →
    (run = 1 ∧ c.Prescribed F σ s st pub) ∨ (run = 2 ∧ c.PrescribedM F σ s st pub)

/-- Rule O3 says that each member sends party j its points. Each give of an honest process on the network goes to the
party at the named position `j` of the target. It holds the sender's true points at the sender's position `i`, under a
prescribed give step. This is the part of `PointsTrue` on gives. -/
def GivesTrue : Prop :=
  ∀ y ∈ σ.net, ∀ s j v, y.x.2 = .give s j v → s.party' j = some y.x.1 ∧ ∃ i pub, s.party i = some y.p ∧
    c.Prescribed F σ s .give pub ∧ v = c.giveVals F s pub j (c.truePt s i)

/-- Rule O3 says that a process of j decodes among the session's members, with the `f` of the session's committee. What an
honest process decodes is its true share with its openings. These are the give values at point 0 for its position `j`
in the target, under a prescribed give step. This is the part of `DecodedTrue` on gives. -/
def SharesDecoded : Prop :=
  ∀ x ∈ σ.procs, ∀ s v, .decoded s v ∈ x.mem → ∃ j pub, s.party' j = some x.party ∧
    c.Prescribed F σ s .give pub ∧ v = c.giveVals F s pub j (c.truePt s 0)

end Ctx

end Gyre.Async
