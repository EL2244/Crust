import Gyre.Async.Statement.Model.Step
/-! # True values, tests that pass by luck, and what the adversary knows

A header commits to each member's key and points, since root_l binds a key and an item. The true points of a header
lie on the polynomial through the first f + 1 members whose tests pass.

`NoLuck` renders the stop of the specification at a false dealing, leaf, sum, vector or share that passes its tests.
It has four parts:
- a counted header of box D, with its leaves and totals;
- the sums under a digest of box K;
- a check with its proof in a proved step of box K;
- a vector of box M.

Each part needs a call of H whose challenges favour a false value. The term q_H eps of the bound pays for these calls,
and the Luck modules of Gyre.Async.Proof.Model and Gyre.Async.Proof.Keys count them. For box D the count
runs over the sets of f + 1 members among the lowest f + 1 + m − t outside C.

`Knows` is a closure on named values. Where a run departs from the prescribed shape, it grants all points of the
session. It reads no value from the following sources:
- a prescribed opening;
- a part, sum, check, vector, proof or end of boxes K, M and P;
- the proof or polynomial Σ of an honest dealer;
- a slice or total of an item;
- a commitment or an encrypted share.

The specification argues that these hide the rest, and the hiding modules of Gyre.Async.Proof.Model prove part of that
algebra. The claims read the closure with every flag off, so an honest frame that opens more under a flag is off form.

Hashes are ideal: a digest holds the fields that it hashes, and the closure reads none of them. The stops at a
collision or late preimage of H and at a query that holds an honest secret cover them. Atoms are symbolic, so two
sessions or dealings have distinct atoms even if two actions name equal keys. Each process encrypts once per sid (rule
S1), so no pad repeats. An endorsement holds only opened values and acknowledgement bytes (rule S4), so the closure
takes nothing from it. -/

namespace Gyre.Async

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace State
variable (σ : State P A)
/-- Honest points of session `s` could read two values of one name, or use one mask twice. This happens when two steps
read different DEAL, MSG or FIX values, acknowledgements or taken values, or when two steps of one attempt serve two
indices (rule R7). It also happens when one prover, step and run has two proofs (rule P4), or when first-run proofs
name two digests (rule K8). -/
def TwoReads (s : Sid P A) : Prop :=
  (∃ st st' run run' pub pub', σ.Had (.used s st run pub) ∧ σ.Had (.used s st' run' pub') ∧
    ((∃ (b : ℕ) (D D' : Stmts P A), pub.deals[b]? = some D ∧ pub'.deals[b]? = some D' ∧ D ≠ D') ∨
      (∃ (i : ℕ) (m m' : ℕ), pub.msgs[i]? = some m ∧ pub'.msgs[i]? = some m' ∧ m ≠ m') ∨
      (∃ r ∈ st.attemptNo, st'.attemptNo = some r ∧ pub.msgs.length ≠ pub'.msgs.length) ∨
      (∃ a ∈ pub.acks, ∃ a' ∈ pub'.acks, a ≠ a') ∨
      ∃ u xs xs', (u, xs) ∈ pub.vals ∧ (u, xs') ∈ pub'.vals ∧ xs ≠ xs')) ∨
  (∃ st run j pf pf', (σ.Had (.proved s st run j pf) ∨ σ.Had (.endsOn s st run j pf)) ∧
    (σ.Had (.proved s st run j pf') ∨ σ.Had (.endsOn s st run j pf')) ∧ pf ≠ pf') ∨
  ∃ st j j' pf pf', σ.Had (.proved s st 1 j pf) ∧ σ.Had (.proved s st 1 j' pf') ∧ pf.dg ≠ pf'.dg
/-- Rule R8: honest processes hold each decision that the step reads, with the contents that `pub` names. The step reads
each DEAL of `pub`. A step that needs MSG reads at least one MSG and holds MSG 1 up to the last of `pub.msgs`; any
other step reads no MSG. A step that needs FIX holds FIX with the acknowledgements of `pub`; any other step reads
none. -/
def PubHeld (s : Sid P A) (st : Step) (pub : Pub P A) : Prop :=
  (∀ (b : ℕ) (D : Stmts P A), pub.deals[b]? = some D → σ.Had (.held (.deal s (b + 1) D))) ∧
  (if st.needs = some .msg then
    pub.msgs ≠ [] ∧ ∀ (i m : ℕ), pub.msgs[i]? = some m → σ.Had (.held (.msg s (i + 1) m)) else pub.msgs = []) ∧
  (if st.needs = some .fix then ∃ acks, pub.acks = some acks ∧ σ.Had (.held (.fix s acks)) else pub.acks = none)
end State

/-- The named values of a blank output: s1, s2, the 12 values ω, and t = A s1 + s2 of step 4. s1 fills chunk 0. s2 has 6
ring elements and a chunk holds 5, so s2 spans both other chunks, and ω shares a chunk with part of s2. The closure
therefore names these values and not the chunks. -/
inductive KeyVal where
  | s1
  | s2
  | omega
  | tee
  deriving DecidableEq

/-- A named value of a session `s`. The atoms cover the parts, keys and points of a dealing and pads. They also cover king
parts, checks, zeros, uniform values, share chunks and the nonces xi and x of the attempts, as well as values of a
blank output. `b` is a dealing's number, `i` is a dealer's position and `l` is a member's position. -/
inductive Atom (P A : Type) where
  | part (s : Sid P A) (b i l h : ℕ)
  | key (s : Sid P A) (b i l : ℕ)
  | pt (s : Sid P A) (b i l : ℕ)
  | dealing (s : Sid P A) (b i : ℕ)
  | pad (s : Sid P A) (st : Step) (i l : ℕ)
  | kingPart (s : Sid P A) (st : Step) (h k : ℕ)
  | check (s : Sid P A) (st : Step) (j : ℕ)
  | zero (s : Sid P A) (st : Step) (l : ℕ)
  | spt (s : Sid P A) (l : ℕ)
  | pairs (s : Sid P A)
  | share (s : Sid P A) (j : ℕ)
  | nonce (s : Sid P A)
  | val (g : Sid P A) (v : KeyVal)

/-- The leaves whose contents a frame shows. These are the leaves of an answer (rule D10), a forward (rule D11), a
complaint (rule D14) and a help (rule D15); other frames show none. -/
def Pay.leavesIn : Pay P A → List (Leaf P A)
  | .answer _ _ lvs | .complaint _ _ lvs => lvs
  | .forward _ _ lf | .help _ _ _ lf => [lf]
  | _ => []

/-- The message of index j among the messages `ms` of the indices 1, 2 and on. Index 0 gives no message. -/
def msgAt (ms : List ℕ) (j : ℕ) : Option ℕ := if j = 0 then none else ms[j - 1]?

/-- What the first run of a step reads, derived from what a run reads: it keeps DEAL 1 alone. Under rule R11, the two runs
of a step share their inputs x, y and l and nothing else. -/
def Pub.first (pub : Pub P A) : Pub P A := { pub with deals := pub.deals.take 1 }

namespace Ctx

variable (c : Ctx K A P)

/-- The first f + 1 leaves under root_l of the header. -/
def headLeaves (s : Sid P A) (H : Header P A) (l : ℕ) : List (Leaf P A) := (rootOf H l).take (s.f + 1)

/-- The members at which the key and item that the header binds pass their test (rule D7). -/
def passers (s : Sid P A) (i : ℕ) (H : Header P A) : List ℕ :=
  s.members.filter fun l => c.rebuilds s i H l (headLeaves s H l)

/-- The value under the key hash of root_l in header `H`, taken at the session's index `s.m`. It is 0 if the root has no
such entry. -/
def hashedKey (s : Sid P A) (H : Header P A) (l : ℕ) : A := (((rootOf H l)[s.m]?).map (·.part)).getD 0

/-- The key k_l that the header binds at a member that passes. -/
def boundKey (s : Sid P A) (H : Header P A) (l : ℕ) : List A := c.keyFrom s (headLeaves s H l)

/-- The point of position l that the header binds at a member that passes. -/
def boundPt (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (v : Val) : A :=
  c.ptFrom s i H l (c.boundKey s H l) (c.itemFrom s i H l (headLeaves s H l)) v

/-- The true point at x: the value at x of the polynomial through the bound points of the first f + 1 members that pass. -/
def truePt (s : Sid P A) (x i : ℕ) (H : Header P A) (v : Val) : A :=
  c.I.interp ((c.passers s i H).take (s.f + 1)) (fun l => c.boundPt s i H l v) x

/-- The key value k_l(0) that the counted header of dealer `i` binds in the DEAL 1 with statements `D`. It is 0 if `i` has
no counted header. Under rule K2, a pad reads this key. -/
def trueKey (_c : Ctx K A P) (F : Faults) (s : Sid P A) (D : Stmts P A) (i l : ℕ) : A :=
  (((counted F s 1 D).lookup i).map fun H => hashedKey s H l).getD 0

/-- The counted dealers of the DEAL 1 with statements `D`, in position order. Box K calls them the m' counted dealers. -/
def dealers (F : Faults) (s : Sid P A) (D : Stmts P A) : List ℕ := (counted F s 1 D).map (·.1)

/-- A false leaf that passes the tests of rule D7. Some leaf `lf` of member `l` is valid, and the value under `l`'s key
hash agrees with `l`'s total. Yet the leaf's slice differs from the slice of `l`'s true points less their stream
values. -/
def FalseLeaf (s : Sid P A) (i : ℕ) (H : Header P A) : Prop :=
  ∃ l h lf, c.leafOk Faults.none s i H l h lf = true ∧ c.agree s i H l (hashedKey s H l) = true ∧
    lf.frag ≠ c.slice s H.prev (fun v => c.truePt s l i H v - c.stream s H.b i l [hashedKey s H l] (.point v)) h

/-- A false dealing of dealer `i` that passes its tests. More than f members pass, and at least one of three things holds.
A passer's bound points differ from its true points, or the true points break a claim of rule D5, or a false leaf
passes. -/
def Lucky (s : Sid P A) (i : ℕ) (H : Header P A) : Prop :=
  s.f < (c.passers s i H).length ∧
    ((∃ l ∈ c.passers s i H, ∃ v ∈ c.layout s H.prev, c.boundPt s i H l v ≠ c.truePt s l i H v) ∨
      ¬ c.Claims s i H.prev (c.truePt s 0 i H) ∨ c.FalseLeaf s i H)

/-- Rules R8, C1 and C2: the index of the MSG that the step serves, and the steps whose values it reads. The index is 0
outside the attempts. The result holds under DEAL 1 with the statements `D`, the messages `ms` of the indices 1, 2 and
on, and the taken values `vals`. -/
def needsOn (F : Faults) (s : Sid P A) (D : Stmts P A) (ms : List ℕ) (vals : List (Step × List A)) (st : Step) :
    Option (ℕ × List Step) :=
  c.needs F s (c.shape F s 1 D) (msgAt ms) (fun u => vals.lookup u) st

/-- What the first run of a step that serves the index j reads. It reads DEAL 1 with the statements `D`, the first j
messages of `ms`, and the acknowledgements `acks` of FIX if the step needs FIX. -/
def pubAt (D : Stmts P A) (ms : List ℕ) (acks : Option (Acks A)) (vals : List (Step × List A)) (st : Step) (j : ℕ) :
    Pub P A :=
  ⟨[D], ms.take j, if st.needs = some .fix then acks else none, vals⟩

/-- The values `xs` are the true values of the step under these decisions, padded with the zeros that fill the last
column. They read DEAL 1 alone (rule X3). -/
inductive TrueOpen (F : Faults) (s : Sid P A) (D : Stmts P A) (ms : List ℕ) (acks : Option (Acks A)) :
    Step → List A → Prop where
  /-- The step's values are true if several conditions hold:
  - the step serves an index j no larger than the number of messages;
  - it reads exactly the steps of `vals`, and the values of those steps are true;
  - `xs` are the padded values that the step computes from the true points. -/
  | mk {st vals j xs} : c.needsOn F s D ms vals st = some (j, vals.map (·.1)) → j ≤ ms.length →
      (∀ y ∈ vals, TrueOpen F s D ms acks y.1 y.2) →
      xs = padded s.f (c.stepVals F s (pubAt D ms acks vals st j) st (c.truePt s 0)) → TrueOpen F s D ms acks st xs

/-- The step `st` is a Multiply step under the DEAL 1 with statements `D`, and `vals` holds the true values of the steps
that it reads. -/
def MulTrue (s : Sid P A) (D : Stmts P A) (st : Step) (vals : List (Step × List A)) : Prop :=
  c.needsOn Faults.none s D [] vals st = some (0, vals.map (·.1)) ∧
    (∀ y ∈ vals, c.TrueOpen Faults.none s D [] none y.1 y.2) ∧ c.mode s (c.shape Faults.none s 1 D) st = .mul

/-- False sums that pass their check (rules K4 and K7). The digest's sums have the length of the step's true values. Under
the weights of the digest's call, they also have the same weighted sum. Yet they differ from the true values. -/
def LuckySums (dg : Digest P A) : Prop :=
  ∃ vals, c.MulTrue dg.sid dg.deal dg.st vals ∧
    let xs := c.stepVals Faults.none dg.sid ⟨[dg.deal], [], none, vals⟩ dg.st (c.truePt dg.sid 0)
    dg.sums.length = xs.length ∧ weighted (c.digestW dg) dg.sums = weighted (c.digestW dg) xs ∧ dg.sums ≠ xs

/-- A false check that passes its proof (rule K6). The step is a proved Multiply step, and the ends of member `j`'s proof
meet at `j` on the true polynomials. Yet the proof's point U_j differs from the true check under the digest that it
names. -/
def LuckyCheck (s : Sid P A) (st : Step) (j : ℕ) (pf : Proof P A) : Prop :=
  ∃ dg vals, pf.dg = some dg ∧ dg.sid = s ∧ dg.st = st ∧ c.MulTrue s dg.deal st vals ∧
    (c.shape Faults.none s 1 dg.deal).proved = true ∧
    endsMeet (c.endsOn Faults.none s ⟨[dg.deal], [], none, vals⟩ st 1 j pf (c.truePt s j)) ∧
    pf.ts.headD 0 ≠ c.chkOn Faults.none s ⟨[dg.deal], [], none, vals⟩ st j dg (c.truePt s j)

/-- A false vector that passes its proof (rule M3). Under the DEALs `Ds` that box M reads, the ends of prover `j`'s proof
meet on the true polynomials. The proof hashes `xs` for king `k`, the sum test of `xs` holds and the lengths fit the
plan. Yet `xs` differs from the true vector. -/
def LuckyVec (s : Sid P A) (st : Step) (j k : ℕ) (Ds : List (Stmts P A)) (pf : Proof P A) (xs : List A) : Prop :=
  ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧ c.readsM s (c.shapes Faults.none s Ds) = true ∧
    endsMeet (c.endsOn Faults.none s ⟨Ds, [], none, vals⟩ st 2 j pf (c.truePt s j)) ∧
    (∃ salt, pf.hashes[k - 1]? = some (xs, salt)) ∧ c.sumMeets s Ds st j k pf xs ∧ pf.ts.length = s.f + 1 ∧
    xs.length = (c.mulVals Faults.none s ⟨Ds, [], none, vals⟩ st j k (c.truePt s j)).length ∧
    xs ≠ c.mulVals Faults.none s ⟨Ds, [], none, vals⟩ st j k (c.truePt s j)

/-- No honest process accepted a value that passes by luck. None echoed a DEAL that counts a lucky header, took sums by
rule K7 that pass by luck, took such a check, or took such a vector as king. This renders the specification's stop at
a false dealing, leaf, sum, vector or share that passes its tests. -/
def NoLuck (σ : State P A) : Prop :=
  (∀ s b sts, σ.Had (.echoed (.deal s b sts)) → ∀ d ∈ counted Faults.none s b sts, ¬ c.Lucky s d.1 d.2) ∧
  (∀ dg, σ.Had (.tookSums dg) → ¬ c.LuckySums dg) ∧
  (∀ s st j pf, σ.Had (.tookCheck s st j pf) → ¬ c.LuckyCheck s st j pf) ∧
  ∀ s st j k Ds pf xs, σ.Had (.took s st j k Ds pf xs) → ¬ c.LuckyVec s st j k Ds pf xs

/-- The first run of the step may go on `pub` (rule R8) when all of these hold:
- it reads DEAL 1 alone;
- the decisions are held;
- the taken values are the true ones;
- an attempt serves the index that rule C1 gives it;
- the step belongs to the plan and runs, as the specification lays out. -/
def Prescribed (F : Faults) (σ : State P A) (s : Sid P A) (st : Step) (pub : Pub P A) : Prop :=
  pub.deals.length = 1 ∧ σ.PubHeld s st pub ∧
    c.needsOn F s pub.deal pub.msgs pub.vals st = some (pub.msgs.length, pub.vals.map (·.1)) ∧
    (∀ y ∈ pub.vals, c.TrueOpen F s pub.deal pub.msgs pub.acks y.1 y.2) ∧
    c.hasStep F s pub st = true ∧ c.runsOn F s pub st = true

/-- The run of step `st` by box K may go on `pub`. The first run may go on `pub`, and `st` is a Multiply step. -/
def PrescribedK (F : Faults) (σ : State P A) (s : Sid P A) (st : Step) (pub : Pub P A) : Prop :=
  c.Prescribed F σ s st pub ∧ c.modeOn F s pub st = .mul

/-- The run of step `st` by box M may go on `pub`. The run by box K may go on its DEAL 1, and `pub` names the held DEAL 1,
DEAL 2 and, if rule X3 calls for it, DEAL 3. -/
def PrescribedM (F : Faults) (σ : State P A) (s : Sid P A) (st : Step) (pub : Pub P A) : Prop :=
  c.PrescribedK F σ s st pub.first ∧ σ.PubHeld s st pub ∧ c.readsM s (c.shapes F s pub.deals) = true

/-- The true parts of member `h` toward king `k`, under rules K1 and K2. They are computed from `h`'s true points and the
keys that the counted headers bind. -/
def trueParts (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (h k : ℕ) : List A :=
  c.partVals F s st (dealers F s pub.deal) k h (c.stepVals F s pub st (c.truePt s h)) (c.trueKey F s pub.deal)

/-- The honest frame `fr` has the content that boxes O, K, M and P prescribe, if it carries values of these boxes. It
carries true columns or points (rules O1, O2, M3), true parts or their sums (rules K1, K3), or a true check under a
held digest (rules K5, K6). It may instead carry a true vector and proof (rules M1, M2) or true ends (rule P4). -/
def FrameOk (F : Faults) (σ : State P A) (fr : Frame P A) : Prop :=
  match fr.pay with
  | .toKing st xs => ∃ pub, c.Prescribed F σ fr.sid st pub ∧ c.modeOn F fr.sid pub st = .opn ∧
      xs = kingVec fr.sid.f (c.stepVals F fr.sid pub st (c.truePt fr.sid fr.src)) fr.dst
  | .fromKing st run xs => ∃ pub, c.Prescribed F σ fr.sid st pub ∧
      ((run = 1 ∧ c.modeOn F fr.sid pub st = .opn) ∨ (run = 2 ∧ c.modeOn F fr.sid pub st = .mul)) ∧
      xs = kingVec fr.sid.f (c.stepVals F fr.sid pub st (c.truePt fr.sid 0)) fr.src
  | .shown st xs => ∃ pub, c.Prescribed F σ fr.sid st pub ∧ c.modeOn F fr.sid pub st = .shw ∧
      xs = c.stepVals F fr.sid pub st (c.truePt fr.sid fr.src)
  | .part st xs => ∃ pub, c.PrescribedK F σ fr.sid st pub ∧
      fr.src ∈ groupOf fr.sid.f (dealers F fr.sid pub.deal) fr.dst ∧ fr.dst ∈ dealers F fr.sid pub.deal ∧
      xs = c.trueParts F fr.sid pub st fr.src fr.dst
  | .sums st xs => ∃ (pub : Pub P A) (vec : ℕ → List A), c.PrescribedK F σ fr.sid st pub ∧
      fr.src ∈ dealers F fr.sid pub.deal ∧
      (∀ h, c.honest fr.sid h = true → vec h = c.trueParts F fr.sid pub st h fr.src) ∧
      xs = sumParts (groupOf fr.sid.f (dealers F fr.sid pub.deal) fr.src) (kingVals (dealers F fr.sid pub.deal)
        (c.stepVals F fr.sid pub st (c.truePt fr.sid 0)).length fr.src).length vec
  | .check st pf => ∃ pub dg, c.PrescribedK F σ fr.sid st pub ∧ σ.Had (.digestHeld dg) ∧ dg.sid = fr.sid ∧
      dg.deal = pub.deal ∧ dg.st = st ∧ pf = c.checkOn F fr.sid pub st fr.src dg (c.truePt fr.sid fr.src)
  | .mulVec st xs _ => ∃ pub, c.PrescribedM F σ fr.sid st pub ∧
      xs = c.mulVals F fr.sid pub st fr.src fr.dst (c.truePt fr.sid fr.src)
  | .proof st pf => ∃ pub salts, c.PrescribedM F σ fr.sid st pub ∧
      pf = c.proofOn F fr.sid pub st fr.src (c.truePt fr.sid fr.src) salts
  | .ends st run j xs => ∃ pub pf,
      ((run = 1 ∧ c.PrescribedK F σ fr.sid st pub ∧ (c.shapeOn F fr.sid pub).proved = true) ∨
        (run = 2 ∧ c.PrescribedM F σ fr.sid st pub)) ∧
      σ.Had (.proofHeld fr.sid st run j pf) ∧ xs = c.endsOn F fr.sid pub st run j pf (c.truePt fr.sid fr.src)
  | _ => True

/-- The frame carries points for its receiver alone. It carries a vector toward a king (rule O1), a part (rule K1), or a
vector with 32 fresh bytes that king k alone gets (rule M1). -/
def forKing (fr : Frame P A) : Prop :=
  match fr.pay with
  | .toKing .. | .part .. | .mulVec .. => True
  | _ => False

/-- Session `s` runs off form in one of three ways. A frame of `s` fails `FrameOk`. A king frame goes to the wrong party.
A give of `s` in the network (rule O3) has wrong parties or carries values other than the prescribed ones at the true
point. The test of an M1 vector reads its receiver, not its fresh bytes, which the action names. -/
def OffForm (F : Faults) (σ : State P A) (s : Sid P A) : Prop :=
  (∃ q fr, σ.Sent q (.frame fr) ∧ fr.sid = s ∧ ¬ (c.FrameOk F σ fr ∧ (forKing fr → s.party fr.dst = some q))) ∨
  ∃ y ∈ σ.net, ∃ j v, y.x.2 = .give s j v ∧
    ¬ (s.party' j = some y.x.1 ∧ ∃ i pub, s.party i = some y.p ∧ c.Prescribed F σ s .give pub ∧
      v = c.giveVals F s pub j (c.truePt s i))

/-- The adversary knows a named value. It sees the values of corrupt parties and the frames sent to them, and every
dealing or point of a session off form (rules D6, D15, O3). f + 1 parts or points fix the rest. d′ + 1 shares fix the
values. t ties s1 to s2, and an opened psi ties the nonce to s1. -/
inductive Knows (F : Faults) (σ : State P A) : Atom P A → Prop where
  | dealer {s b i} : c.honest s i = false → Knows F σ (.dealing s b i)
  | dealOff {x s i sh keys H} : x ∈ σ.procs → .joined s i sh ∈ x.mem → .dealt s keys H ∈ x.mem →
      ¬ (nOk s i H.N = true ∧ H = c.mkHeader s i H.prev H.N keys sh) → Knows F σ (.dealing s H.b i)
  | dealFrameOff {q fr H key item b i} : σ.Sent q (.frame fr) → fr.pay = .deal H key item →
      (¬ ∃ x ∈ σ.procs, ∃ sh keys, .joined fr.sid fr.src sh ∈ x.mem ∧ .dealt fr.sid keys H ∈ x.mem ∧
        key = keyOf keys fr.dst ∧ item = c.mkItem fr.sid fr.src H.prev H.N keys sh fr.dst) →
      Knows F σ (.dealing fr.sid b i)
  | helpOff {q fr i b k lf b' i'} : σ.Sent q (.frame fr) → fr.pay = .help i b k lf →
      (¬ ∃ sts H key item, σ.Had (.held (.deal fr.sid b sts)) ∧ countedAt F fr.sid b sts i = some H ∧
        c.pass fr.sid i H fr.src key item = true ∧ k = key.headD 0 ∧
        lf = c.mkLeaf fr.sid i H.prev H.N fr.src key item fr.dst) →
      Knows F σ (.dealing fr.sid b' i')
  | dealerKey {s b i l} : c.honest s i = false → Knows F σ (.key s b i l)
  | keyPosition {s b i l} : c.honest s l = false → l ∈ s.positions → Knows F σ (.key s b i l)
  | partPosition {s b i l h} : c.honest s h = false → h ∈ s.positions → Knows F σ (.part s b i l h)
  | dealShown {q fr H key item} : σ.Sent q (.frame fr) → c.cor q = true → fr.pay = .deal H key item →
      Knows F σ (.key fr.sid H.b fr.src fr.dst)
  | leafShown {q fr lf} : σ.Sent q (.frame fr) → c.cor q = true → lf ∈ fr.pay.leavesIn →
      Knows F σ (.part lf.sid lf.b lf.i lf.l lf.h)
  | helpShown {q fr i b k lf} : σ.Sent q (.frame fr) → c.cor q = true → fr.pay = .help i b k lf →
      Knows F σ (.key fr.sid b i fr.src)
  | relayShown {q fr i b xs} : σ.Sent q (.frame fr) → c.cor q = true → fr.pay = .relay i b xs →
      Knows F σ (.dealing fr.sid b i)
  | keyOfParts {s b i l hs} : positionSet s.n hs = true → s.f < hs.length → (∀ h ∈ hs, Knows F σ (.part s b i l h)) →
      Knows F σ (.key s b i l)
  | keyOfZero {s b i l} : Knows F σ (.part s b i l 0) → Knows F σ (.key s b i l)
  | partOfKey {s b i l h} : Knows F σ (.key s b i l) → Knows F σ (.part s b i l h)
  | ptOfKey {s b i l} : Knows F σ (.key s b i l) → l ≠ i → Knows F σ (.pt s b i l)
  | dealingOfPts {s b i ls} : positionSet s.n ls = true → s.f < ls.length → (∀ l ∈ ls, Knows F σ (.pt s b i l)) →
      Knows F σ (.dealing s b i)
  | ptOfDealing {s b i l} : Knows F σ (.dealing s b i) → Knows F σ (.pt s b i l)
  | padOfKey {s st i l} : Knows F σ (.key s 1 i l) → Knows F σ (.pad s st i l)
  | partSent {q fr st xs} : σ.Sent q (.frame fr) → c.cor q = true → fr.pay = .part st xs →
      Knows F σ (.kingPart fr.sid st fr.src fr.dst)
  | checkSent {q fr st pf} : σ.Sent q (.frame fr) → c.cor q = true → fr.pay = .check st pf →
      Knows F σ (.check fr.sid st fr.src)
  | zeroOfSpt {s st l} : Knows F σ (.spt s l) → Knows F σ (.zero s st l)
  | sptPosition {s l} : c.honest s l = false → l ∈ s.positions → Knows F σ (.spt s l)
  | sptOfPt {s b i l} : c.honest s i = true → Knows F σ (.pt s b i l) → Knows F σ (.spt s l)
  | sptOfPad {s st i l j} : c.honest s i = true → c.honest s l = true → Knows F σ (.pad s st i l) →
      Knows F σ (.spt s j)
  | sptOff {s l} : c.OffForm F σ s → Knows F σ (.spt s l)
  | sptTwo {s l} : σ.TwoReads s → Knows F σ (.spt s l)
  | sptFew {s l st run pub b D} : σ.Had (.used s st run pub) → pub.deals[b]? = some D →
      (counted F s (b + 1) D).length < s.t → Knows F σ (.spt s l)
  | pairsOfPts {s ls} : positionSet s.n ls = true → s.f < ls.length → (∀ l ∈ ls, Knows F σ (.spt s l)) →
      Knows F σ (.pairs s)
  | nonceOfPairs {s} : Knows F σ (.pairs s) → Knows F σ (.nonce s)
  | valOfPairs {s v} : σ.Joined s → Knows F σ (.pairs s) → Knows F σ (.val s.origin v)
  | s1OfNonce {s r run pub} : σ.Had (.used s (.psi r) run pub) → Knows F σ (.nonce s) →
      Knows F σ (.val s.origin .s1)
  | nonceOfS1 {s r run pub} : σ.Had (.used s (.psi r) run pub) → Knows F σ (.val s.origin .s1) →
      Knows F σ (.nonce s)
  | shareDealt {s i o} : σ.Joined s → s.out = some o → i ∈ s.positions → Knows F σ (.dealing s 1 i) →
      Knows F σ (.share o.sid i)
  | shareOfPairs {s j} : Knows F σ (.pairs s) → Knows F σ (.share s j)
  | sharePosition {s j} : c.honest' s j = false → Knows F σ (.share s j)
  | shareGiven {q s j v} : σ.Sent q (.give s j v) → c.cor q = true → Knows F σ (.share s j)
  | shareAcked {p s j r z} : σ.SignedBy p (.ack s r z) → s.party' j = some p →
      (¬ ∃ pub, c.Prescribed F σ s .give pub ∧ z = c.encryptShare p s j r (c.giveVals F s pub j (c.truePt s 0))) →
      Knows F σ (.share s j)
  | shareOpened {s j run pub} : σ.Had (.used s .coms run pub) → j ∈ unacked s (pub.acks.getD []) →
      Knows F σ (.share s j)
  | valOfShares {s js v} : σ.Joined s → s.hd.kind ≠ .sign → positionSet s.n' js = true → s.d' < js.length →
      (∀ j ∈ js, Knows F σ (.share s j)) → Knows F σ (.val s.origin v)
  | shareOfVal {s js j v} : σ.Joined s → s.hd.kind ≠ .sign → positionSet s.n' js = true → s.d' ≤ js.length →
      (∀ j' ∈ js, Knows F σ (.share s j')) → v = .s1 ∨ v = .s2 → Knows F σ (.val s.origin v) →
      Knows F σ (.share s j)
  | omegaOpened {s run pub} : σ.Had (.used s .rho run pub) → Knows F σ (.val s.origin .omega)
  | teeOpened {s run pub} : σ.Had (.used s .pub run pub) → Knows F σ (.val s.origin .tee)
  | teeOfVals {g} : Knows F σ (.val g .s1) → Knows F σ (.val g .s2) → Knows F σ (.val g .omega) →
      Knows F σ (.val g .tee)
  | s1OfS2 {g} : Knows F σ (.val g .tee) → Knows F σ (.val g .s2) → Knows F σ (.val g .s1)
  | s2OfS1 {g} : Knows F σ (.val g .tee) → Knows F σ (.val g .s1) → Knows F σ (.val g .s2)

theorem reshare_opens (s : Sid P A) (pub : Pub P A) (pt : ℕ → Header P A → Val → A) :
    c.stepVals Faults.none s pub .coms pt =
      (s.positions'.flatMap fun j => flat ((c.giveVals Faults.none s pub j pt).map c.com)) ++
        ((unacked s (pub.acks.getD [])).flatMap fun j => flat (c.giveVals Faults.none s pub j pt)) ∧
    c.stepVals Faults.none s pub .rho pt = c.omegaOn (fun k => c.wires Faults.none s pub pt (.key k)) ∧
    c.stepVals Faults.none s pub .pub pt =
      c.teeOn (valsAt pub.vals .rho) fun k => c.wires Faults.none s pub pt (.key k) := by
  simp [stepVals, reshareVals, comsVals, giveVals, shareWires_none, Faults.none]

end Ctx

end Gyre.Async
