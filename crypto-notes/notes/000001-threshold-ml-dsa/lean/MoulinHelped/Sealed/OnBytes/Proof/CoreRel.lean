import MoulinHelped.Sealed.OnBytes.Proof.CoreBase
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- The table, the keys, both sides of the relation, and four ghosts: the entries that the game's run of each six-round phase has taken, the age
at which a party first opened a phase, the sums that the game's runs of each four-round phase have taken, and the age at which a signer
first spoke on a context. -/
structure Both (D : Form G V) where
  (g : Fix G) (S : Seats D) (s : Mid G) (B : Books D) (z : GameState G) (u : Shelf G)
  (fedX : Dig × Party G → List (Party G → Vals)) (opened : Dig × Party G → ℕ) (fedY : Dig → List Vals) (told : Dig × Party G → ℕ)
namespace Both
variable (w : Both D)
abbrev K : Keys G := w.s.keys
abbrev A (t : Task G) (x : Sown G) (H : Hist G) : Out G × Memory G := batchAt D w.g w.K w.S.recs t x H
abbrev msg (t : Task G) (x : Sown G) (H : Hist G) : Message G := msgAt D w.g w.K w.S.recs t x H
abbrev Sent (t : Task G) (x : Sown G) (H : Hist G) : Prop := Core.Sent D w.g w.K w.S.recs t x H
abbrev word (t : Task G) (x : Sown G) (H : Hist G) : Message G := wordAt D w.g w.K w.S.recs t x H
abbrev Says (t : Task G) (x : Sown G) (H : Hist G) : Prop := Core.Says D w.g w.K w.S.recs t x H
abbrev Q (a : Phase G) (ts : List ℕ) (m : Bytes) (Y : List Vals) : Option (Phase G) := quickAt (ora w.g) a ts m Y
abbrev P (t : Task G) (a : Phase G) (ts : List ℕ) (m : Bytes) (X : List (Party G → Vals)) : Out G × Phase G := phaseAt D (ora w.g) t a ts m X
abbrev C (t : Task G) (a : Phase G) (ts : List ℕ) (m : Bytes) (X : List (Party G → Vals)) : List (Broadcast G) := commons D (ora w.g) t a ts m X
def Did (i : Party G) (r : Request (types G V)) : Prop := ∃ run, w.S.log.Started i run (.sign r)
def Aged (j : Party G) (rid : Dig) (n : ℕ) : Prop := ∀ k < n, k ∈ ages w.S.log j rid
def Line (j : Party G) (rid : Dig) : Prop := (ages w.S.log j rid).Nodup
/-- Honest party j, admitted to t, stands on the hash v after H. -/
def At (j : Party G) (t : Task G) (x : Sown G) (v : Dig) (H : Hist G) : Prop :=
  x.i = j ∧ j ∉ G.corrupt ∧ Admits j (mine w.S.recs j) t ∧ Tied w.s.seen t x v H
/-- The message on v left in the clear, or each honest party of its round has sent on v. -/
def Open (t : Task G) (v : Dig) (H : Hist G) : Prop := H = [] ∨ w.B.Whole .view v (taggers t (H.length + 1))
/-- The round before was open, j took part in it, and the reply passed its tests. -/
def Passed (j : Party G) (t : Task G) (x : Sown G) (v : Dig) (H : Hist G) : Prop :=
  ∀ e H', H = e :: H' → j ∈ taggers t (H'.length + 1) ∧ e.1.request.1 = [] ∧ w.Sent t x H' ∧ ∀ v', Before w.s.seen v' v → w.Open t v' H' ∧
    ∀ y ∈ lastOf (w.A t x H').2 0, let l := if y.2.2.1 then e.2 false else e.1.list
      (y.2.1 → l j = y.2.2.2.entry j) ∧ ∀ k ∈ y.1.erase j, k ∉ G.corrupt → (k, j, v', D.wire.said (faceOf (w.A t x H').2 0) k (l k)) ∈ w.B.made
def Known (t : Task G) (x : Sown G) : Prop := (w.B.dealt.lookup (x.rid, x.i)).isSome ∧ (x.i ∈ t.rounders → (w.u.sown.lookup x).isSome)
/-- The seal of j on v among S holds the bytes m, unless its key was out at the first use. -/
def Held (l : Label) (v : Dig) (j : Party G) (S : Finset (Party G)) (m : Bytes) : Prop := w.s.formed.lookup (l, v, j) = some S ∧
  (w.s.held.lookup (l, v, j) = some (sum w.g w.K l v S j, shifted (w.g (.inl (.cover l v j))) (List.replicate 48 0 ++ m)) ∨
    w.s.held.lookup (l, v, j) = none ∧ w.s.Whole l v (S.erase j))
def pad (l : Label) (v : Dig) (j : Party G) (S : Finset (Party G)) : Stream :=
  (w.s.held.lookup (l, v, j)).elim (base w.g (.cover l (sum w.g w.K l v S j) v j)) (·.2)
/-- Party j was ready on the hash th with the load a, and v₀ is the first hash of a phase of the kind fast on ts and m. -/
def Began (j : Party G) (fast : Bool) (v₀ : Dig) (t : Task G) (x : Sown G) (th : Dig) (H : Hist G) (a : Phase G) (ts : List ℕ) (m : Bytes) : Prop :=
  w.At j t x th H ∧ w.Passed j t x th H ∧ j ∈ t.holders ∧ w.Known t x ∧ ((w.A t x H).2.phases 0).map (armed w.g w.K t j x.rid) = some a ∧
    ready (w.A t x H).2 ∧ w.B.Gave .view th j ∧ (fast → j ∈ t.signers) ∧ (.inl (.opening th fast ts m), v₀) ∈ w.s.seen
def Begun (v₀ : Dig) (j : Party G) : Prop := (w.B.phases.lookup (v₀, j)).isSome
/-- A process of j has sent the first message of the phase. -/
def Opened (fast : Bool) (v₀ : Dig) (j : Party G) : Prop := if fast then (w.B.spoke.lookup (v₀, j)).isSome else (w.B.said.lookup (v₀, j)).isSome
def Spoke (v : Dig) (j : Party G) (y : Message G) : Prop := w.B.said.lookup (v, j) = some y

structure Static (m : ℕ) : Prop where
  (log : w.S.log = w.B.log) (bad : ∀ i, w.B.log.Corrupt i ↔ i ∈ G.corrupt) (mute : ∀ i run y, ¬ w.B.log.Noted i run y)
  (pub : w.B.log.pub.1 = w.B.kept.map (·.2)) (kept : w.B.kept = w.S.recs.map fun y => (y.1, y.2.1))
  (keep : ∃ keep : KeyInfo → Bool, w.S.recs = w.z.2.stored.filter (keep ·.2.1)) (good : Sessions.Good w.z)
  room : w.z.1.runs.length + min G.n 128 * m ≤ G.maxRuns ∧ leads w.z.1 + m ≤ G.maxBatches ∧ w.z.2.attemptsSpent + 32 * m ≤ G.maxAttempts
  shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → w.B.key i j = w.K.1 (pairOf i j)
  armed : ∀ i, (w.B.desk i).armed = (w.S.desk i).armed ∧ ∀ r ∈ (w.S.desk i).armed, w.Did i r
  seen : True' w.g w.s.seen
  sown : ∀ y ∈ w.u.sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th []
  signed : ∀ a, Sessions.Spoke w.z a → ∀ S key k ts msg f past, a.2 = ⟨.batch S key k, { request := (ts, msg), fast := f } :: past⟩ → ts ≠ [] →
    (a.1, key) ∈ w.B.kept ∧ (a.1 ∈ a.2.task.signers → w.Did a.1 ⟨holding G V D.level (w.B.kept.map (·.2)) key, a.2.task.signers, msg, .attempts ts⟩)
  pads : ∀ y ∈ w.z.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0
  waits : ∀ y ∈ w.z.2.fast.waits, y.1 < w.z.2.runs.length
structure Seals : Prop where
  (gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j) (fresh : w.s.fresh = w.B.fresh)
  left : ∀ v j i y, (v, j, i, y) ∈ w.B.left ↔ (v, j, i) ∈ w.s.fresh ∧ ∃ l, w.s.Gave l v j ∧ y = mark w.g w.K l j i v
  pads : ∀ l y v i P, w.B.pads.lookup (l, y, v, i) = some P ↔
    ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ w.s.Whole l v S
  held : ∀ l v i, (w.s.held.lookup (l, v, i)).isSome → w.s.Gave l v i
  formed : ∀ y ∈ w.s.formed, w.s.formed.lookup y.1 = some y.2
  inside : ∀ y ∈ w.s.formed, y.1.2.2 ∈ y.2
  born : ∀ v j k, (v, j, k) ∈ w.s.fresh → j ≠ k ∧ ∃ l, w.s.Gave l v k
/-- The first process of j that sealed on v. -/
def ViewRec (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ t x r H, let H' := (r, f.2) :: H; let S := taggers t (H'.length + 1)
  let m := bytesAt D w.g w.K w.S.recs t x H' v; let y := w.word t x H'
  w.At j t x v H' ∧ w.Passed j t x v H' ∧ w.Known t x ∧ w.Says t x H' ∧ j ∈ S ∧ w.Aged j x.rid (H'.length + 1) ∧
  f.1.t = t ∧ f.1.sown j = x ∧ f.1.th = v ∧ f.1.past = H'.map (·.1) ∧ Shade (w.A t x H').2 f.1.memory ∧ w.Held .view v j S m ∧
  w.B.sent.lookup (v, j) = some (under (w.pad .view v j S) (List.replicate 48 0 ++ m)) ∧
  (w.B.Whole .view v S → w.Spoke v j y ∧ (j ∈ echoAt (w.A t x H').2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H').2 0) j (y.entry k)) ∈ w.B.made))
/-- The first process of j that disclosed under rid. -/
def FailRec (rid : Dig) (j : Party G) (f : Formed G) : Prop := ∃ t x v H, w.At j t x v H ∧ x.rid = rid ∧ w.Known t x ∧ w.Sent t x H ∧
  (w.A t x H).2.phases 0 = none ∧ ¬ commits (w.A t x H).2 ∧ f.1.t = t ∧ f.1.sown j = x ∧ w.Aged j rid (H.length + 2) ∧
  w.Held .failed rid j t.parties (disclosed w.g w.K t x) ∧
  (w.Line j rid → ∀ v' t' x' H', w.B.Gave .view v' j → w.At j t' x' v' H' → x'.rid = rid → H'.length ≤ H.length) ∧
  (w.B.Whole .failed rid t.parties → ∀ k ∈ t.parties \ G.corrupt, (w.B.failed.lookup (rid, k)).isSome)
structure Records : Prop where
  view : ∀ v j f, w.B.formed.lookup (.view, v, j) = some f → w.ViewRec v j f
  fail : ∀ rid j f, w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v t x H v' t' x' H', w.Line j x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j t x v H → w.At j t' x' v' H' →
    x'.rid = x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ → κ = lined w.g w.K j rid ∧
    ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ j ∈ t.parties ∧ w.B.Whole .failed rid t.parties
/-- An open message is the true one. -/
def SaidRec (v : Dig) (j : Party G) (y : Message G) : Prop :=
  (∃ t x H, w.At j t x v H ∧ w.Open t v H ∧ w.Says t x H ∧ y = w.word t x H ∧ (w.B.failed.lookup (x.rid, j) = none → j ∈ echoAt (w.A t x H).2 →
    ∃ root, w.B.roots.lookup x.rid = some (t, root) ∧ tagAt w.z (firstReply root x.rid) (w.A t x H).2 j y)) ∨
  ∃ v₀ t x th H a ts m X, w.Began j false v₀ t x th H a ts m ∧ (w.B.said.lookup (v₀, j)).isSome ∧ Led w.s.seen v₀ v (w.C t a ts m X) ∧
    (w.P t a ts m X).1.1 = .sent y ∧ (X ≠ [] → w.Begun v₀ j ∧ X <:+ w.fedX (v₀, j))
structure Tags : Prop where
  mine : ∀ j k v e, (j, k, v, e) ∈ w.s.made → (j, k, v, e) ∈ w.B.made ∨
    ∃ t x H, w.At j t x v H ∧ H ≠ [] ∧ w.B.Gave .view v j ∧ j ∈ echoAt (w.A t x H).2 ∧ e = D.wire.said (faceOf (w.A t x H).2 0) j ((w.word t x H).entry k)
  theirs : w.B.made ⊆ w.s.made
  said : ∀ j k v e, (j, k, v, e) ∈ w.B.made → ∃ y, w.Spoke v j y ∧ back D.wire e = y.entry k
  true : ∀ v j y, w.Spoke v j y → w.SaidRec v j y
  echo : ∀ j k v e, (j, k, v, e) ∈ w.B.made → ∀ t x H, w.At j t x v H → j ∈ echoAt (w.A t x H).2
  given : ∀ j t x v H, w.At j t x v H → w.B.Gave .view v j → j ∈ echoAt (w.A t x H).2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H).2 0) j ((w.word t x H).entry k)) ∈ w.s.made
/-- The attempt τ is not in the pool of a. -/
def Spent (a : Proc G) (τ : ℕ) : Prop := ∀ b ∈ a.memory.phases 0, ∀ pool ∈ b.result.join, pool.image τ = none
/-- What the first process of j sent on the context v, with the pads of corrupt signers and under the whole pad. -/
def first (v : Dig) (j : Party G) : Vals × Vals := (w.s.spoke.lookup (v, j)).getD 0
/-- Run n of the game serves j in the four-round phase from v₀. It has taken the sums fedY, each on a closed context. -/
def Quick (v₀ : Dig) (j : Party G) (t : Task G) (x : Sown G) (a : Phase G) (ts : List ℕ) (m : Bytes) (root : Root G) (n : ℕ) : Prop :=
  (∃ v b, Summed w.s.seen v₀ v (w.fedY v₀) ∧ w.Q a ts m (w.fedY v₀) = some b ∧ w.s.Closed v t.signers ∧ w.B.passed.lookup (v, j) = none ∧
    w.B.waiting.lookup (v, j) = some n ∧ ((w.fedY v₀).length ≤ 2 → ∃ π : Party G → Vals, ∑ k ∈ t.signers \ G.corrupt, π k = 0 ∧
      Waits w.z (firstReply root x.rid) b n (owedAt w.g w.K t j x.rid a) ((w.first v j).1 + π j) ∧
      let size := sizeOf t ts (stepOf b); let own : Bool := stepOf b matches .accept _
      w.B.gap.lookup v = some (∑ k ∈ t.signers \ G.corrupt, (leaves t.signers size own k ((w.first v k).1 + π k) - leaves t.signers size own k (w.first v k).2)) ∧
      ∀ d ∈ w.B.gap.lookup v, (∀ c, (d c).1 = 0) ∧ (¬ own → d = 0))) ∧
  (∀ y Y, y :: Y <:+ w.fedY v₀ → ∃ v, Summed w.s.seen v₀ v Y ∧ w.s.Closed v t.signers ∧ w.B.passed.lookup (v, j) = some y) ∧
  ∀ v Y, Summed w.s.seen v₀ v Y → w.s.Closed v t.signers → Y <:+ w.fedY v₀
/-- The process c has sent more than d messages in its four-round phase from v₀. -/
def Beyond (c : Proc G) (v₀ : Dig) (d : ℕ) : Prop := ∃ k, (c.phase k).1 = v₀ ∧ ∃ b ∈ c.memory.phases (k + 1), d < b.log.length
/-- What the context for the last step of b reads, after the sums Y and then y. -/
def toldAt (t : Task G) (a : Phase G) (ts : List ℕ) (m : Bytes) (Y : List Vals) (b : Phase G) (y : Vals) : Told :=
  toldOf D t ts ((w.Q a ts m Y).elim 0 fun b₀ => sizeOf t ts (stepOf b₀)) (stepOf b) (maskedOf a) y
/-- The first process of j that spoke on the context v. -/
def QuickRec (v : Dig) (j : Party G) (f : Proc G × ℕ × Dig × Vals) : Prop := ∃ v₀ t x th H a ts m Y b, w.Began j true v₀ t x th H a ts m ∧
  w.Opened true v₀ j ∧ Summed w.s.seen v₀ v Y ∧ w.Q a ts m Y = some b ∧
  let size := sizeOf t ts (stepOf b); let own : Bool := stepOf b matches .accept _
  (w.first v j).1 = bodyAt b + known w.g w.K j v t.signers ∧ f.2.2.2 = leaves t.signers size own j (w.first v j).2 ∧
  (v, .inr (t.signers, size, own)) ∈ w.s.uses ∧
  f.1.t = t ∧ f.1.rid = x.rid ∧ f.1.past = H.map (·.1) ∧ f.1.phase f.2.1 = (v₀, v) ∧
  (∃ b' ∈ f.1.memory.phases (f.2.1 + 1), Like b b' ∧ b'.log.length = Y.length + 1) ∧
  (∃ y ∈ pool f.1.memory, ∃ p ∈ a.result.join, y.1.transcript.task = a.transcript.task ∧ y.2.maskedKey = p.maskedKey ∧ y.2.A = p.A) ∧
  (∀ y Y', Y = y :: Y' → (.inl (.context f.2.2.1 (stepOf b) (maskedOf a) y (w.toldAt t a ts m Y' b y)), v) ∈ w.s.seen ∧ (w.B.spoke.lookup (f.2.2.1, j)).isSome ∧
    ∀ b₀ ∈ w.Q a ts m Y', y = cut (sizeOf t ts (stepOf b₀)) y ∧ (stepOf b matches .release _ → w.s.Closed f.2.2.1 t.signers ∧
      ∀ k, Owns t.signers (sizeOf t ts (stepOf b₀)) j k → (y k).2 + (((w.first f.2.2.1 j).1 + w.s.owed f.2.2.1 t.signers j : Vals) k).2 = 0)) ∧
  w.Aged j x.rid (w.told (v, j) + 1) ∧
  (w.Line j x.rid → (∀ p c, (w.S.desk j).procs p = some c → c.live → c.depth ≠ 0 → c.rid = x.rid → w.told (v, j) < c.age → Beyond c v₀ Y.length) ∧
    ∀ v' Y', Summed w.s.seen v₀ v' Y' → (w.B.spoke.lookup (v', j)).isSome → Y'.length = Y.length → v' = v)
structure Pads : Prop where
  spoke : ∀ c, (w.s.spoke.lookup c).isSome ↔ (w.B.spoke.lookup c).isSome
  record : ∀ v j f, w.B.spoke.lookup (v, j) = some f → w.QuickRec v j f
  gap : ∀ v, (w.B.gap.lookup v).isSome ↔ ∃ j f, w.B.spoke.lookup (v, j) = some f ∧ w.s.Closed v f.1.t.signers
  closed : ∀ v j f, w.B.spoke.lookup (v, j) = some f → w.s.Closed v f.1.t.signers → w.Begun (f.1.phase f.2.1).1 j
  passed : ∀ v j, (w.B.passed.lookup (v, j)).isSome → (w.B.gap.lookup v).isSome
  uses : ∀ y ∈ w.s.uses, (∃ rid masked, y.2 = .inl rid ∧ (.inl (.deposit rid masked), y.1) ∈ w.s.seen) ∨
    ∃ j f S n own, y.2 = .inr (S, n, own) ∧ w.B.spoke.lookup (y.1, j) = some f ∧ S = f.1.t.signers ∧ ∃ b ∈ f.1.memory.phases (f.2.1 + 1),
      n = sizeOf f.1.t (attemptsOf b) (stepOf b) ∧ own = (stepOf b matches .accept _)
  named : ∀ rid v, w.s.named.lookup rid = some v → ∃ j t x th H a, w.At j t x th H ∧ w.Passed j t x th H ∧ x.rid = rid ∧
    (w.A t x H).2.phases 0 = some a ∧ ready (w.A t x H).2 ∧ v = base w.g (.hash (.deposit rid (slotted (maskedOf a))))
structure Phases : Prop where
  opened : ∀ j f v₀ t x th H a ts m, w.Began j f v₀ t x th H a ts m → w.Opened f v₀ j →
    (j ∈ t.signers → ∀ S key k, t.afterCommit = .batch S key k → w.Did j ⟨holding G V D.level (w.B.kept.map (·.2)) key, t.signers, m, .attempts ts⟩) ∧
    ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ (∀ pool ∈ a.result.join, ∀ τ ∈ ts, pool.image τ ≠ none) ∧
    (¬ f → ∀ k, (j, k, v₀, D.wire.said (faceAt (w.P t a ts m []).2) j 0) ∈ w.B.made) ∧ w.Aged j x.rid (w.opened (v₀, j) + 1) ∧
    (w.Line j x.rid → (∀ p c, (w.S.desk j).procs p = some c → c.live → c.depth ≠ 0 → c.rid = x.rid → w.opened (v₀, j) < c.age →
        c.th = th ∧ ready c.memory ∧ ∀ τ ∈ ts, Spent c τ) ∧
      ∀ f' v₀' t' x' th' H' a' ts' m', w.Began j f' v₀' t' x' th' H' a' ts' m' → w.Opened f' v₀' j → x'.rid = x.rid →
        th' = th ∧ (v₀' = v₀ ∨ ts.Disjoint ts'))
  begun : ∀ v₀ j n, w.B.phases.lookup (v₀, j) = some n → n < w.z.2.runs.length ∧ ∃ f t x th H a ts m root, w.Began j f v₀ t x th H a ts m ∧
    w.B.roots.lookup x.rid = some (t, root) ∧ (∀ k ∈ (if f then t.signers else t.holders) \ G.corrupt, w.Begun v₀ k ∧ w.Opened f v₀ k) ∧
    if f then w.Quick v₀ j t x a ts m root n else (∃ a' ∈ w.z.2.runs[n]?, Late (firstReply root x.rid) (w.P t a ts m (w.fedX (v₀, j))).2 a') ∧
    ∀ X, X <:+ w.fedX (v₀, j) → ∃ v y, Led w.s.seen v₀ v (w.C t a ts m X) ∧ w.Spoke v j y ∧ (w.P t a ts m X).1.1 = .sent y ∧
      (∀ s ∈ (w.P t a ts m X).2.log.head?, j ∈ s.1.echo → (j, rooted (firstReply root x.rid) (w.P t a ts m X).2.transcript, y.entry) ∈ w.z.2.tags) ∧
      ∀ e, e :: X <:+ w.fedX (v₀, j) → e = only t.holders e ∧ (X = [] → e = 0) ∧
        (X ≠ [] → ∀ k ∈ t.holders \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry j)
  apart : ∀ c c' n, w.B.phases.lookup c = some n → w.B.phases.lookup c' = some n → c = c'
  loads : ∀ c p n, w.B.base.lookup c = some p → p.load = some n → n < w.z.2.runs.length ∧ (∀ c', w.B.phases.lookup c' ≠ some n) ∧
    ∀ c' p', w.B.base.lookup c' = some p' → p'.load = some n → c' = c
/-- The runs of the game for party j under rid. -/
def BaseRec (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ t root x v H, w.B.roots.lookup rid = some (t, root) ∧ root j = .inl p.no ∧
  w.At j t x v H ∧ x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (w.msg t x []) ∧ (w.B.failed.lookup (rid, j) = none →
    w.Open t v H ∧ w.Sent t x H ∧ (∀ v' t' x' H', w.At j t' x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t' (H'.length + 1) →
      w.B.Whole .view v' (taggers t' (H'.length + 1)) → x' = x ∧ (H' <:+ H ∨ p.ready ∧ H'.tail = H)) ∧
    if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A t x ((r, 0) :: H)).2 ∧
        (∀ k ∈ t.signers \ G.corrupt, w.B.Gave .view th k) ∧
        (∀ f v₀ t' x' th' H' a ts m, w.Began j f v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid = rid → th' = th) ∧
        Mirror w.z (firstReply root rid) t (lined w.g w.K j rid) (fun τ => ∃ f v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th f ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p
          (w.A t x ((r, 0) :: H)).2
    else (∀ f v₀ t' x' th' H' a ts m, w.Began j f v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid ≠ rid) ∧
      Mirror w.z (firstReply root rid) t (lined w.g w.K j rid) (fun _ => False) p (w.A t x H).2)
structure Runs : Prop where
  base : ∀ rid j p, w.B.base.lookup (rid, j) = some p → w.BaseRec rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
    (∀ j c, root j = .inl c → c < w.z.1.runs.length) ∧
    (∀ j ∈ t.parties \ G.corrupt, (w.z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → w.z.1.runs[c]? = some (freshRun j t))) ∧
    ∀ T ∈ w.z.1.tables.lookup (sidOf t root rid), ∀ a b, Shut (pairOf a b) → 
      let y := Core.base w.g (.streams (w.g (.inl (.key rid (pairOf a b)))) a b)
      T a b = if a < b then update y .online (w.g (.inl (.lane rid (a, b)))) else y
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
/-- An online phase of a ready process. -/
def PhaseOk (i : Party G) (a : Proc G) (b : Phase G) (k : ℕ) : Prop := a.memory.phases (k + 1) = none ∧ a.quick k = none ∨ ∃ c f ts m,
  a.memory.phases (k + 1) = some c ∧ (.inl (.opening a.th f ts m), (a.phase k).1) ∈ w.s.seen ∧ w.Opened f (a.phase k).1 i ∧ (a.quick k).isSome = f ∧
  (f → i ∈ a.t.signers) ∧ (∀ τ ∈ ts, Spent a τ) ∧ (∀ k', (a.memory.phases (k' + 1)).isSome → (a.phase k').1 = (a.phase k).1 → k' = k) ∧
  (c.wait = none ∧ c.party = i ∨
   f ∧ (∃ Y, w.Q b ts m Y = some c ∧ a.quick k = some (bodyAt c) ∧ Summed w.s.seen (a.phase k).1 (a.phase k).2 Y ∧ (w.B.spoke.lookup ((a.phase k).2, i)).isSome) ∨
   ¬ f ∧ ∃ X y, c = (w.P a.t b ts m X).2 ∧ (w.P a.t b ts m X).1.1 = .sent y ∧ Led w.s.seen (a.phase k).1 (a.phase k).2 (w.C a.t b ts m X) ∧
    w.Spoke (a.phase k).2 i y ∧ (X ≠ [] → w.Begun (a.phase k).1 i ∧ X <:+ w.fedX ((a.phase k).1, i)))
/-- A process and its shadow. -/
def ProcOk (i : Party G) (a a' : Proc G) : Prop := Shadow a a' ∧ Admits i (mine w.S.recs i) a.t ∧ (.inr (i, a.source), a.nonce) ∈ w.s.seen ∧
  (a.live → a = { t := a.t, source := a.source, nonce := a.nonce, parts := a.parts } ∨ ∃ H, let x := a.sown i
    w.At i a.t x a.th H ∧ w.Passed i a.t x a.th H ∧ w.Known a.t x ∧ a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧
    (a.memory = (w.A a.t x H).2 ∧ w.Sent a.t x H ∧ a.age = H.length + 1 ∧ (H = [] → w.Spoke a.th i (w.msg a.t x H)) ∧
        (H ≠ [] → w.B.Gave .view a.th i) ∧ i ∈ taggers a.t (H.length + 1) ∧ (i ∉ a.t.holders → ¬ commits a.memory) ∧ (∀ k, a.quick k = none) ∨
      i ∈ a.t.holders ∧ ready (w.A a.t x H).2 ∧ w.B.Gave .view a.th i ∧ a.memory.batch = (w.A a.t x H).2.batch ∧
      ∃ b spent, ((w.A a.t x H).2.phases 0).map (armed w.g w.K a.t i a.rid) = some b ∧
        a.memory.phases 0 = some (spend spent b) ∧ ∀ k, w.PhaseOk i a b k))
structure Inv (m : ℕ) : Prop where
  (static : w.Static m) (seals : w.Seals) (records : w.Records) (tags : w.Tags) (phases : w.Phases) (runs : w.Runs) (pads : w.Pads)
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'

/-! ## One step -/
variable (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V)
/-- The step of machine i over ideal seals. -/
def left : (Said G × Desk G V) × Mid G := lefts w.g i ((w.S.desk i).step i D (mine w.S.recs i) x) w.s
def seats : Seats D := ⟨w.S.log.add (.step i run x (w.left i x).1.1 []), w.S.recs, update w.S.desk i (w.left i x).1.2⟩
/-- If no hash has collided and the budget holds after the step, the books say the same word and the relation holds again. -/
def Steps (m : ℕ) : Prop := Apart (w.left i x).2.seen → Budget (w.seats i run x).log → ∃ B z u fedX opened fedY told,
  acts w.g (giving i x) w.B (w.z, w.u) = .pure (((w.left i x).1.1, B), z, u) ∧
  Inv ⟨w.g, w.seats i run x, (w.left i x).2, { B with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, z, u, fedX, opened, fedY, told⟩ m
/-- The same where the game draws pads: each outcome has the same word and meets the relation. -/
def Steps' (m : ℕ) : Prop := Apart (w.left i x).2.seen → Budget (w.seats i run x).log →
  ∀ r ∈ (acts w.g (giving i x) w.B (w.z, w.u)).support, r.1.1 = (w.left i x).1.1 ∧ ∃ fedX opened fedY told,
  Inv ⟨w.g, w.seats i run x, (w.left i x).2, { r.1.2 with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, r.2.1, r.2.2, fedX, opened, fedY, told⟩ m
theorem Steps.all {w : Both D} {i run x m} (h : w.Steps i run x m) : w.Steps' i run x m := fun A b r mr => by
  obtain ⟨B, z, u, f, o, f', o', e, I⟩ := h A b
  rw [e, PMF.support_pure] at mr; cases mr; exact ⟨rfl, f, o, f', o', I⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
