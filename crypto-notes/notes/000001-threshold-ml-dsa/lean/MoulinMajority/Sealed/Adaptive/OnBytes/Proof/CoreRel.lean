import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreInner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (pubs)

/-- The table, the keys, both sides of the relation, and two ghosts: the entries that the game's run of each online phase has taken,
and the age at which a party first opened a phase. -/
structure Both (D : Form G V) where
  (g : Fix G) (S : Seats D) (s : Mid G) (B : Books D) (z : GameState G) (u : Shelf G)
  (fedX : Dig × Party G → List (Party G → Vals)) (opened : Dig × Party G → ℕ)
namespace Both
variable (w : Both D)
abbrev K : Keys G := w.s.vault.keys
abbrev A (t : Task G) (x : Sown G) (H : Hist G) : Out G × Memory G := batchAt D w.g w.K w.S.recs t x H
abbrev msg (t : Task G) (x : Sown G) (H : Hist G) : Message G := msgAt D w.g w.K w.S.recs t x H
abbrev Sent (t : Task G) (x : Sown G) (H : Hist G) : Prop := Core.Sent D w.g w.K w.S.recs t x H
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
/-- Party j was ready on the hash th with the load a, and v₀ is the first hash of a phase on ts and m. -/
def Began (j : Party G) (v₀ : Dig) (t : Task G) (x : Sown G) (th : Dig) (H : Hist G) (a : Phase G) (ts : List ℕ) (m : Bytes) : Prop :=
  w.At j t x th H ∧ w.Passed j t x th H ∧ j ∈ t.signers ∧ w.Known t x ∧ (w.A t x H).2.phases 0 = some a ∧ ready (w.A t x H).2 ∧
    (.inl (.opening th ts m), v₀) ∈ w.s.seen
def Begun (v₀ : Dig) (j : Party G) : Prop := (w.B.phases.lookup (v₀, j)).isSome
def Spoke (v : Dig) (j : Party G) (y : Message G) : Prop := w.B.said.lookup (v, j) = some y

structure Static (m : ℕ) : Prop where
  (log : w.S.log = w.B.log) (bad : ∀ i, w.B.log.Corrupt i ↔ i ∈ G.corrupt) (mute : ∀ i run y, ¬ w.B.log.Noted i run y)
  (pub : w.B.log.pub.1 = w.B.kept.map (·.2)) (kept : w.B.kept = w.S.recs.map fun y => (y.1, y.2.1))
  (keep : ∃ keep : KeyInfo → Bool, w.S.recs = w.z.2.stored.filter (keep ·.2.1)) (good : Sessions.Good w.z)
  room : w.z.1.runs.length + min G.n 128 * m ≤ G.maxRuns ∧ leads w.z.1 + m ≤ G.maxBatches ∧ spent w.z.2 + 32 * m ≤ G.maxAttempts
  shown : w.B.vault.keys = w.K
  (vault : w.B.vault = w.s.vault) (fallen : ∀ i, i ∈ w.s.vault.fallen ↔ i ∈ G.corrupt) (stock : Stocked w.g w.s.vault.fallen w.u)
  draws : ∀ y ∈ w.s.vault.draws, y.i ∈ G.corrupt
  armed : ∀ i, (w.B.desk i).armed = (w.S.desk i).armed ∧ ∀ r ∈ (w.S.desk i).armed, w.Did i r
  seen : True' w.g w.s.seen
  sown : ∀ y ∈ w.u.sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th []
  signed : ∀ τ ∈ w.z.2.tags, ∀ S key k ts msg past, τ.2.1 = ⟨.batch S key k, { request := (ts, msg) } :: past⟩ → ts ≠ [] →
    (τ.1, key) ∈ w.B.kept ∧ w.Did τ.1 ⟨holding G V D.level (w.B.kept.map (·.2)) key, S, msg, .attempts ts⟩
structure Seals : Prop where
  (gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j) (fresh : w.s.fresh = w.B.fresh)
  left : ∀ v j i y, (v, j, i, y) ∈ w.B.left ↔ (v, j, i) ∈ w.s.fresh ∧
    ∃ l, w.s.Gave l v i ∧ (w.s.Gave l v j ∨ j ∈ G.corrupt ∨ i ∈ G.corrupt) ∧ y = mark w.g w.K l j i v
  pads : ∀ l y v i P, w.B.pads.lookup (l, y, v, i) = some P ↔
    ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ (i ∈ G.corrupt ∨ w.s.Whole l v S)
  held : ∀ l v i, (w.s.held.lookup (l, v, i)).isSome → w.s.Gave l v i
  formed : ∀ y ∈ w.s.formed, w.s.formed.lookup y.1 = some y.2
  inside : ∀ y ∈ w.s.formed, y.1.2.2 ∈ y.2
  born : ∀ v j k, (v, j, k) ∈ w.s.fresh → j ≠ k ∧ ∃ l, w.s.Gave l v k
  once : (w.B.formed.map (·.1)).Nodup
/-- The hash and the set of a record, also of a party that has fallen since. -/
def Shaped (seen : Seen G) (v : Dig) (S : Finset (Party G)) : Label → Prop
  | .view => ∃ t x H, Tied seen t x v H ∧ H ≠ [] ∧ S = taggers t (H.length + 1)
  | .failed => ∃ t nonces, (.inl (.rid t nonces), v) ∈ seen ∧ S = t.parties
/-- The first process of j that sealed on v. -/
def ViewRec (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ t x r H, let H' := (r, f.2.1) :: H; let S := taggers t (H'.length + 1)
  let m := bytesAt D w.g w.K w.S.recs t x H' v; let y := w.msg t x H'
  w.At j t x v H' ∧ w.Passed j t x v H' ∧ w.Known t x ∧ w.Sent t x H' ∧ j ∈ S ∧ w.Aged j x.rid (H'.length + 1) ∧
  f.1.t = t ∧ f.1.sown j = x ∧ f.1.th = v ∧ f.1.past = H'.map (·.1) ∧ Shade (w.A t x H').2 f.1.memory ∧ w.Held .view v j S m ∧
  w.B.sent.lookup (v, j) = some (under (w.pad .view v j S) (List.replicate 48 0 ++ m)) ∧
  (w.B.Whole .view v S → w.Spoke v j y ∧ (j ∈ echoOf (w.A t x H').2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H').2 0) j (y.entry k)) ∈ w.B.made))
/-- The first process of j that disclosed under rid. -/
def FailRec (rid : Dig) (j : Party G) (f : Formed G) : Prop := ∃ t x v H, w.At j t x v H ∧ x.rid = rid ∧ w.Known t x ∧ w.Sent t x H ∧
  (w.A t x H).2.phases 0 = none ∧ ¬ commits (w.A t x H).2 ∧ f.1.t = t ∧ f.1.sown j = x ∧ w.Aged j rid (H.length + 2) ∧
  w.Held .failed rid j t.parties (disclosed w.g w.K t x) ∧
  (w.Line j rid → ∀ v' t' x' H', w.B.Gave .view v' j → w.At j t' x' v' H' → x'.rid = rid → H'.length ≤ H.length) ∧
  (w.B.Whole .failed rid t.parties → ∀ k ∈ t.parties \ G.corrupt, (w.B.failed.lookup (rid, k)).isSome)
structure Records : Prop where
  view : ∀ v j f, j ∉ G.corrupt → w.B.formed.lookup (.view, v, j) = some f → w.ViewRec v j f
  fail : ∀ rid j f, j ∉ G.corrupt → w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v t x H v' t' x' H', w.Line j x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j t x v H → w.At j t' x' v' H' →
    x'.rid = x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ →
    ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ j ∈ t.parties ∧ w.B.Whole .failed rid t.parties ∧
      ∀ k ∈ t.parties, κ k = streams w.g w.K j rid k
  hist : ∀ v j f t x H, w.B.formed.lookup (.view, v, j) = some f → w.At j t x v H → f.2.2 = H
  shape : ∀ l v j S, w.s.formed.lookup (l, v, j) = some S → Shaped w.s.seen v S l
/-- An open message is the true one. -/
def SaidRec (v : Dig) (j : Party G) (y : Message G) : Prop :=
  (∃ t x H, w.At j t x v H ∧ w.Open t v H ∧ w.Sent t x H ∧ y = w.msg t x H ∧ (w.B.failed.lookup (x.rid, j) = none → j ∈ echoOf (w.A t x H).2 →
    ∃ root, w.B.roots.lookup x.rid = some (t, root) ∧ tagAt w.z (firstReply root x.rid) (w.A t x H).2 j y)) ∨
  ∃ v₀ t x th H a ts m X, w.Began j v₀ t x th H a ts m ∧ (w.B.said.lookup (v₀, j)).isSome ∧ Led w.s.seen v₀ v (w.C t a ts m X) ∧
    (w.P t a ts m X).1.1 = .sent y ∧ (X ≠ [] → w.Begun v₀ j ∧ X <:+ w.fedX (v₀, j))
structure Tags : Prop where
  mine : ∀ j k v e, j ∉ G.corrupt → (j, k, v, e) ∈ w.s.made → (j, k, v, e) ∈ w.B.made ∨
    ∃ t x H, w.At j t x v H ∧ H ≠ [] ∧ w.B.Gave .view v j ∧ j ∈ echoOf (w.A t x H).2 ∧ e = D.wire.said (faceOf (w.A t x H).2 0) j ((w.msg t x H).entry k)
  theirs : w.B.made ⊆ w.s.made
  said : ∀ j k v e, (j, k, v, e) ∈ w.B.made → ∃ y, w.Spoke v j y ∧ back D.wire e = y.entry k
  true : ∀ v j y, j ∉ G.corrupt → w.Spoke v j y → w.SaidRec v j y
  echo : ∀ j k v e, (j, k, v, e) ∈ w.B.made → ∀ t x H, w.At j t x v H → j ∈ echoOf (w.A t x H).2
  given : ∀ j t x v H, w.At j t x v H → w.B.Gave .view v j → j ∈ echoOf (w.A t x H).2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H).2 0) j ((w.msg t x H).entry k)) ∈ w.s.made
/-- The attempt τ is not in the pool of a. -/
def Spent (a : Proc G) (τ : ℕ) : Prop := ∀ b ∈ a.memory.phases 0, ∀ pool ∈ b.result.join, pool.image τ = none
structure Phases : Prop where
  opened : ∀ j v₀ t x th H a ts m, w.Began j v₀ t x th H a ts m → (w.B.said.lookup (v₀, j)).isSome →
    (∀ S key k, t.afterCommit = .batch S key k → w.Did j ⟨holding G V D.level (w.B.kept.map (·.2)) key, S, m, .attempts ts⟩) ∧
    ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ (∀ pool ∈ a.result.join, ∀ τ ∈ ts, pool.image τ ≠ none) ∧
    (∀ k, (j, k, v₀, D.wire.said (faceAt (w.P t a ts m []).2) j 0) ∈ w.B.made) ∧ w.Aged j x.rid (w.opened (v₀, j) + 1) ∧
    (w.Line j x.rid → (∀ p c, (w.S.desk j).procs p = some c → c.live → c.depth ≠ 0 → c.rid = x.rid → w.opened (v₀, j) < c.age →
        c.th = th ∧ ready c.memory ∧ ∀ τ ∈ ts, Spent c τ) ∧
      ∀ v₀' t' x' th' H' a' ts' m', w.Began j v₀' t' x' th' H' a' ts' m' → (w.B.said.lookup (v₀', j)).isSome → x'.rid = x.rid →
        th' = th ∧ (v₀' = v₀ ∨ ts.Disjoint ts'))
  begun : ∀ v₀ j n, j ∉ G.corrupt → w.B.phases.lookup (v₀, j) = some n → ∃ t x th H a ts m root, w.Began j v₀ t x th H a ts m ∧
    w.B.roots.lookup x.rid = some (t, root) ∧ (∀ k ∈ t.signers \ G.corrupt, w.Begun v₀ k ∧ (w.B.said.lookup (v₀, k)).isSome) ∧
    (∃ a' ∈ w.z.2.runs[n]?, Late (firstReply root x.rid) (w.P t a ts m (w.fedX (v₀, j))).2 a') ∧
    ∀ X, X <:+ w.fedX (v₀, j) → ∃ v y, Led w.s.seen v₀ v (w.C t a ts m X) ∧ w.Spoke v j y ∧ (w.P t a ts m X).1.1 = .sent y ∧
      (∀ s ∈ (w.P t a ts m X).2.log.head?, j ∈ s.1.echo → (j, rooted (firstReply root x.rid) (w.P t a ts m X).2.transcript, y.entry) ∈ w.z.2.tags) ∧
      ∀ e, e :: X <:+ w.fedX (v₀, j) → e = only t.signers e ∧ (X = [] → e = 0) ∧
        (X ≠ [] → ∀ k ∈ t.signers \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry j)
  apart : ∀ c c' n, w.B.phases.lookup c = some n → w.B.phases.lookup c' = some n → c = c'
  loads : ∀ c p n, w.B.base.lookup c = some p → p.load = some n → n < w.z.2.runs.length ∧ (∀ c', w.B.phases.lookup c' ≠ some n) ∧
    ∀ c' p', w.B.base.lookup c' = some p' → p'.load = some n → c' = c
  below : ∀ c n, w.B.phases.lookup c = some n → n < w.z.2.runs.length
/-- The runs of the game for party j under rid. -/
def BaseRec (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ t root x v H, w.B.roots.lookup rid = some (t, root) ∧ root j = .inl p.no ∧
  w.At j t x v H ∧ x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (w.msg t x []) ∧ (w.B.failed.lookup (rid, j) = none →
    w.Open t v H ∧ w.Sent t x H ∧ (∀ v' t' x' H', w.At j t' x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t' (H'.length + 1) →
      w.B.Whole .view v' (taggers t' (H'.length + 1)) → H' <:+ H ∧ x' = x) ∧
    if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A t x ((r, 0) :: H)).2 ∧
        (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid = rid → th' = th) ∧
        Twin w.z (firstReply root rid) (fun τ => ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p (w.A t x ((r, 0) :: H)).2 ∧
        ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen
    else (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid ≠ rid) ∧
      Twin w.z (firstReply root rid) (fun _ => False) p (w.A t x H).2)
structure Runs : Prop where
  base : ∀ rid j p, j ∉ G.corrupt → w.B.base.lookup (rid, j) = some p → w.BaseRec rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
    (∀ j c, root j = .inl c → c < w.z.1.runs.length) ∧
    (∀ j ∈ t.parties \ G.corrupt, (w.z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → w.z.1.runs[c]? = some (freshRun j t))) ∧
    Tabled w.g w.u w.z t root rid ∧ Lists w.u t rid ∧ (w.z.1.tables.lookup (sidOf t root rid)).isSome
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
  based : ∀ rid j p, w.B.base.lookup (rid, j) = some p → ∃ t root, w.B.roots.lookup rid = some (t, root) ∧ root j = .inl p.no
  unlisted : ∀ rid, w.B.roots.lookup rid = none → w.u.listed.lookup rid = none
  single : (w.B.roots.map (·.1)).Nodup
  marked : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → ∃ i run x y n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.S.log.events
/-- An online phase of a ready process. -/
def PhaseOk (i : Party G) (a : Proc G) (b : Phase G) (k : ℕ) : Prop := a.memory.phases (k + 1) = none ∨ ∃ c ts m,
  a.memory.phases (k + 1) = some c ∧ (.inl (.opening a.th ts m), (a.phase k).1) ∈ w.s.seen ∧ (w.B.said.lookup ((a.phase k).1, i)).isSome ∧
  (c.wait = none ∧ c.party = i ∨ ∃ X y, c = (w.P a.t b ts m X).2 ∧ (w.P a.t b ts m X).1.1 = .sent y ∧ Led w.s.seen (a.phase k).1 (a.phase k).2 (w.C a.t b ts m X) ∧
    w.Spoke (a.phase k).2 i y ∧ (X ≠ [] → w.Begun (a.phase k).1 i ∧ X <:+ w.fedX ((a.phase k).1, i)))
/-- A process and its shadow. -/
def ProcOk (i : Party G) (a a' : Proc G) : Prop := Shadow a a' ∧ Admits i (mine w.S.recs i) a.t ∧ (.inr (i, a.source), a.nonce) ∈ w.s.seen ∧
  (a.live ∨ i ∉ a.t.signers ∧ commits a.memory → a = { t := a.t, source := a.source, nonce := a.nonce, parts := a.parts } ∨ ∃ H, let x := a.sown i
    w.At i a.t x a.th H ∧ w.Passed i a.t x a.th H ∧ w.Known a.t x ∧ a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧
    (a.memory = (w.A a.t x H).2 ∧ w.Sent a.t x H ∧ a.age = H.length + 1 ∧ (H = [] → w.Spoke a.th i (w.msg a.t x H)) ∧
        (H ≠ [] → w.B.Gave .view a.th i) ∧ i ∈ taggers a.t (H.length + 1) ∧ (a.live → i ∉ a.t.signers → ¬ commits a.memory) ∨
      i ∈ a.t.signers ∧ ready (w.A a.t x H).2 ∧ a.memory.batch = (w.A a.t x H).2.batch ∧ ∃ b spent, (w.A a.t x H).2.phases 0 = some b ∧
        a.memory.phases 0 = some (spend spent b) ∧ ∀ k, w.PhaseOk i a b k))
structure Inv (m : ℕ) : Prop where
  (static : w.Static m) (seals : w.Seals) (records : w.Records) (tags : w.Tags) (phases : w.Phases) (runs : w.Runs)
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'

/-! ## One step -/
variable (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V)
/-- The step of machine i over ideal seals. -/
def left : (Said G × Desk G V) × Mid G := lefts w.g i ((w.S.desk i).step i D (mine w.S.recs i) x) w.s
def seats : Seats D := ⟨w.S.log.add (.step i run x (w.left i x).1.1 []), w.S.recs, update w.S.desk i (w.left i x).1.2⟩
/-- If no hash has collided and the budget holds after the step, the books say the same word and the relation holds again. -/
def Steps (m : ℕ) : Prop := Apart (w.left i x).2.seen → Budget (w.seats i run x).log → ∃ B z u fedX opened,
  acts w.g (giving i x) w.B (w.z, w.u) = .pure (((w.left i x).1.1, B), z, u) ∧
  Inv ⟨w.g, w.seats i run x, (w.left i x).2, { B with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, z, u, fedX, opened⟩ m
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
