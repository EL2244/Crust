import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreBase
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Rounds
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (back answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}

/-- The table, both sides of the relation, and two ghosts: the entries that the game's run of each online phase has taken, and the age at
which a party first opened a phase. -/
structure Both (W : Wire G) where
  (g : Fix G) (S : Seats W) (s : Mid G) (B : Books W) (d : Dict G) (z : GameState G) (u : Shelf G) (used : Used G)
  (fedX : Dig × Party G → List (Party G → Vals)) (opened : Dig × Party G → ℕ)
/-- The parties that store a share in a key run. -/
def Writes (t : Task G) (j : Party G) : Prop := t matches .keygen _ ∨ j ∈ t.receivers
namespace Both
variable (w : Both W)
abbrev K : Keys G := w.s.keys
abbrev σ : Under G := (w.d, w.z, w.u, w.used)
abbrev A (o : Origin G) (H : Path G) : Out G × Memory G := runAt W w.g w.K o H
abbrev msg (o : Origin G) (H : Path G) : Message G := msgAt W w.g w.K o H
abbrev Sent (o : Origin G) (H : Path G) : Prop := Core.Sent W w.g w.K o H
abbrev wrote (o : Origin G) (H : Path G) : Option (KeyInfo × Vals) := Core.wrote w.g w.K o H
abbrev P (t : Task G) (a : Phase G) (ts : List ℕ) (m : Bytes) (X : List (Party G → Vals)) : Out G × Phase G := phaseAt (formOf W) (ora w.g) t a ts m X
abbrev C (t : Task G) (a : Phase G) (ts : List ℕ) (m : Bytes) (X : List (Party G → Vals)) : List (Broadcast G) := commons (formOf W) (ora w.g) t a ts m X
def Did (i : Party G) (r : Request (types G Unit)) : Prop := ∃ run, w.S.log.Started i run (.sign r)
def Aged (j : Party G) (rid : Dig) (n : ℕ) : Prop := ∀ k < n, k ∈ ages w.S.log j rid
def Line (j : Party G) (rid : Dig) : Prop := (ages w.S.log j rid).Nodup
/-- The marks of o say which names count as true. -/
def Flagged (o : Origin G) : Prop := ∀ j, if isBatch o.t ∨ j ∈ G.corrupt then o.sure j = true else let k := (o.x.rid, pairOf o.x.i j)
  if o.sure j then w.s.truth.lookup k = some (o.ring j) else (k.1, k.2, o.ring j) ∈ w.s.offs ∧ w.s.truth.lookup k ≠ some (o.ring j)
/-- Honest party j, admitted to its task, stands on the hash v after H. -/
def At (j : Party G) (o : Origin G) (v : Dig) (H : Path G) : Prop := o.x.i = j ∧ j ∉ G.corrupt ∧ o.t.Ok ∧ j ∈ everyone o.t ∧
  (∃ κ₀, heldIn W (w.S.desk j).named j o.t o.parts = some (o.share, κ₀) ∧ Tied W w.g w.s.seen w.s.sends κ₀ o v H) ∧ w.Flagged o
/-- The message of j on v left in the clear, or j has sent it and its key is out. -/
def Open (j : Party G) (o : Origin G) (v : Dig) (H : Path G) : Prop :=
  H = [] ∨ w.B.Gave .view v j ∧ w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring
/-- The message before was open, and the reply passed its tests. -/
def Passed (j : Party G) (o : Origin G) (H : Path G) : Prop := ∀ e H', H = e :: H' → j ∈ tagging o.t (H'.length + 1) ∧
  (isBatch o.t → e.1.request.1 = []) ∧ w.Sent o H' ∧ w.Open j o (before o H) H' ∧
    ∀ y ∈ lastOf (w.A o H').2 0, let l := if y.2.2.1 then e.2.1 false else e.1.list
      (y.2.1 → l j = y.2.2.2.entry j) ∧ ∀ k ∈ y.1.erase j, k ∉ G.corrupt → (o.ring k, k, j, before o H, W.said (faceOf (w.A o H').2 0) k (l k)) ∈ w.B.made
def Known (o : Origin G) : Prop := (o.x.i ∈ o.t.parties → (w.B.dealt.lookup (o.x.rid, o.x.i)).isSome) ∧
  (isBatch o.t → o.x.i ∈ o.t.rounders → (w.u.sown.lookup o.x).isSome)
/-- The seal of j on v among S holds the bytes m, unless its key was out at the first use. -/
def Held (l : Label) (v : Dig) (j : Party G) (S : Finset (Party G)) (κ : Ring G) (m : Bytes) : Prop := w.s.formed.lookup (l, v, j) = some (S, κ) ∧
  (w.s.held.lookup (l, v, j) = some (sum w.g w.K j κ l v S, shifted (cellAt w.g (.cover l v j)) (List.replicate 48 0 ++ m)) ∨
    w.s.held.lookup (l, v, j) = none ∧ w.s.Out l v S j κ)
def pad (l : Label) (v : Dig) (j : Party G) (S : Finset (Party G)) (κ : Ring G) : Stream :=
  (w.s.held.lookup (l, v, j)).elim (base w.g (.cover l (sum w.g w.K j κ l v S) v (number κ.new j))) (·.2)
/-- Party j was ready on the hash th with the load a, and v₀ is the first hash of a phase on ts and m. -/
def Began (j : Party G) (v₀ : Dig) (o : Origin G) (th : Dig) (H : Path G) (a : Phase G) (ts : List ℕ) (m : Bytes) : Prop :=
  w.At j o th H ∧ w.Passed j o H ∧ isBatch o.t ∧ j ∈ o.t.signers ∧ w.Known o ∧ (w.A o H).2.phases 0 = some a ∧ ready (w.A o H).2 ∧
    (.inl (.opening th ts m), v₀) ∈ w.s.seen
def Begun (v₀ : Dig) (j : Party G) : Prop := (w.B.phases.lookup (v₀, j)).isSome
def Spoke (v : Dig) (j : Party G) (y : Message G) : Prop := w.B.said.lookup (v, j) = some y
/-- The request that an online phase on the sharing key needs. -/
abbrev asks (key : KeyInfo) (S : Finset (Party G)) (m : Bytes) (ts : List ℕ) : Request (types G Unit) :=
  ⟨holding G Unit (formOf W).level [key] key, S, m, .attempts ts⟩

structure Static (m : ℕ) : Prop where
  (log : w.S.log = w.B.log) (bad : ∀ i, w.B.log.Corrupt i ↔ i ∈ G.corrupt) (tidy : Tidy w.d w.z)
  room : w.z.1.runs.length + min G.n 256 * m ≤ G.maxRuns ∧ leaders w.z.1 1 + m ≤ G.maxBatches ∧ w.z.2.attemptsSpent + 32 * m ≤ G.maxAttempts
  caps : leaders w.z.1 0 ≤ {rid | ∃ ρ root, w.B.roots.lookup rid = some (.keygen ρ, root)}.ncard ∧
    leaders w.z.1 2 ≤ {rid | ∃ S key ρ root, w.B.roots.lookup rid = some (.reshare S key ρ, root)}.ncard
  shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → (w.B.shown.lookup (pairOf i j)).getD 0 = w.K.1 (pairOf i j)
  armed : ∀ i, (w.B.desk i).armed = (w.S.desk i).armed ∧ ∀ r ∈ (w.S.desk i).armed, w.Did i r
  seen : True' w.g w.s.seen w.s.sends
  sown : ∀ y ∈ w.u.sown, y.2 = seeds w.g y.1 ∧ ∃ o, o.x = y.1 ∧ isBatch o.t ∧ w.At y.1.i o y.1.th []
  signed : ∀ τ ∈ w.z.2.tags, ∀ S key k ts msg past, τ.2.1 = ⟨.batch S key k, { request := (ts, msg) } :: past⟩ → ts ≠ [] →
    Stored w.S.log key ∧ w.Did τ.1 (asks (W := W) key S msg ts)
/-- Ciphertexts, draws and the names of keys. -/
structure Names : Prop where
  (knows : w.s.knows = w.B.knows) (learnt : w.s.learnt = w.B.learnt)
  drawn : ∀ j u t pt src y, w.B.drawn.lookup (j, u, t, pt) = some (src, y) → (.inr (.inl (j, src)), u) ∈ w.s.seen ∧
    ∀ i ∈ mates j t, w.s.seen.Lists t pt y ∧ (w.s.sends.lookup (j, src, ⟨t, pt, W.keyIn (listing t y i) i⟩, i)).isSome
  sends : ∀ y ∈ w.s.sends, y.1.2.2.2 ∈ mates y.1.1 y.1.2.2.1.t ∧ ∃ u, (.inr (.inl (y.1.1, y.1.2.1)), u) ∈ w.s.seen ∧
    (w.B.drawn.lookup (y.1.1, u, y.1.2.2.1.t, y.1.2.2.1.parts)).isSome ∧ ∃ z, w.s.seen.Lists y.1.2.2.1.t y.1.2.2.1.parts z ∧ y.1.2.2.1.key = W.keyIn (listing y.1.2.2.1.t z y.1.2.2.2) y.1.2.2.2
  took : ∀ c v, (.inr (.inr (.inl c)), v) ∈ w.s.seen → ∀ j, c j ∈ w.s.took
  kinds : ∀ y ∈ w.s.kinds, Kind w.s.seen y.1 y.2
  names : ∀ y ∈ w.s.names, ∃ i j o, w.At i o o.x.th [] ∧ isBatch o.t ∧ y = ((o.x.rid, pairOf i j), o.ring j)
  truth : ∀ y ∈ w.s.truth, ∃ i j o, w.At i o o.x.th [] ∧ ¬ isBatch o.t ∧ j ∉ G.corrupt ∧ y = ((o.x.rid, pairOf i j), o.ring j) ∧ w.s.Hint i j (o.ring j) o.x.rid
  offs : ∀ y ∈ w.s.offs, ∃ i j o, w.At i o o.x.th [] ∧ ¬ isBatch o.t ∧ j ∉ G.corrupt ∧ y = (o.x.rid, pairOf i j, o.ring j) ∧
    (w.s.early = false → ¬ w.s.Hint i j (o.ring j) o.x.rid)
  roles : ∀ y ∈ w.s.roles, ∃ t nonces, (.inl (.rid t nonces), y.1) ∈ w.s.seen ∧ y.2 = t.receivers
  used : ∀ y ∈ w.used, (∃ t nonces, (.inl (.rid t nonces), y.2.2) ∈ w.s.seen) ∨ (w.B.said.lookup (y.2.2, y.1)).isSome
/-- Stored shares. -/
structure Stores : Prop where
  shadow : ∀ i, (w.B.desk i).named.map (fun y => (y.1, y.2.1, y.2.2.2)) = (w.S.desk i).named.map fun y => (y.1, y.2.1, y.2.2.2)
  made : ∀ i ∉ G.corrupt, ∀ z ∈ (w.S.desk i).named, let y := z.2; Stored w.S.log y.1 ∧ ∃ o v H, w.At i o v H ∧ w.Passed i o H ∧ w.wrote o H = some (y.1, y.2.1) ∧
    y.2.2 = ⟨fun j => if j ∈ G.members y.1.committee then o.ring j else none, ∅⟩ ∧ o.x.rid ∈ w.B.stored ∧ z.1 = List.ofFn v
  logged : ∀ key, Stored w.S.log key → ∃ i ∉ G.corrupt, ∃ y ∈ (w.S.desk i).records, y.1 = key
  game : ∀ i ∉ G.corrupt, ∀ y ∈ (w.S.desk i).records, (∀ k ∈ G.members y.1.committee \ G.corrupt, ∃ x, (k, y.1, x) ∈ w.z.2.stored) ∧
    ∀ x, (i, y.1, x) ∈ w.z.2.stored → x = y.2.1
  rings : ∀ i ∉ G.corrupt, ∀ k ∉ G.corrupt, ∀ y ∈ (w.S.desk i).records, ∀ y' ∈ (w.S.desk k).records, y.1 = y'.1 → i ≠ k → y.2.2 k = y'.2.2 i
  once : ∀ y ∈ w.z.2.stored, (∃ rid ∈ w.B.stored, y.2.1.runNo = code rid) ∧ ∀ x, (y.1, y.2.1, x) ∈ w.z.2.stored → x = y.2.2
  began : ∀ rid ∈ w.B.stored, ∃ t root, w.B.roots.lookup rid = some (t, root) ∧ ¬ isBatch t ∧ ∀ j ∈ storers t \ G.corrupt, ∃ o v H,
    w.At j o v H ∧ o.x.rid = rid ∧ w.Open j o v H ∧ w.Sent o H ∧ H.length + 2 = writeK t
structure Seals : Prop where
  (gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j) (fresh : w.s.fresh = w.B.fresh)
  ring : ∀ k x, w.s.formed.lookup k = some x → ∃ f ∈ w.B.formed.lookup k, f.seat.ring = x.2
  left : ∀ v j i y, (v, j, i, y) ∈ w.B.left ↔ (v, j, i) ∈ w.s.fresh ∧
    ∃ l x, w.s.formed.lookup (l, v, i) = some x ∧ w.s.Met l v j i (x.2 j) ∧ y = mark w.g w.K i x.2 l j false v
  pads : ∀ l y v i P, w.B.pads.lookup (l, y, v, i) = some P ↔
    ∃ x, w.s.formed.lookup (l, v, i) = some x ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ w.s.Out l v x.1 i x.2
  held : ∀ l v i, (w.s.held.lookup (l, v, i)).isSome → w.s.Gave l v i
  formed : ∀ y ∈ w.s.formed, w.s.formed.lookup y.1 = some y.2
  inside : ∀ y ∈ w.s.formed, y.1.2.2 ∈ y.2.1 ∧ y.1.2.2 ∉ G.corrupt
  born : ∀ v j k, (v, j, k) ∈ w.s.fresh → j ≠ k ∧ j ∉ G.corrupt ∧ ∃ l, w.s.Gave l v k
/-- The seat a follows the origin o. In a key run its shadow a' holds the shifted streams. -/
def Follows (j : Party G) (o : Origin G) (a : Seat G) : Prop := a.proc.t = o.t ∧ a.proc.sown j = o.x ∧ a.ring = o.ring
def Shifted (o : Origin G) (a' : Seat G) : Prop := ¬ isBatch o.t → ∀ b ∈ a'.proc.memory.batch, b.own.streams = shift w.g w.K o
/-- The first process of j that sealed on v. -/
def ViewRec (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ o r H, let H' : Path G := (r, f.handed, v) :: H; let S := tagging o.t (H'.length + 1)
  let m := bytesAt W w.g w.K o H' v; let y := w.msg o H'
  w.At j o v H' ∧ w.Passed j o H' ∧ w.Known o ∧ w.Sent o H' ∧ j ∈ S ∧ w.Aged j o.x.rid (H'.length + 1) ∧
  Follows j o f.seat ∧ w.Shifted o f.seat ∧ f.seat.proc.th = v ∧ f.seat.proc.past = H'.map (·.1) ∧ Shade (w.A o H').2 f.seat.proc.memory ∧
  f.wrote = (w.wrote o H').isSome ∧ (f.wrote → o.x.rid ∈ w.B.stored) ∧ w.Held .view v j S o.ring m ∧
  w.B.sent.lookup (v, j) = some (under (w.pad .view v j S o.ring) (List.replicate 48 0 ++ m)) ∧
  (¬ isBatch o.t → H = [] → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H').2 0) j 0) ∈ w.B.made) ∧
  if w.B.Out .view v S j o.ring then w.Spoke v j y ∧ (j ∈ echoOf (w.A o H').2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H').2 0) j (y.entry k)) ∈ w.B.made) ∧
    (w.B.dealt.lookup (o.x.rid, j)).isSome
  else w.B.said.lookup (v, j) = none
/-- The first process of j that disclosed under rid. -/
def FailRec (rid : Dig) (j : Party G) (f : Formed G) : Prop := ∃ o v H, w.At j o v H ∧ isBatch o.t ∧ o.x.rid = rid ∧ w.Known o ∧ w.Sent o H ∧
  (w.A o H).2.phases 0 = none ∧ ¬ commits (w.A o H).2 ∧ Follows j o f.seat ∧ w.Aged j rid (H.length + 2) ∧
  w.Held .failed rid j o.t.parties o.ring (disclosed w.g w.K o) ∧
  (w.Line j rid → ∀ v' o' H', w.B.Gave .view v' j → w.At j o' v' H' → o'.x.rid = rid → H'.length ≤ H.length) ∧
  (w.B.Whole .failed rid o.t.parties → ∀ k ∈ o.t.parties \ G.corrupt, (w.B.failed.lookup (rid, k)).isSome)
structure Records : Prop where
  view : ∀ v j f, w.B.formed.lookup (.view, v, j) = some f → w.ViewRec v j f
  fail : ∀ rid j f, w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v o H v' o' H', w.Line j o.x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j o v H → w.At j o' v' H' →
    o'.x.rid = o.x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ → ∃ o, w.At j o o.x.th [] ∧ isBatch o.t ∧ o.x.rid = rid ∧ κ = streams w.g w.K o ∧
    w.B.Whole .failed rid o.t.parties
/-- An open message is the true one. -/
def SaidRec (v : Dig) (j : Party G) (y : Message G) : Prop :=
  (∃ o H, w.At j o v H ∧ w.Open j o v H ∧ w.Sent o H ∧ y = w.msg o H ∧ (w.B.failed.lookup (o.x.rid, j) = none → j ∈ echoOf (w.A o H).2 → w.wrote o H = none →
    ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧ tagAt w.z (firstOf root o.x.rid) (w.A o H).2 j y)) ∨
  ∃ v₀ o th H a ts m X, w.Began j v₀ o th H a ts m ∧ (w.B.said.lookup (v₀, j)).isSome ∧ Led w.s.seen v₀ v (w.C o.t a ts m X) ∧
    (w.P o.t a ts m X).1.1 = .sent y ∧ (X ≠ [] → w.Begun v₀ j ∧ X <:+ w.fedX (v₀, j))
structure Tags : Prop where
  mine : ∀ h j k v e, (h, j, k, v, e) ∈ w.s.made → (h, j, k, v, e) ∈ w.B.made ∨
    ∃ o H, w.At j o v H ∧ H ≠ [] ∧ w.B.Gave .view v j ∧ j ∈ echoOf (w.A o H).2 ∧ e = W.said (faceOf (w.A o H).2 0) j ((w.msg o H).entry k) ∧ h = o.ring k
  theirs : w.B.made ⊆ w.s.made
  said : ∀ h j k v e, (h, j, k, v, e) ∈ w.B.made → (∃ y, w.Spoke v j y ∧ back W.toWire e = y.entry k) ∨
    ∃ o x, w.At j o v [x] ∧ ¬ isBatch o.t ∧ w.B.Gave .view v j ∧ back W.toWire e = 0
  true : ∀ v j y, w.Spoke v j y → w.SaidRec v j y
  echo : ∀ h j k v e, (h, j, k, v, e) ∈ w.B.made → ∀ o H, w.At j o v H → j ∈ echoOf (w.A o H).2 ∧ h = o.ring k
  given : ∀ j o v H, w.At j o v H → w.B.Gave .view v j → j ∈ echoOf (w.A o H).2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H).2 0) j ((w.msg o H).entry k)) ∈ w.s.made
def Spent (a : Seat G) (τ : ℕ) : Prop := ∀ b ∈ a.proc.memory.phases 0, ∀ pool ∈ b.result.join, pool.image τ = none
structure Phases : Prop where
  opened : ∀ j v₀ o th H a ts m, w.Began j v₀ o th H a ts m → (w.B.said.lookup (v₀, j)).isSome →
    (∀ S key k, o.t.afterCommit = .batch S key k → w.Did j (asks (W := W) key S m ts)) ∧
    ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ (∀ pool ∈ a.result.join, ∀ τ ∈ ts, pool.image τ ≠ none) ∧
    (∀ k, (o.ring k, j, k, v₀, W.said (faceAt (w.P o.t a ts m []).2) j 0) ∈ w.B.made) ∧ w.Aged j o.x.rid (w.opened (v₀, j) + 1) ∧
    (w.Line j o.x.rid → (∀ p c, (w.S.desk j).procs p = some c → c.proc.live → c.proc.depth ≠ 0 → c.proc.rid = o.x.rid → w.opened (v₀, j) < c.proc.age →
        c.proc.th = th ∧ ready c.proc.memory ∧ ∀ τ ∈ ts, Spent c τ) ∧
      ∀ v₀' o' th' H' a' ts' m', w.Began j v₀' o' th' H' a' ts' m' → (w.B.said.lookup (v₀', j)).isSome → o'.x.rid = o.x.rid →
        th' = th ∧ (v₀' = v₀ ∨ ts.Disjoint ts'))
  begun : ∀ v₀ j n, w.B.phases.lookup (v₀, j) = some n → ∃ o th H a ts m root, w.Began j v₀ o th H a ts m ∧
    w.B.roots.lookup o.x.rid = some (o.t, root) ∧ (∀ k ∈ o.t.signers \ G.corrupt, w.Begun v₀ k ∧ (w.B.said.lookup (v₀, k)).isSome) ∧
    (∃ a' ∈ w.z.2.runs[n]?, OnBytes.Core.Late (firstOf root o.x.rid) (w.P o.t a ts m (w.fedX (v₀, j))).2 a') ∧
    ∀ X, X <:+ w.fedX (v₀, j) → ∃ v y, Led w.s.seen v₀ v (w.C o.t a ts m X) ∧ w.Spoke v j y ∧ (w.P o.t a ts m X).1.1 = .sent y ∧
      (∀ s ∈ (w.P o.t a ts m X).2.log.head?, j ∈ s.1.echo → (j, rooted (firstOf root o.x.rid) (w.P o.t a ts m X).2.transcript, y.entry) ∈ w.z.2.tags) ∧
      ∀ e, e :: X <:+ w.fedX (v₀, j) → e = only o.t.signers e ∧ (X = [] → e = 0) ∧
        (X ≠ [] → ∀ k ∈ o.t.signers \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry j)
  tagged : ∀ j v₀ o th H a ts m X v y s, w.Began j v₀ o th H a ts m → Led w.s.seen v₀ v (w.C o.t a ts m X) → w.Spoke v j y →
    (w.P o.t a ts m X).2.log.head? = some s → ∀ h k e, (h, j, k, v, e) ∈ w.B.made → h = o.ring k
  apart : ∀ c c' n, w.B.phases.lookup c = some n → w.B.phases.lookup c' = some n → c = c'
  loads : ∀ c p n, w.B.base.lookup c = some p → p.load = some n → n < w.z.2.runs.length ∧ (∀ c', w.B.phases.lookup c' ≠ some n) ∧
    ∀ c' p', w.B.base.lookup c' = some p' → p'.load = some n → c' = c
/-- The runs of the game for party j under rid. -/
def BaseRec (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ o root v H, w.B.roots.lookup rid = some (o.t, root) ∧ root j = .inl p.no ∧
  w.At j o v H ∧ o.x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (dealtAt W w.g w.K o) ∧ (p.rounds ↔ isBatch o.t ∧ j ∈ o.t.rounders) ∧
  (w.B.failed.lookup (rid, j) = none → w.Open j o v H ∧ w.Sent o H ∧ w.wrote o H = none ∧
    (∀ v' o' H', w.At j o' v' H' → o'.x.rid = rid → H' ≠ [] → w.Open j o' v' H' → w.wrote o' H' = none → H' <:+ H ∧ o' = o) ∧
    if ¬ isBatch o.t then p.ready = false ∧ if H = [] then Dealt w.g o w.z root p else if rid ∈ w.B.stored ∧ Writes o.t j then
        ∃ r v' y, w.wrote o ((r, 0, v') :: H) = some y ∧ (j, y.1, y.2) ∈ w.z.2.stored ∧
          (∀ k ∈ everyone o.t \ G.corrupt, ∃ b, w.Spoke v k b ∧ r.list k = b.entry j) ∧ Mirror w.z (firstOf root rid) (fun _ => False) p (w.A o ((r, 0, v') :: H)).2
      else Mirror w.z (firstOf root rid) (fun _ => False) p (w.A o H).2
    else if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A o ((r, 0, th) :: H)).2 ∧
        (∀ v₀ o' th' H' a ts m, w.Began j v₀ o' th' H' a ts m → w.Begun v₀ j → o'.x.rid = rid → th' = th) ∧
        Mirror w.z (firstOf root rid) (fun τ => ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p (w.A o ((r, 0, th) :: H)).2 ∧
        ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen
    else (∀ v₀ o' th' H' a ts m, w.Began j v₀ o' th' H' a ts m → w.Begun v₀ j → o'.x.rid ≠ rid) ∧
      Mirror w.z (firstOf root rid) (fun _ => False) p (w.A o H).2)
/-- The table of streams of a session. -/
def Tabled (g : Fix G) (z : GameState G) (t : Task G) (root : Root G) (rid : Dig) : Prop := ∀ T ∈ z.1.tables.lookup (sidOf t root rid), ∀ a b,
  if isBatch t then Shut (pairOf a b) → T a b = base g (.streams (cellAt g (.key rid (pairOf a b))) (nums none ∅ a b)) else T a b = extraAt g (.flow rid a b)
structure Runs : Prop where
  base : ∀ rid j p, w.B.base.lookup (rid, j) = some p → w.BaseRec rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Ran w.S.log t rid ∧
    (∀ j c, root j = .inl c → c < w.z.1.runs.length) ∧
    (∀ j ∈ everyone t \ G.corrupt, ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → w.z.1.runs[c]? = some (freshRun j t))) ∧
    Tabled w.g w.z t root rid
  sids : ∀ rid x, w.d.sids.lookup rid = some x → w.B.roots.lookup rid = some x
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
/-- An online phase of a ready process. -/
def PhaseOk (i : Party G) (a : Proc G) (b : Phase G) (k : ℕ) : Prop := a.memory.phases (k + 1) = none ∨ ∃ c ts m,
  a.memory.phases (k + 1) = some c ∧ (.inl (.opening a.th ts m), (a.phase k).1) ∈ w.s.seen ∧ (w.B.said.lookup ((a.phase k).1, i)).isSome ∧
  (c.wait = none ∧ c.party = i ∨ ∃ X y, c = (w.P a.t b ts m X).2 ∧ (w.P a.t b ts m X).1.1 = .sent y ∧ Led w.s.seen (a.phase k).1 (a.phase k).2 (w.C a.t b ts m X) ∧
    w.Spoke (a.phase k).2 i y ∧ (X ≠ [] → w.Begun (a.phase k).1 i ∧ X <:+ w.fedX ((a.phase k).1, i)))
/-- The start of the process logged the hash of its committee and its ciphertexts. -/
def Mailed (i : Party G) (c : Seat G) : Prop := let a := c.proc
  (¬ isBatch a.t → w.s.seen.Lists a.t a.parts c.about) ∧ ∀ j ∈ mates i a.t, ((i, a.source, ⟨bare a.t, a.parts, W.keyIn (listing a.t c.about j) j⟩, j), c.sent j) ∈ w.s.sends
/-- A process and its shadow. -/
def ProcOk (i : Party G) (c c' : Seat G) : Prop := let a := c.proc
  Shadow c c' ∧ a.t.Ok ∧ i ∈ everyone a.t ∧ (.inr (.inl (i, a.source)), a.nonce) ∈ w.s.seen ∧
  True ∧
  (a.live → a = { t := a.t, source := a.source, nonce := a.nonce, parts := a.parts } ∧ heldIn W (w.S.desk i).named i a.t a.parts = some (c.share, c.ring) ∧ w.Mailed i c ∨ ∃ o H,
    Follows i o c ∧ c.share = o.share ∧ w.Shifted o c' ∧ w.At i o a.th H ∧ w.Passed i o H ∧ w.Known o ∧ a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧
    (a.memory = (w.A o H).2 ∧ w.Sent o H ∧ a.age = H.length + 1 ∧ (H = [] → w.Spoke a.th i (w.msg o H)) ∧ (H ≠ [] → w.B.Gave .view a.th i) ∧
        i ∈ tagging a.t (H.length + 1) ∧ (isBatch a.t → i ∉ a.t.signers → ¬ commits a.memory) ∧ (¬ isBatch a.t → ¬ Writes a.t i → H.length < 4) ∨
      isBatch a.t ∧ i ∈ a.t.signers ∧ ready (w.A o H).2 ∧ a.memory.batch = (w.A o H).2.batch ∧ ∃ b spent, (w.A o H).2.phases 0 = some b ∧
        a.memory.phases 0 = some (spend spent b) ∧ ∀ k, w.PhaseOk i a b k))
structure Inv (m : ℕ) : Prop where
  (static : w.Static m) (names : w.Names) (stores : w.Stores) (seals : w.Seals) (records : w.Records) (tags : w.Tags) (phases : w.Phases) (runs : w.Runs)
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'

/-! ## One step -/
variable (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G)
/-- The step of machine i over ideal seals. -/
def left : (Said G × Desk G) × Mid G := lefts w.g i ((w.S.desk i).step i W x) w.s
def seats : Seats W := ⟨w.S.log.add (.step i run x (w.left i x).1.1 []), update w.S.desk i (w.left i x).1.2⟩
/-- If no hash has collided and the budget and the caps hold after the step, the books say the same word and the relation holds again. -/
def Steps (m : ℕ) : Prop := (w.left i x).2.Good → Budget (w.seats i run x).log → Caps (w.seats i run x).log → ∃ B d z u used fedX opened,
  acts w.g (giving i x) w.B w.σ = .pure (((w.left i x).1.1, B), d, z, u, used) ∧
  Inv ⟨w.g, w.seats i run x, (w.left i x).2, { B with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, d, z, u, used, fedX, opened⟩ m
end Both
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
