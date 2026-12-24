import Gyre.Party.Proof.NamingTidy
import Gyre.Party.Proof.HonestClear
import Gyre.Party.Proof.HonestStartDeal
import Gyre.Party.Proof.HonestTagsBase
/-! # Naming: where an honest member stands beside the coordinator

One program `M` on pairs holds the programs of all honest members and the coordinator's. A member that has taken the first `k`
messages lies in a set `S k`, and each message that it takes brings it to the next set. The last set is described by the
coordinator's state, and a reply to the last message is one for which the coordinator names nobody. -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)

/-- The oracles, the task, the parties and the polynomials of the old shares. -/
structure World where
  (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq)))
  (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
  (C : List ℕ) (x : Task) (me : ℕ → Identity) (link fresh : ℕ → Bytes) (P : Fin 1280 → Fq[X])
/-- The first byte of a node: sum, coin, echo, show, tell, lock, ask, store, stop. -/
def tagOf {S : Type} : Plan S → ℕ
  | .sum .. => 0 | .coin _ => 1 | .echo _ => 2 | .show .. => 3 | .tell .. => 4 | .lock _ => 5 | .ask _ => 6 | .store .. => 7 | .stop => 8
/-- The order of nodes on every branch. The flag tells whether the lock has passed. -/
def Gram {S : Type} (x : Task) : Bool → Plan S → Prop
  | b, .sum _ g => b = false ∧ ∀ o, tagOf (g o) ∈ [0, 1, 8] ∧ Gram x b (g o)
  | b, .coin g => b = false ∧ ∀ r, tagOf (g r) ∈ [0, 2, 8] ∧ Gram x b (g r)
  | b, .echo P => tagOf P ∈ (if b then [3, 4] else [3, 5]) ∧ Gram x b P
  | b, .show v _ g => v.length < 2 ^ 31 ∧ ∀ o, tagOf (g o) ∈ (if b then [3, 4, 7, 8] else [5, 8]) ∧ Gram x b (g o)
  | b, .tell v P => b = true ∧ (x.kind ≠ .reshare → v.length < 2 ^ 31) ∧
      tagOf P ∈ [6, 8] ∧ Gram x b P
  | b, .lock P => b = false ∧ tagOf P ∈ (if x.kind = .sign then [6, 8] else [2, 8]) ∧ Gram x true P
  | b, .ask g => b = true ∧ x.kind = .sign ∧ ∀ m, tagOf (g m) = 2 ∧ Gram x b (g m)
  | b, .store .. => b = true
  | _, .stop => True
/-- A member without the fields that no message to come reads, or that change between messages. -/
def bare (y : Member) : Member :=
  { y with seen := 0, calls := 0, stated := none, earlier := none, approved := none, stored := none, last := true, log := [] }
/-- Message `k` as party `i` gets it. -/
def msg (c : Lead) (k i : ℕ) : Bytes := (c.log[k]?).elim [] fun e => e.common ++ e.own.getD (c.members.idxOf i) []
/-- A locked batch waits for a message to sign. -/
def Waits (c : Lead) : Prop := c.mode = .running ∧ c.locked = true ∧ tagOf c.plan ∈ [6, 8]
/-- A request to sign awaits its echo, and the state to which it is struck. -/
def Asked (c : Lead) : Prop := c.mode = .running ∧ c.locked = true ∧ c.task.kind = .sign ∧ tagOf c.plan = 2
def struck (c : Lead) : Lead := { c with log := c.log.dropLast, view := c.idle.1, plan := c.idle.2 }
namespace World
variable (w : World)
structure Fine : Prop where
  (whole : Whole w.O) (few : w.C.length ≤ w.x.who.f) (links : Connects w.O w.C w.x w.link) (low : ∀ t, (w.P t).natDegree ≤ w.x.who.f)
  (dec : ∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 → Decodes f n l (w.dec f n l))
def cast (B : Batch) : Cast := ⟨w.x, B, w.me, w.link, w.fresh⟩
/-- The member takes the message `m`, or refuses it. -/
def take (i : ℕ) (coins : Bytes) (y : Member) (m : Bytes) : Reply :=
  y.handle w.O w.H w.E w.Ends (some { w.me i with fresh := coins }) (m.headD 0).val m.tail
/-- From `A` the message leads to `B`. The reply to a last message meets `G`, and a certificate meets `K`. -/
def Step (i : ℕ) (A : Member → Prop) (m : Bytes) (B : Member → Prop) (G K : Bytes → Prop) : Prop :=
  ∀ y coins rep z, A (bare y) → w.take i coins y m = .ok (rep, z) → B (bare z) ∧
    (y.last = true → Verified w.O w.x w.me i rep → G rep) ∧ (∀ s ∈ z.stored, s ∈ y.stored ∨ (Verified w.O w.x w.me i s.2 → K s.2))
/-- The member has joined, and has not yet started. -/
def Joined (B : Batch) (i : ℕ) (z : Member) : Prop := ∃ held y h, join w.O (w.me i) w.x i (w.link i) held (w.fresh i) = some (y, h) ∧ z = bare y ∧
  (∀ s ∈ held, ∀ t, s.s1 t = (w.P t).eval (i : Fq)) ∧ B.spare.getD (B.listed.idxOf i) [] = cut h 64 kemBytes
/-- It is party `i` in the batch, with its spare seed and its old share. -/
structure Is (B : Batch) (i : ℕ) (z : Member) : Prop extends (w.cast B).Is w.O i z where
  (spare : z.spareSeed = w.O.spareSeed (w.link i) (w.fresh i) (w.x.name w.O)) (key : B.spare.getD (B.listed.idxOf i) [] = w.O.kemKey z.spareSeed)
  (share : w.x.sharing.isSome → ∀ t, z.s1 t = (w.P t).eval (i : Fq))
/-- The view and the node of a member that has entered the node `Q`. -/
def arrive (V : Bytes) : Plan Fq → Bytes × Plan Fq
  | .tell _ k => (if w.x.kind = .reshare then V else w.O.view V 15 [], k)
  | .store .. => (V, .stop)
  | Q => (V, Q)
def Sync (c : Lead) (M : Plan Two) (i : ℕ) (r : Run) : Prop :=
  (r.view, r.plan) = w.arrive c.view (M.map (pt i)) ∧ r.locked = c.locked ∧ r.shown = c.shown
/-- The points that `begin` reads. -/
def points (z : Member) (own : List Fq) (got : List Bytes) (D : List ℕ) (b : Bytes) : Option (List (List Fq)) :=
  (List.range D.length).mapM fun k => if D.getD k 0 = z.me then some own else
    z.batch.receive w.O (D.getD k 0) z.me ((z.signedHeader D b k).take z.batch.headerLen) (z.parcel D b k) (got.getD k [])
/-- The member waits for answers. With named keys in the missing places, points that pass give the program `M`. -/
def Objecting (D : List ℕ) (V : Bytes) (M : Plan Two) (i : ℕ) (z : Member) : Prop := ∃ own got missing failed test,
  z.phase = .objected own got missing failed test ∧ parties test 0 z.batch.listed = some D ∧ got.length = D.length ∧ (∀ k ∈ got, k.length = 32) ∧
  w.x.firstView w.O w.E z.batch D.length test = V ∧
  ∀ got' : List Bytes, got'.length = D.length → (∀ k < D.length, D.getD k 0 ∉ missing → got'.getD k [] = got.getD k []) →
    (∀ k ∈ got', k.length = 32) → failed = false → (∀ k < D.length, D.getD k 0 ∈ missing →
      w.O.keyName (got'.getD k []) z.batch.sid (D.getD k 0) z.me = cut (z.parcel D test k) sealBytes 64) → ∀ v ∈ w.points z own got' D test,
      w.x.program w.H w.E ((z.batch.len - 16) * (D.length - z.batch.f)) z.s1 (tape D v z.batch.f) = M.map (pt i)
theorem unseal_named {O : Oracles} {B : Batch} {sp j i} {s x n k : Bytes} (h : B.unseal O sp j i s x n = some k) : O.keyName k B.sid j i = n := by
  simp only [Batch.unseal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h <;> cases h
  assumption
/-- Where a member stands that has taken all messages. -/
def At (c : Lead) (M : Plan Two) (i : ℕ) (z : Member) : Prop := match c.mode with
  | .dealing => w.Is c.batch i z ∧ z.phase = .dealt ((w.cast c.batch).deal w.O i).header ((w.cast c.batch).deal w.O i).own [] ∧
      ∀ j, (i, j) ∈ c.batch.objections → j ∈ w.C
  | .running | .answers => w.Is c.batch i z ∧ (((c.log.length = 2 ∨ c.mode = .answers) ∧ c.shown = 0 ∧ w.Objecting c.members c.view M i z) ∨
      ∃ r, z.phase = .running r ∧ r.members = c.members ∧ r.got.length = c.members.length ∧ r.vote = .none ∧
        (w.Sync c M i r ∨ r.plan = .stop ∧ r.locked = false))
  | .votes => w.Is c.batch i z ∧ ∃ r, z.phase = .running r ∧ r.members = c.members ∧ r.vote = .cast
  | _ => True
/-- Valid objections of `i` against corrupt dealers, as its answer to the test. -/
def Objects (c : Lead) (i : ℕ) (b : Bytes) : Prop := c.log.length = 2 ∧ b.head? = some 11 ∧
  ∃ l ∈ objections w.O c.task.who c.members b 1, l ≠ [] ∧ ∀ y ∈ l, y.1 = i ∧ y ∉ c.batch.objections ∧ y.2 ∈ w.C
def Certifies (c : Lead) (M : Plan Two) (i : ℕ) (b : Bytes) : Prop := c.mode = .running ∧ ∃ rho t s1, M = .store rho t s1 ∧
  b.head? = some 7 ∧ c.task.who.signed w.O i "gyre/certificate"
    (w.O.digest 6 (c.task.name w.O ++ (PK.of (rho, w.E rho) t).encode ++ (made w.O c.batch.sid c.view rho t).name)) b.tail
def Gives (c : Lead) (i : ℕ) (b : Bytes) : Prop := let n := c.newcomers; let head := 1 + 64 * n + sigBytes; let size := kemBytes + packedLen 1280
  b.head? = some 8 ∧ b.length = head + n * size ∧ c.task.who.signed w.O i "gyre/given"
    (w.O.digest 22 (c.task.name w.O ++ c.batch.sid ++ c.view ++ cut b 1 (64 * n))) (cut b (1 + 64 * n) sigBytes) ∧
    ∀ j < n, w.O.digest 23 (cut b (head + j * size) size) = cut b (1 + 64 * j) 64
/-- The values that `i` owes in a round of sums. -/
def owes (c : Lead) (i : ℕ) : ℕ := ((c.request.blocks.filter fun b => b < 256 ∧ i ∈ c.request.group c.batch.f b).map fun b =>
  b * c.sums.length / c.members.length - (b - 1) * c.sums.length / c.members.length).sum
/-- A reply to the last message for which the coordinator does not name its sender. -/
def Good (c : Lead) (M : Plan Two) (i : ℕ) (b : Bytes) : Prop := b.head? ≠ some 13 ∧ match c.mode with
  | .dealing => c.Dealt w.O i b ∧ ∃ σ : Bytes, σ.length = sigBytes ∧
      b = 1 :: ((w.cast c.batch).deal w.O i).header ++ σ ++ ((w.cast c.batch).deal w.O i).parcels.flatten
  | .answers => b = 12 :: (c.objections.filter (·.2 = i)).flatMap fun y => c.batch.fresh w.O ((w.cast c.batch).seed w.O i) i y.1
  | .votes => c.Tags b
  | .seeds => b = 6 :: (w.cast c.batch).seed w.O i
  | .running => match M with
    | .sum .. => (∃ v : List Fq, b = 2 :: pack v ∧ v.length = owes c i) ∨ b = [3] ∨ w.Objects c i b
    | .echo _ => c.Tags b ∨ (c.locked = false ∧ b = [3]) ∨ w.Objects c i b
    | .show v .. => ∃ tags : Bytes, b = 5 :: pack (v.map (pt i)) ++ tags ∧ tags.length = 32 * (c.members.length - 1)
    | .tell v _ => if c.task.kind = .reshare then w.Gives c i b else b = 10 :: pack (v.map (pt i))
    | .store .. => b = [7] ∨ w.Certifies c M i b
    | _ => True
  | _ => True
/-- The coordinator stands at the node `M`. -/
structure Node (c : Lead) (M : Plan Two) : Prop where
  (plan : c.plan = M.map Prod.snd) (low : (M.map Prod.fst).Low c.batch.f) (gram : Gram w.x c.locked M)
  (sums : ∀ v k, M = .sum v k → c.sums.length = v.length) (first : c.mode = .answers → tagOf M ∈ [0, 2] ∧ c.log.length = 3 ∧ c.objections ≠ [])
  (zero : c.locked = false → c.shown = 0)
/-- The last message passed on tags. With other bytes in their place it still leads from `A` to the present node, and with `T`
signatures on the noted statements no member lacks proofs. -/
def Mends (c : Lead) (M : Plan Two) (A : ℕ → Member → Prop) : Prop := ∀ i ∈ c.members, i ∉ w.C → ∀ e ∈ c.log.getLast?,
  let m (tail : Bytes) := e.common ++ (e.own.getD (c.members.idxOf i) []).take c.vouched.2.2 ++ tail
  (∀ tail, w.Step i (A i) (m tail) (w.At c M i) (w.Good c M i) (w.Certifies c M i)) ∧
  ∀ g : List (ℕ × Bytes), (g.map (·.1)).Sublist (c.vouched.2.1.map (·.1)) → c.task.who.T ≤ g.length →
    (∀ a ∈ g, a.2.length = sigBytes ∧ ∃ y, (a.1, y) ∈ c.vouched.2.1 ∧ c.task.who.signed w.O a.1 "gyre/statement" y a.2) →
    ∀ y coins err, A i (bare y) → w.take i coins y (m (putParties (g.map (·.1)) ++ g.flatMap (·.2))) = .error err →
      err ≠ .tooFew ∧ err ≠ .notApproved
/-- The form of the coordinator, its node, and what the set `A` before the last message must meet. -/
structure Shape (c : Lead) (M : Plan Two) (A : ℕ → Member → Prop) : Prop where
  (task : c.task = w.x) (tidy : Tidy w.O c False (Asked c) (c.locked = true)) (live : c.mode ≠ .over)
  (node : c.mode = .running ∨ c.mode = .answers → w.Node c M) (free : c.mode ≠ .running → c.locked = false)
  (blank : c.mode = .dealing → c.shown = 0) (statements : ∀ a ∈ c.vouched.2.1, a.2.length = 64)
  (mends : c.vouched.1 + 1 = c.log.length → ¬ Waits c → c.mode ≠ .dealing → w.Mends c M A)
  (idle : Asked c → ∃ M₀, w.Node (struck c) M₀ ∧ Waits (struck c) ∧ ∀ i ∈ c.members, i ∉ w.C → ∀ z, A i z → w.At (struck c) M₀ i z)
/-- The notes on deliveries and the batch stay, and so do the old messages. -/
structure Keeps (d d' : Lead) : Prop where
  (batch : d'.batch = d.batch) (members : d'.members.Sublist d.members) (seen : d'.seen = d.seen) (sent : d'.sent = d.sent)
  (away : d'.away = d.away) (behind : d'.behind = d.behind) (side : d'.side = .none) (old : ∀ k < d.log.length, ∀ i, msg d' k i = msg d k i)
/-- What a handler does: the book stays fair, and the batch ends, or a message goes out, or the batch comes to wait. -/
def Moves (d : Lead) (M : Plan Two) (d' : Lead) : Prop := d'.book.Fair w.C w.x ∧ (d'.mode = .over ∨ ∃ M', Keeps d d' ∧
  ((d'.log.length = d.log.length + 1 ∧ w.Shape d' M' (w.At d M) ∧ ∀ i ∈ d'.members, i ∉ w.C →
      w.Step i (w.At d M i) (msg d' d.log.length i) (w.At d' M' i) (w.Good d' M' i) (w.Certifies d' M' i)) ∨
    d'.log.length = d.log.length ∧ Waits d' ∧ w.Shape d' M' (fun _ _ => True) ∧ ∀ i ∈ d'.members, i ∉ w.C → ∀ z, w.At d M i z → w.At d' M' i z))
/-- What a handler of the answers `a` starts from. -/
structure Takes (d : Lead) (M : Plan Two) (a : Answers) : Prop where
  (task : d.task = w.x) (sorted : Sorted w.O d a False (Asked d) (d.locked = true)) (fair : d.book.Fair w.C w.x)
  (node : d.mode = .running ∨ d.mode = .answers → w.Node d M) (free : d.mode ≠ .running → d.locked = false)
  (blank : d.mode = .dealing → d.shown = 0) (statements : ∀ a ∈ d.vouched.2.1, a.2.length = 64)
  (good : ∀ y ∈ a, y.1 ∉ w.C → w.Good d M y.1 y.2)
end World
variable {w : World}
theorem length_vouch (hO : Sound w.O) {y : Member} {r : Run} (nd : r.members.Nodup) (hi : y.me ∈ r.members) (hg : r.got.length = r.members.length)
    (kind body) : (y.vouch w.O r kind body).1.length = 32 * (r.members.length - 1) := by
  unfold Member.vouch
  dsimp only
  rw [length_flatMap_const _ 32 _ fun _ _ => hO.short.2.2.2.2.2.2.2 .., ← filter_ne_length nd hi, Nat.add_sub_cancel]
  conv_rhs => rw [← List.map_fst_zip (l₂ := r.got) hg.ge, List.filter_map, List.length_map]
  rfl
/-- An echo or a vote of a member has the form of tags. -/
theorem echo_tags (hO : Sound w.O) {c : Lead} {y : Member} {r : Run} (nd : c.members.Nodup) (hi : y.me ∈ c.members) (h1 : r.members = c.members)
    (h2 : r.got.length = c.members.length) (kind) : c.Tags (y.echo w.O r kind).1 :=
  ⟨rfl, by rw [← h1] at nd hi h2 ⊢; exact (congrArg (· + 1) (length_vouch hO nd hi h2 kind _)).trans (Nat.add_comm ..)⟩
end Gyre.Party.Naming
