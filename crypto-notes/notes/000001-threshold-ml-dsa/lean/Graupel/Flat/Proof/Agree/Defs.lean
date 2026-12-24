import Graupel.Flat.Proof.Seals.Chain
import Graupel.Proof.CommitGuard
/-! # Flat Graupel, from pads to sums: the joint state of both games, one joint step, and the invariant -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
open Graupel.Proof
open Graupel.Proof.Hops.Core (muOf)
variable {E : Evaluator}

/-- The step of an attempt at which a value is sent. -/
def Masked.rank : Masked → ℕ | .w => 1 | .key => 2 | .value => 3 | _ => 4
def Lot.size : Lot → ℕ | .sealed _ t _ => t.extra + 1 | _ => 0
namespace Agree
/-- The fixed data of a run: the tables of all oracles and the dealer's output. -/
structure Ground (E : Evaluator) where
  (F : Primitives E) (T N : ℕ) (C : Finset Party) (g : (z : Cells) → z.Ans) (d : Dealt)
/-- All that one party has sent on one attempt. The fields of steps above rank are not read. -/
structure Story (E : Evaluator) where
  (rank n : ℕ) (t : Task) (L : ByParty Digest) (x : Place E) (first : Context) (μ : Bytes) (W : Rounded)
  (second : Context) (r : Report) (o : Pick) (m : Mark)
abbrev Input := (Masked × Context) × Finset Party
abbrev Held := Sums.Kept (Vec 5 Fq)
abbrev Box := Sums.Tries (Vec 5 Fq)
structure World (E : Evaluator) extends Late where
  (log : Record E) (closed : List (Party × Finset Party × Mark)) (asked : List Input) (memo : Input → Party → Option Pads)
  (t : Box) (read : List PrfCall) (story : Party → Name → Option (Story E))

namespace Story
def start (n : ℕ) (t : Task) (L : ByParty Digest) (x : Place E) : Story E :=
  ⟨1, n, t, L, x, x.first, [], 0, x.first, 0, 0, ⟨0, ∅, [], x.first, x.first, x.streams, 0, 0, 0⟩⟩
variable (S : Story E)
def opens (c : Context) (μ : Bytes) (W : Rounded) : Story E := { S with rank := 2, first := c, μ := μ, W := W }
def tells (c : Context) (r : Report) (o : Pick) : Story E := { S with rank := 3, second := c, r := r, o := o }
def closes (m : Mark) : Story E := { S with rank := 4, m := m }
def ctx : Masked → Context
  | .w => S.x.first | .key => S.first | .value => S.second | .lock => S.m.lock | .response => S.m.response
def phase : Phase E := match S.rank with
  | 1 => .fixed S.x | 2 => .opened S.x S.first.view S.μ S.W | 3 => .told S.x S.first.view S.second.view S.μ S.r S.o
  | _ => .over
end Story

namespace Ground
variable (G : Ground E)
abbrev table : Table := G.d.table
abbrev draws (c : PrfCall) : c.Ans := G.g (.inl c)
abbrev top (z : Top) : z.Ans := G.g (.inr (.inl z))
abbrev own (z : Commit.Own seals) : z.Ans := G.g (.inr (.inr z))
abbrev tid (t : Task) : Digest := taskId G.F G.T G.N G.table t
abbrev mu (msg : Bytes) : Bytes := muOf (shakeAt G.top) G.table.pk msg
abbrev steer (μ : Bytes) (W : Rounded) (r : Report) : Option Pick := pickAt G.top G.table μ (unmasked G.table.wMatrix W r.key)

/-! ## The values of one party -/
def mats (τ : Name) (id c : Seed) (r : Report) (v : Fin P4) : (Fin 4 → LockMatrix) × LastStream :=
  (fun j => G.top (.inner (.inr ⟨(τ, c), lockTag j.castSucc v⟩)), G.top (.inner (.inl (.last id τ.2.position r))))
section
variable (j : Party) (x : Place E)
def noise (m : Masked) (c : Context) (v : RQ → Fin m.size → ZQ) : Fin m.size → ℤ :=
  noisy E (G.d.origin G.C x.block x.k x.signers j) m (v (G.d.share G.C j)) (G.draws (noiseCell j x.string m c))
def y : Pair := halved (G.noise j x .w x.first (nonceValues E G.table x.block x.k x.signers j))
def onW : Vec 6 Fq := Common.image G.table.A (G.y j x)
def onKey (c : Context) : KeyShare := fun i => G.noise j x .key c (keyValues E x.block x.k x.signers j) i
def onValue (c : Context) (o : Pick) : ValueShare :=
  G.noise j x .value c (fun s => valueValues x.signers j s (E.value j G.table.toTable x.block x.k o.2)) 0
def onLock (m : Mark) : LockShare := fun π => let B := G.mats x.name x.id m.pick.1 m.report m.value
  if π.val < lockLength #x.signers then G.noise j x .lock m.lock (fun s => lockValues E x.block x.k x.signers j s B.1 B.2
    (E.products G.table x.block x.k j m.pick.2 m.report m.value)) π else 0
def onZ (m : Mark) : ResponseShare := fun i => (2 ^ 8 * (modq (G.y j x).1 i).val : ℕ) +
  G.noise j x .response m.response (fun s => responseValues E G.table x.block x.k x.signers j s m.pick.2) i
end
def val (k : Party) (S : Story E) : (m : Masked) → m.Pad
  | .w => G.onW k S.x | .key => G.onKey k S.x S.first | .value => G.onValue k S.x S.second S.o
  | .lock => G.onLock k S.x S.m | .response => G.onZ k S.x S.m

/-! ## The sums -/
def total (x : Sums.Fix) (b : E.Block) (m : Masked) (c : Context) (v : Party → RQ → Fin m.size → ZQ) : Fin m.size → ℤ :=
  ∑ k ∈ x.signers \ G.C, noisy E (G.d.origin G.C b x.k x.signers k) m (v k (G.d.share G.C k))
    (G.draws (noiseCell k (x.strings k) m c))
def cells (x : Sums.Fix) (m : Masked) (c : Context) : List PrfCall :=
  (List.ofFn fun a => let k := honest G.C x.signers a; noiseCell k (x.strings k) m c).reverse
abbrev block (x : Sums.Fix) (α : Streams) : E.Block := Sums.block E G.C G.table x α
def shown (x : Sums.Fix) (α : Streams) : Vec 6 Fq × Vec 5 Fq :=
  let y := halved (G.total x (G.block x α) .w ⟨x.τ.1, x.τ.2, 0⟩ (nonceValues E G.table (G.block x α) x.k x.signers))
  (Common.image G.table.A y, modq y.1)
variable (h : Held)
def keyed (c : Context) : KeyShare := fun i =>
  G.total h.x (G.block h.x h.α) .key c (keyValues E (G.block h.x h.α) h.x.k h.x.signers) i
def told (c : Context) (o : Pick) : ValueShare := G.total h.x (G.block h.x h.α) .value c (fun j s => valueValues h.x.signers j s
  (E.value (Sums.lead G.C h.x.signers) G.table.toTable (G.block h.x h.α) h.x.k o.2)) 0
def locked (m : Mark) : LockShare := fun π => let B := G.mats h.x.τ h.id m.pick.1 m.report m.value
  if π.val < lockLength #h.x.signers then G.total h.x (G.block h.x h.α) .lock m.lock (fun j s =>
    lockValues E (G.block h.x h.α) h.x.k h.x.signers j s B.1 B.2 (E.products G.table (G.block h.x h.α) h.x.k (Sums.lead G.C h.x.signers) m.pick.2 m.report m.value)) π else 0
def answered (m : Mark) : ResponseShare := fun i => (2 ^ 8 * (h.y i).val : ℕ) +
  G.total h.x (G.block h.x h.α) .response m.response (fun j s =>
    responseValues E G.table (G.block h.x h.α) h.x.k h.x.signers j s m.pick.2) i
/-- The place of the signer k in the attempt that h keeps. -/
def member (k : Party) : Place E := ⟨h.x.signers, h.x.strings k, h.x.τ, h.id, h.α, G.block h.x h.α⟩

/-! ## Pieces, coins and blocks -/
def look (ℓ : Commit.State seals) (st : Digest × Party) (c : Digest) : Digest :=
  if h : ∃ y h, ℓ.stage h = .opened st (c, y) then h.choose else G.own (.inr (st, c))
/-- The piece under the commitment c can no longer change. -/
def Firm (ℓ : Commit.State seals) (st : Digest × Party) (c : Digest) : Prop :=
  st.2 ∈ G.C ∨ ¬ ℓ.Waits st c ∧ ((st, c) ∈ ℓ.named ∨ ∃ h y, ℓ.stage h = .opened st (c, y))
def coin (ℓ : Commit.State seals) (t : Task) (L : ByParty Digest) : Digest :=
  G.top (.label (.coin (G.tid t) L (t.signers.sort.map fun k => G.look ℓ (G.tid t, k) ((L k).getD 0))))
def named (coin : Digest) (b : Fin 8) : Seed × Streams :=
  (G.top (.label (.blockId coin b)), G.top (.label (.streams (G.top (.label (.blockId coin b))))))
def batch (ℓ : Commit.State seals) (j : Party) (t : Task) (tid : Digest) (L : ByParty Digest) : Signer.Batch :=
  let y k := if k ∈ t.signers.erase j then G.look ℓ (tid, k) ((L k).getD 0) else 0
  ⟨tid, L, (t.signers.sort.filter (· < j)).map y, (t.signers.sort.filter (j < ·)).map y, t.extra⟩
def made (x : Signer.Batch) (u : Digest) : List (Seed × Streams) := List.ofFn fun b : Fin (x.extra + 1) =>
  G.named (G.top (.label (.coin x.tid x.commitments (x.pre ++ u :: x.post)))) (b.castLE x.extra.2)

/-! ## One joint step -/
variable (w : World E)
def noted (x : Op E) (r : x.Reply) : World E := { w with log := w.log.note G.top G.table x r }
def revealed (j : Party) (t : Task) (tid : Digest) (L : ByParty Digest) (ℓ : Commit.State seals) (u : Digest) : World E :=
  if ∀ k ∈ (t.signers \ G.C).erase j, (t, L, k) ∈ w.shown then
    { w with lots := ℓ, shown := (t, L, j) :: w.shown, base := update w.base t (update (w.base t) L w.made)
             made := w.made + t.extra + 1, t := { w.t with blocks := w.t.blocks ++ G.made (G.batch w.lots j t tid L) u } }
  else { w with lots := ℓ, shown := (t, L, j) :: w.shown }
section
variable (j : Party) (x : Place E) (m : Masked) (c : Context)
abbrev Last : Prop := w.Last G.C j x m c
/-- The pad of the last honest signer. -/
def rest : Pads := -∑ k ∈ (x.signers \ G.C).erase j, (w.memo ((m, c), x.signers) k).getD 0
def Due : Prop := j ∈ x.signers \ G.C ∧ w.memo ((m, c), x.signers) j = none ∧
  ∀ k ∈ (x.signers \ G.C).erase j, (w.memo ((m, c), x.signers) k).isSome ↔ (w.sent m c k).isSome
/-- The sum from below, less the values sent, is the value v under the last pad. -/
def Fits (v sum : m.Pad) : Prop :=
  sum - ∑ k ∈ (x.signers \ G.C).erase j, ((w.sent m c k).getD 0).2 = v + m.read (G.rest w j x m c)
def _root_.Graupel.Flat.Agree.World.send (v : m.Pad) (p : Pads) : World E :=
  { w with sent := update w.sent m (update (w.sent m) c (update (w.sent m c) j (some (x.string, v + m.read p))))
           asked := ((m, c), x.signers) :: w.asked
           memo := update w.memo ((m, c), x.signers) (update (w.memo ((m, c), x.signers)) j (some p)) }
end
def _root_.Graupel.Flat.Agree.World.next (j : Party) (τ : Name) (S : Option (Story E)) (t : Box) (l : List PrfCall) : World E :=
  { w with story := update w.story j (update (w.story j) τ S), t := t, read := l }
/-- The request below for the sum of w. -/
def _root_.Graupel.Flat.Agree.World.ask (j : Party) (t : Task) (L : ByParty Digest) (x : Place E) : Sums.Fix :=
  ⟨x.name, w.base t L + x.name.2 / 7, x.signers, fun k => if k = j then x.string else ((w.sent .w x.first k).getD 0).1⟩
def first (j : Party) (t : Task) (L : ByParty Digest) (x : Place E) : Held :=
  ⟨w.ask j t L x, x.id, x.streams, (G.shown (w.ask j t L x) x.streams).2⟩
/-- The state below and the list of cells move as P says at the last honest message, and else they stay. -/
def _root_.Graupel.Flat.Agree.World.Moves (last : Prop) (t : Box) (l : List PrfCall) (P : Prop) : Prop :=
  (last → P) ∧ (¬ last → t = w.t ∧ l = w.read)
/-- The rules below answer the last request of an attempt on the mark m as it stands. -/
def Closes (τ : Name) (h : Held) (m : Mark) (agreed : Prop) : Prop := m.streams = h.α ∧
  (w.t.stage τ = .told h m.μ m.report m.pick ∧ m.lock.attempt = τ.2 ∨
    ∃ W, w.t.stage τ = .opened h m.μ W ∧ m.report.Formed ∧ ¬ agreed ∧ G.steer m.μ W m.report = some m.pick)
/-- What both games need in order to answer alike. -/
def Ready : Op E → Prop
  | .ora _ | .hash _ | .test .. => True
  | .coin n .. => ∃ h, handle n = some h ∧ w.lots.stage h = .new
  | .reveal n _ t .. => (∃ h st c, handle n = some h ∧ w.lots.stage h = .sealed st c) ∧ w.t.blocks.length + t.extra < 2 ^ 64
  | .fix _ j t L x => G.Due w j x .w x.first ∧ (G.Last w j x .w x.first → let y := w.ask j t L x
      w.t.blocks[y.no]? = some (x.id, x.streams) ∧ w.t.stage x.name = .new ∧ (y.no, y.k) ∉ w.t.used ∧
      w.t.used.length < 2 ^ 60 ∧ G.T ≤ #x.signers ∧ E.passes (G.block y x.streams) ∧
      G.Fits w j x .w x.first (G.onW j x) (G.shown y x.streams).1)
  | .opens j x c .. => G.Due w j x .key c ∧ (G.Last w j x .key c →
      ∃ h, w.t.stage x.name = .fixed h ∧ G.Fits w j x .key c (G.onKey j x c) (G.keyed h c))
  | .tell j x c r o => G.Due w j x .value c ∧ (G.Last w j x .value c → ∃ h μ W, w.t.stage x.name = .opened h μ W ∧
      r.Formed ∧ G.steer μ W r = some o ∧ G.Fits w j x .value c (G.onValue j x c o) (G.told h c o))
  | .close j x m => G.Due w j x .lock m.lock ∧ G.Due w j x .response m.response ∧
      (G.Last w j x .lock m.lock → G.Last w j x .response m.response) ∧ (G.Last w j x .response m.response →
        ∃ h, G.Closes w x.name h m (G.Last w j x .lock m.lock) ∧
          (G.Last w j x .lock m.lock → G.Fits w j x .lock m.lock (G.onLock j x m) (G.locked h m)) ∧
          G.Fits w j x .response m.response (G.onZ j x m) (G.answered h m))
/-- The replies and the next joint states that can occur. -/
def Step : (x : Op E) → x.Reply → World E → Prop
  | .ora (.inl z), r, w' => r = G.top z ∧ w' = w
  | .ora (.inr _), _, w' => w' = w
  | .hash y, r, w' => r = G.F.hash y ∧ w' = G.noted w (.hash y) r
  | .coin n j t tid, r, w' => ∃ h c, handle n = some h ∧ r = some c ∧
      w' = { G.noted w (.coin n j t tid) r with lots := w.lots.sealAt h (tid, j) c }
  | .reveal n j t tid L, r, w' => ∃ h st c u o, handle n = some h ∧ w.lots.stage h = .sealed st c ∧ r = some o ∧
      w' = G.revealed (G.noted w (.reveal n j t tid L) r) j t tid L (w.lots.openAt h st (c, u) o) u
  | .test tid j c o, r, w' => ∃ ℓ, (r, ℓ) ∈ (fixed G.own (w.lots.test (Commit.factored seals) true (tid, j) c o)).support ∧
      w' = { G.noted w (.test tid j c o) r with lots := ℓ }
  | .fix n j t L x, r, w' => ∃ p b l, r = G.onW j x + Masked.read .w p ∧
      w' = ((G.noted w (.fix n j t L x) r).send j x .w x.first (G.onW j x) p).next j x.name (some (.start n t L x)) b l ∧
      w.Moves (G.Last w j x .w x.first) b l (let h := G.first w j t L x
        b = { w.t.put x.name (.fixed h) with used := (h.x.no, h.x.k) :: w.t.used } ∧ l = G.cells h.x .w x.first ++ w.read)
  | .opens j x c msg W, r, w' => ∃ p b l, r = G.onKey j x c + Masked.read .key p ∧
      w' = ((G.noted w (.opens j x c msg W) r).send j x .key c (G.onKey j x c) p).next j x.name
        ((w.story j x.name).map (·.opens c (G.mu msg) W)) b l ∧
      w.Moves (G.Last w j x .key c) b l (∃ h, w.t.stage x.name = .fixed h ∧
        b = w.t.put x.name (.opened h (G.mu msg) W) ∧ l = G.cells h.x .key c ++ w.read)
  | .tell j x c y o, r, w' => ∃ p b l, r = G.onValue j x c o + Masked.read .value p ∧
      w' = ((G.noted w (.tell j x c y o) r).send j x .value c (G.onValue j x c o) p).next j x.name
        ((w.story j x.name).map (·.tells c y o)) b l ∧
      w.Moves (G.Last w j x .value c) b l (∃ h μ W, w.t.stage x.name = .opened h μ W ∧
        b = w.t.put x.name (.told h μ y o) ∧ l = G.cells h.x .value c ++ w.read)
  | .close j x m, r, w' => ∃ p p' b l, r = (G.onLock j x m + Masked.read .lock p, G.onZ j x m + Masked.read .response p') ∧
      w' = ((({ G.noted w (.close j x m) r with closed := (j, x.signers, m) :: w.closed } : World E).send j x .lock m.lock
        (G.onLock j x m) p).send j x .response m.response (G.onZ j x m) p').next j x.name ((w.story j x.name).map (·.closes m)) b l ∧
      let agreed := G.Last w j x .lock m.lock
      w.Moves (G.Last w j x .response m.response) b l (∃ h, G.Closes w x.name h m agreed ∧
        b = { w.t.put x.name .over with closed := if agreed then m :: w.t.closed else w.t.closed } ∧
        l = G.cells h.x .response m.response ++ ((if agreed then G.cells h.x .lock m.lock else []) ++ w.read))

/-! ## The invariant -/
/-- The hashes behind the last message of party k. -/
def Closing (s : Record E) (k : Party) (x : Place E) (first second : Digest) (m : Mark) : Prop := ∃ v h,
  m.rid = x.name.1 ∧ m.streams = x.streams ∧ s.Has G.F (.request v m.attempts m.μ) first ∧
  s.Third G.F x second m.lock.view m.value ∧ m.response.view = m.lock.view ∧ m.lock.attempt = x.name.2 ∧
  m.response.attempt = x.name.2 ∧ m.response.ciphertexts = G.F.hash (.ciphertext (G.table.ctResponse m.pick.2)) ∧
  s.Has G.F (.ciphertext (E.value k G.table.toTable x.block x.k m.pick.2)) h ∧ ∃ halves, s.Has G.F (.lock h halves) m.lock.ciphertexts ∧
    ∀ n, s.Has G.F (.half (E.products G.table x.block x.k k m.pick.2 m.report m.value n).2) (halves n)
/-- What the record shows of the story S of party k. -/
structure Good (s : Record E) (k : Party) (S : Story E) : Prop where
  (pos : 0 < S.rank) (lot : s.lot S.n = .bound k S.t S.L S.x.name.1) (named : S.x.name ∈ s.named)
  born : s.Born G.F G.T G.N G.C G.top G.table k S.t S.L S.x
  first : 2 ≤ S.rank → S.first.attempt = S.x.name.2 ∧ S.first.ciphertexts = 0 ∧ s.First G.F S.x S.first.view S.μ S.W
  second : 3 ≤ S.rank → S.second.attempt = S.x.name.2 ∧ s.Second G.F G.top G.table S.x S.first.view S.second.view S.μ S.W S.r S.o ∧
    s.Has G.F (.ciphertext (E.value k G.table.toTable S.x.block S.x.k S.o.2)) S.second.ciphertexts
  third : 4 ≤ S.rank → S.m.μ = S.μ ∧ S.m.report = S.r ∧ S.m.pick = S.o ∧ G.Closing s k S.x S.first.view S.second.view S.m
/-- All honest signers have sent on the input. -/
def Full (m : Masked) (c : Context) (P : Finset Party) : Prop := ∀ k ∈ P \ G.C, (w.sent m c k).isSome
def Agreed (t : Task) (L : ByParty Digest) : Prop := (t.signers \ G.C).Nonempty ∧ ∀ k ∈ t.signers \ G.C, (t, L, k) ∈ w.shown
def Holds (h : Commit.Handle seals) : Lot → Prop
  | .free => w.lots.stage h = .new
  | .sealed j t c => w.lots.stage h = .sealed (G.tid t, j) c
  | .shown j t L | .bound j t L _ => (t, L, j) ∈ w.shown ∧ ∃ c y, L j = some c ∧ w.lots.stage h = .opened (G.tid t, j) (c, y)
def Matches (k : Party) (S : Story E) (h : Held) : Prop :=
  S.x = G.member h k ∧ h.y = (G.shown h.x h.α).2 ∧ G.Full w .w S.x.first S.x.signers
def Staged (k : Party) (S : Story E) : Sums.Stage (Vec 5 Fq) → Prop
  | .new => ¬ G.Full w .w S.x.first S.x.signers
  | .fixed h => G.Matches w k S h ∧ (2 ≤ S.rank → ¬ G.Full w .key S.first S.x.signers)
  | .opened h μ W => G.Matches w k S h ∧ 2 ≤ S.rank ∧ μ = S.μ ∧ W = S.W ∧ (3 ≤ S.rank → ¬ G.Full w .value S.second S.x.signers)
  | .told h μ r o => G.Matches w k S h ∧ 3 ≤ S.rank ∧ μ = S.μ ∧ r = S.r ∧ o = S.o
  | .over => 4 ≤ S.rank ∧ G.Full w .w S.x.first S.x.signers
def Alive : Prop := Apart G.F w.log.listed ∧ ¬ w.lots.clash
/-- The commitments to the coin, and the blocks below. -/
structure Sealed : Prop where
  apart : Commit.Apart w.lots
  sealed : ∀ h st c, w.lots.stage h = .sealed st c → st.2 ∉ G.C
  opened : ∀ h st y, w.lots.stage h = .opened st y → st.2 ∉ G.C
  lots : ∀ n h, handle n = some h → G.Holds w h (w.log.lot n)
  shown : ∀ t L k, (t, L, k) ∈ w.shown → ∃ h c y, L k = some c ∧ w.lots.stage h = .opened (G.tid t, k) (c, y)
  passed : ∀ st c y, (st, c, y) ∈ w.log.passed → G.Firm w.lots st c ∧ y = G.look w.lots st c
  cap : w.log.next ≤ 2 ^ 64
  room : w.made + ∑ n ∈ range w.log.next, (w.log.lot n).size ≤ w.log.next
  made : w.made = w.t.blocks.length
  base : ∀ t L, G.Agreed w t L → ∀ b : Fin 8, b ≤ t.extra →
    w.t.blocks[w.base t L + b]? = some (G.named (G.coin w.lots t L) b)
  bases : ∀ t L t' L' (b b' : ℕ), G.Agreed w t L → G.Agreed w t' L' → b ≤ t.extra → b' ≤ t'.extra →
    w.base t L + b = w.base t' L' + b' → t = t' ∧ L = L'
/-- The stories, the values sent and the pads. -/
structure Padded : Prop where
  phase : ∀ k τ, w.log.phase k τ = (w.story k τ).elim .new Story.phase
  good : ∀ k τ S, w.story k τ = some S → S.x.name = τ ∧ G.Good w.log k S
  did : ∀ k τ S m, w.story k τ = some S → m.rank ≤ S.rank → (w.sent m (S.ctx m) k).isSome
  sent : ∀ m c k u, w.sent m c k = some u → ∃ τ S p, w.story k τ = some S ∧ m.rank ≤ S.rank ∧ c = S.ctx m ∧
    w.memo ((m, c), S.x.signers) k = some p ∧ u = (S.x.string, G.val k S m + m.read p)
  memo : ∀ m c P k, (w.memo ((m, c), P) k).isSome → (w.sent m c k).isSome
  closed : ∀ k τ S, w.story k τ = some S → 4 ≤ S.rank → (k, S.x.signers, S.m) ∈ w.closed
/-- The state below, and the cells read. -/
structure Boxed : Prop where
  staged : ∀ k τ S, w.story k τ = some S → G.Staged w k S (w.t.stage τ)
  begun : ∀ τ, w.t.stage τ ≠ .new → ∃ k S, w.story k τ = some S
  used : ∀ u ∈ w.t.used, ∃ k τ S, w.story k τ = some S ∧ w.t.stage τ ≠ .new ∧ G.Agreed w S.t S.L ∧
    u = (w.base S.t S.L + τ.2 / 7, τ.2.position)
  count : w.t.used.length ≤ #(w.log.named.filter (w.t.stage · ≠ .new))
  closed : ∀ m ∈ w.t.closed, ∃ k P, (k, P, m) ∈ w.closed ∧ ∀ j ∈ P \ G.C, (j, P, m) ∈ w.closed
  once : w.read.Nodup
  read : ∀ z ∈ w.read, ∃ j u m k τ S, w.story k τ = some S ∧ m.rank ≤ S.rank ∧ z = noiseCell j u m (S.ctx m) ∧
    G.Full w m (S.ctx m) S.x.signers
structure Inv : Prop where
  (alive : G.Alive w) (sound : w.log.Sound G.F G.T G.N G.C G.top G.table) (sealed : G.Sealed w) (padded : G.Padded w)
  (boxed : G.Boxed w)
abbrev Allows (x : Op E) : Prop := w.log.Allows G.F G.T G.N G.C G.top G.table x
/-- The claim on one request: both games can answer it alike, and the invariant lasts while the first game is not lost. -/
def Kept (x : Op E) : Prop := G.Ready w x ∧ ∀ r w', G.Step w x r w' → G.Alive w' → G.Inv w'
def start : World E := ⟨⟨.start _, [], 0, 0, fun _ _ _ => none⟩, .start, [], [], fun _ _ => none, .start, [], fun _ _ => none⟩
end Ground
end Agree
end Graupel.Flat
