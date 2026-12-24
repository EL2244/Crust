import Seed.Statement.Member
import Seed.Statement.Game
/-! # The seed's session beside an adversarial log

Honest processes run the machine of Seed.Statement.Member. The adversary starts them, hands each its posts round by
round, shows different posts to different processes, restarts parties, corrupts them at any time and has them vote. A
party may have many processes in one attempt. All attempts have one plan, and a run is an attempt with a join list. A
process erases once, after its last post under the session's key or at any earlier time, and a second time for the
tails. Progress is not claimed.

What is ideal. Signatures: a post counts if its key signed it or was read. Digests are the objects themselves. Secrets:
the KEM is any one whose honest ciphertexts decapsulate; key seeds, coins of ciphertexts and long-term secrets are any
fixed values, which the adversary may know; and H refuses an outside call that holds the secret of its address while
that secret is hidden (in the protocol such a call is the event Hit or Guess). A process's other coins are private
uniform draws. The chain: the call fix stands for a final root, and needs T signatures alone. Streams, weights, short
keys, pads and seeds come from random oracles. A vote shows the key under any ciphertext, whether or not it fits.
Adversaries are classical.

So the bounds hold the terms Split, a false fit, the guess of a short key and the hit on a seed's head. They leave out
the protocol's terms Forge, Collide, Hit, Fail and the guesses of long-term secrets and process seeds, which
proofs/varve.md defines. Secrecy here rests on the refusal and not on the KEM. H also refuses the keys of
ciphertexts that nobody made, and exact speaks of all join lists, so a game with drawn coins pays one more guess for a
call and replaces unused coins that fail. The claims are for each run: one attempt may end with true
tables of two runs, whose seeds are unrelated, and the chain picks the root.
Pr counts all processes over the life of the deployment. Seed.Statement.SessionDigests adds the term Collide, and
Seed.Statement.SessionKem the terms Hit, Fail and the guess of long-term secrets. -/
noncomputable section
namespace Seed.Session
open Classical Finset Common
/-- The adversary's signature keys L and the types of the KEM. -/
structure Kinds where
  (L Sd Cn EK DK Ct : Type)
  [finL : Fintype L] [finEK : Fintype EK] [finCt : Fintype Ct]
attribute [instance] Kinds.finL Kinds.finEK Kinds.finCt
variable {F S U V P : Type} [Field F] (p : Setup F S U V P) (Pr : Type) (A : Kinds) (K G Col : Type) (k : ℕ)

/-- A session's signature key is a process's or the adversary's. Digests are the objects. -/
abbrev Run (F S Pr : Type) (A : Kinds) := S × (F → Option (A.EK × (Pr ⊕ A.L)))
instance : DecidableEq (Run F S Pr A) := Classical.decEq _
abbrev PartD := Option (A.Ct × Option (p.Row × (Fin k → F)))
abbrev Id := Run F S Pr A × F × (F → PartD p A k) × (F → Fin k → F)
abbrev Counted := Run F S Pr A × (F → Option (Id p Pr A k))
abbrev FileId := Counted p Pr A k × F × (F → Option (A.Ct × Pairs p))
abbrev symbols : Types where
  G := G; Col := Col; Sd := A.Sd; Cn := A.Cn; EK := A.EK; DK := A.DK; Ct := A.Ct; Vk := Pr ⊕ A.L; Key := K; K := K
  k := k; Run := Run F S Pr A; PartD := PartD p A k; Id := Id p Pr A k; Counted := Counted p Pr A k
  FileId := FileId p Pr A k; Echoed := Counted p Pr A k × (F → Option (FileId p Pr A k)); SliceD := Option (Col → F)
  Root := Table p (Run F S Pr A) A.Ct

/-- Each process has its attempt and its party's point. seed gives the key seeds of processes and parties, lasting the
long-term secrets, and coins r i j b the coins of the ciphertext from i to j in the run r, in a dealing (b = false) or a
file. base gives the KEM, the matrices, orders, decoders and layout. -/
structure Frame where
  attempt : Pr → S
  point : Pr → F
  seed : Pr ⊕ P → A.Sd
  lasting : P → K
  coins : Run F S Pr A → F → F → Bool → A.Cn
  base : Plan p (symbols p Pr A K G Col k)

variable {p Pr A K G Col k} {Y α : Type} (w : Frame p Pr A K G Col k)
/-- The coefficients of the polynomial of least degree through the points that y gives on the committee. -/
def fitted (s : S) (y : F → Option p.Row) (l : ℕ) : p.Row :=
  ∑ j ∈ dom (p := p) s y, (Lagrange.basis (dom (p := p) s y) id j).coeff l • (y j).getD 0
namespace Frame
abbrev τ (_ : Frame p Pr A K G Col k) : Types := symbols p Pr A K G Col k
def ek (a : Pr ⊕ P) : A.EK := (w.base.kem.keygen (w.seed a)).1
def decaps (a : Pr ⊕ P) (c : A.Ct) : K := w.base.kem.decaps (w.base.kem.keygen (w.seed a)).2 c
/-- The two keys of a process. -/
def keys (π : Pr) : A.EK × (Pr ⊕ A.L) := (w.ek (.inl π), .inl π)
def plan : Plan p w.τ := { w.base with
  run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, fileId := fun c h x => (c, h, x)
  echoed := Prod.mk, slice := id, root := id, longKey := fun a => w.ek (.inr a) }
/-- The honest ciphertexts from i to j in the run r, with their keys: in the dealing, to a member, and in a file. -/
def dealt (r : w.τ.Run) (i j : F) : Option (A.Ct × K) :=
  (r.2 j).map fun x => w.base.kem.encaps x.1 (w.coins r i j false)
def filed (r : w.τ.Run) (i j : F) : A.Ct × K :=
  w.base.kem.encaps (w.ek (.inr (p.party r.1 j))) (w.coins r i j true)
/-- The secret of the address (j, h): j's own at the place 0, and else the key of h's ciphertext to j. -/
def secret (r : w.τ.Run) (j h : F) : K := if h = 0 then w.lasting (p.party r.1 j) else (w.filed r h j).2

/-- The coins of the process that a run lists at a point, and the random oracles. The last two fields stand in for seeds
and tails in the second world of the secrecy game. -/
structure Draws (Y : Type) where
  part : w.τ.Run → F → p.Coin
  blind : w.τ.Run → F → Blind (F := F) w.τ
  key : w.τ.Run → V → F → F → w.τ.Key → K
  pad : w.τ.Run → (v : V) → F → F → K → p.Pair v
  stream : w.τ.Run → F → F → w.τ.Key → Point p w.τ
  weigh : w.τ.Run → F → (F → w.τ.PartD) → G
  seed : w.τ.Run → U → p.Head → Y
  freshSeed : w.τ.Run → U → Y
  freshTail : w.τ.Run → (v : V) → p.Tail v
def env (z : w.Draws Y) (π : Pr) : Env p w.τ :=
  { s := w.attempt π, me := w.point π, own := w.lasting (p.party (w.attempt π) (w.point π)), seed := w.seed (.inl π)
    vk := .inl π, dealCoins := (w.coins · (w.point π) · false), fileCoins := (w.coins · (w.point π) · true)
    part := (z.part · (w.point π)), blind := (z.blind · (w.point π))
    key := z.key, pad := z.pad, stream := z.stream, weigh := z.weigh }

inductive Call
  | hashKey (r : w.τ.Run) (v : V) (j h : F) (κ : w.τ.Key) | hashPad (r : w.τ.Run) (v : V) (j h : F) (κ : K)
  | hashStream (r : w.τ.Run) (i j : F) (κ : w.τ.Key) | hashWeigh (r : w.τ.Run) (i : F) (d : F → w.τ.PartD)
  | hashSeed (r : w.τ.Run) (u : U) (y : p.Head)
  | corrupt (a : P) | erase (π : Pr) (all : Bool) | coins (r : w.τ.Run) (i : F) | memory (π : Pr) | carry (π : Pr)
  | round (π : Pr) (x : Inbox p w.τ) | fix (t : w.τ.Root) | vote (r : w.τ.Run) (v : V) (j h : F) (c : w.τ.Ct)
  | tail (r : w.τ.Run) (v : V) | testSeed (r : w.τ.Run) (u : U) | testTail (r : w.τ.Run) (v : V)
  | tailPoint (r : w.τ.Run) (j : F) | standing (r : w.τ.Run) (j : F) | bared (π : Pr)
variable {w} (Y) in
abbrev Call.Reply : w.Call → Type
  | .hashKey .. => Option K | .hashPad _ v .. => p.Pair v | .hashStream .. => Option (Point p w.τ)
  | .hashWeigh .. => G | .hashSeed .. => Y | .corrupt _ => Unit | .erase .. => Unit
  | .coins .. => Option (p.Coin × Blind (F := F) w.τ) | .memory _ => Option (Member p w.τ)
  | .carry _ => Option ((v : V) → p.Tail v) | .round .. => Option (Post p w.τ) | .fix _ => Unit | .vote .. => Option K
  | .tail _ v => Option (p.Tail v) | .testSeed .. => Option Y | .testTail _ v => Option (p.Tail v)
  | .tailPoint .. => Option ((v : V) → p.Tail v) | .standing .. => Bool × Bool × Bool × Bool | .bared _ => Bool

/-- What the calls alone fix. wiped and cleared hold the processes that made their first and second erasure, and
exposed and exposedTail those whose party was corrupted before them, started or not. -/
structure Book where
  corrupt : Finset P := ∅
  wiped : Finset Pr := ∅
  cleared : Finset Pr := ∅
  exposed : Finset Pr := ∅
  exposedTail : Finset Pr := ∅
  votes : Finset (w.τ.Run × V × F) := ∅
  tails : Finset (w.τ.Run × V) := ∅
  seedTests : Finset (w.τ.Run × U) := ∅
  tailTests : Finset (w.τ.Run × V) := ∅
  asked : Finset (w.τ.Run × V × F × F × K) := ∅
/-- The posts that count in a run, and the listed files. -/
abbrev Record := (F → Option (Dealing (F := F) w.τ)) × (F → Option (File p w.τ))
/-- log holds each signed post, record the record of the first process of a run that got T echoes, and fixed the final
tables, each with a flag that says whether at most f parties were corrupt then. -/
structure State where
  book : w.Book := {}
  mem : Pr → Member p w.τ := fun _ => {}
  log : List (Pr × Ctx (S := S) w.τ × Body p w.τ) := []
  record : w.τ.Run → Option w.Record := fun _ => none
  fixed : List (w.τ.Root × Bool) := []

variable {w} [Fintype Pr]
variable (w) in
/-- The parties on a join list but those that it lists with the two keys of an own process outside X. -/
def exposedIn (X : Finset Pr) (r : w.τ.Run) : Finset F := {j ∈ p.committee r.1 | ∃ x ∈ r.2 j,
  ¬ ∃ π ∉ X, w.attempt π = r.1 ∧ w.point π = j ∧ x = w.keys π}
/-- A row is safe while at most f parties are exposed in its run, and fewer than T are corrupt or have voted on it. -/
def Safe (b : w.Book) (r : w.τ.Run) (v : V) (tail : Bool) : Prop :=
  #(w.exposedIn (if tail then b.exposedTail else b.exposed) r) ≤ p.f r.1 ∧ #{j ∈ p.committee r.1 |
    p.party r.1 j ∈ b.corrupt ∨ j ∈ w.exposedIn b.exposed r ∨ (r, v, j) ∈ b.votes} < p.T r.1
def Book.move (b : w.Book) : w.Call → w.Book
  | .hashPad r v j h κ => { b with asked := insert (r, v, j, h, κ) b.asked }
  | .corrupt a => { b with
      corrupt := insert a b.corrupt
      exposed := b.exposed ∪ {π ∈ b.wipedᶜ | p.party (w.attempt π) (w.point π) = a}
      exposedTail := b.exposedTail ∪ {π ∈ b.clearedᶜ | p.party (w.attempt π) (w.point π) = a} }
  | .erase π all => { b with wiped := insert π b.wiped, cleared := if all then insert π b.cleared else b.cleared }
  | .vote r v j .. => { b with votes := insert (r, v, j) b.votes }
  | .tail r v => if (r, v) ∉ b.tailTests then { b with tails := insert (r, v) b.tails } else b
  | .testSeed r u => { b with seedTests := insert (r, u) b.seedTests }
  | .testTail r v => if (r, v) ∉ b.tails then { b with tailTests := insert (r, v) b.tailTests } else b
  | _ => b
/-- A call that would leave a tested row outside the rule changes nothing. -/
def Book.step (rule : w.Book → w.τ.Run → V → Bool → Prop) (b : w.Book) (x : w.Call) : w.Book :=
  if (∀ y ∈ (b.move x).seedTests, rule (b.move x) y.1 (p.row y.2) false) ∧
    ∀ y ∈ (b.move x).tailTests, rule (b.move x) y.1 y.2 true then b.move x else b

variable (z : w.Draws Y) (σ : w.State)
/-- Party j's long-term key signed the body, or was read. -/
def Signed (s : S) (j : F) (b : Body p w.τ) : Prop := j ∈ p.committee s ∧ (p.party s j ∈ σ.book.corrupt ∨
  ∃ ρ, w.attempt ρ = s ∧ w.point ρ = j ∧ (ρ, .sid s, b) ∈ σ.log)
/-- A post of j counts for process π: a join under j's long-term key, and others under the key on π's join list. -/
def Counts (π : Pr) (j : F) (b : Body p w.τ) : Prop :=
  if (σ.mem π).last = some .join then Signed σ (w.attempt π) j b else ∃ x ∈ (σ.mem π).joins j, ∀ ρ, x.2 = .inl ρ →
    ρ ∈ σ.book.exposed ∨ (w.point ρ = j ∧ (ρ, context w.plan (w.env z π) (σ.mem π), b) ∈ σ.log)
/-- One round of a process of an uncorrupted party. After its erasure it can only sign the root. -/
def out (π : Pr) (x : Inbox p w.τ) : Out p w.τ :=
  if p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather) then
    round w.plan (w.env z π) (σ.mem π) fun j => (x j).filter fun y => Counts z σ π j y.1 else none
def step (rule : w.Book → w.τ.Run → V → Bool → Prop) : w.Call → w.State
  | .round π x => match out z σ π x with
    | some (m, y) => { σ with
        mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
        record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
          some (m.counted, m.files) else σ.record r }
    | none => σ
  | .fix t => if p.T t.s ≤ #{j ∈ p.committee t.s | Signed σ t.s j (.show t)} then { σ with fixed :=
      (t, #{j ∈ p.committee t.s | p.party t.s j ∈ σ.book.corrupt} ≤ p.f t.s) :: σ.fixed } else σ
  | x => { σ with book := σ.book.step rule x }

/-- κ is the hidden key of the stream from the member i to j: neither is exposed, and no answer has shown the coins. -/
def HidesStream (r : w.τ.Run) (i j : F) (κ : K) : Prop := (r.2 i).isSome ∧ (∃ c, w.dealt r i j = some (c, κ)) ∧
  i ∉ w.exposedIn σ.book.exposed r ∧ j ∉ w.exposedIn σ.book.exposed r ∧
  ¬ ∃ π y, w.point π = i ∧ (π, .run r, .answer y) ∈ σ.log ∧ (y j).isSome
/-- κ is the hidden secret of the address (j, h): j is not corrupt and h is not exposed. -/
def HidesKey (r : w.τ.Run) (j h : F) (κ : K) : Prop :=
  κ = w.secret r j h ∧ p.party r.1 j ∉ σ.book.corrupt ∧ h ∉ w.exposedIn σ.book.exposed r

/-! ## True values -/
/-- The point of dealer i's post d on which the process that the run lists at j said good. -/
def heldAt (r : w.τ.Run) (i : F) (d : Dealing (F := F) w.τ) (j : F) : Option p.Row :=
  ((r.2 j).bind (·.2.getLeft?)).bind fun π => if (w.attempt π, (σ.mem π).joins) = r ∧ w.point π = j then
    ((σ.mem π).held i).bind fun x => if x.1 = d then x.2 else none else none
/-- The true family of dealer i under the post d: the polynomial through these points, which truth cuts at degree f. The
cut passes through the points outside Split, and it is an honest dealer's polynomial if more than f points are held. -/
def family (r : w.τ.Run) (i : F) (d : Dealing (F := F) w.τ) : ℕ → p.Row := fitted (p := p) r.1 (heldAt σ r i d)
/-- The tail points that the process came to hold which the run lists at j. This reads the process's state alone, so it
also counts a process after its second erasure and one of a corrupt party. -/
def kept (r : w.τ.Run) (j : F) : Option ((v : V) → p.Tail v) :=
  ((r.2 j).bind (·.2.getLeft?)).bind fun π => if (w.attempt π, (σ.mem π).joins) = r ∧ w.point π = j then
    carry w.plan (w.env z π) (σ.mem π) else none
variable (r : w.τ.Run) (D : w.Record)
def truth (i x : F) : p.Row := ((D.1 i).map fun d => at' (p.f r.1) (family σ r i d) x).getD 0
/-- The point at x of the true sharings of P(j) and its mask. -/
def column (j x : F) : Pairs p := through (w.base.low (p.T r.1) (dom (p := p) r.1 D.1)) (fun i => (truth σ r D i x).1) j
/-- P_v(j). The seed hashes the head of P_v(0). -/
def value (v : V) (j : F) : p.Pad v := (column σ r D j 0 v).1
def trueTable : w.τ.Root :=
  let g := ∑ i ∈ dom (p := p) r.1 D.1, (truth σ r D i 0).2
  { s := r.1, run := r, dealers := dom (p := p) r.1 D.1, listed := dom (p := p) r.1 D.2, coin := g
    capsule := fun j h => ((D.2 h).bind (· j)).map (·.1)
    entry := fun v j h => if h = 0 then (if j ∈ dom (p := p) r.1 D.1 then
        (value σ r D v j - ((truth σ r D j 0).1 v).1, tag g ((truth σ r D j 0).1 v)) else 0) else
      let o := (((D.2 h).bind (· j)).map (·.2 v)).getD 0
      (o.1, (if j ∈ p.committee r.1 \ dom (p := p) r.1 D.1 then tag g (column σ r D j h v) else 0) - tag g o) }

/-- The key that party j derives at the place h, from a ciphertext there. -/
def derived (v : V) (j h : F) (c : Option w.τ.Ct) : K :=
  z.key r v j h (if h = 0 then w.lasting (p.party r.1 j) else
    (c.map (w.decaps (.inr (p.party r.1 j)))).getD (w.lasting (p.party r.1 j)))
/-- The answer to a call: to a round on the state before it, and to other calls on the state that they leave. The call
tailPoint shows the true points of the tails at a party that is exposed for them, kept by its process or not. The calls
standing and bared show public facts: whether j is exposed for tails, its own listed process has made its second
erasure, its party is corrupt and it keeps tails, and whether a process is exposed for tails. -/
def reply (real : Bool) (σ' : w.State) : (x : w.Call) → x.Reply Y
  | .hashKey r v j h κ => if HidesKey σ r j h κ then none else some (z.key r v j h κ)
  | .hashPad r v j h κ => z.pad r v j h κ
  | .hashStream r i j κ => if HidesStream σ r i j κ then none else some (z.stream r i j κ)
  | .hashWeigh r i d => z.weigh r i d
  | .hashSeed r u y => z.seed r u y
  | .corrupt _ => ()
  | .erase .. => ()
  | .coins r i => if i ∈ w.exposedIn σ.book.exposed r then some (z.part r i, z.blind r i) else none
  | .memory π => if π ∈ σ.book.exposed then some (σ.mem π) else none
  | .carry π => if π ∈ σ.book.exposedTail then carry w.plan (w.env z π) (σ.mem π) else none
  | .round π x => (out z σ π x).map (·.2)
  | .fix _ => ()
  | .vote r v j h c => if (r, v, j) ∈ σ'.book.votes then some (derived z r v j h (some c)) else none
  | .tail r v => (σ.record r).bind fun D => if (r, v) ∈ σ'.book.tails then some (value σ r D v 0).2 else none
  | .testSeed r u => (σ.record r).bind fun D => if (r, u) ∈ σ'.book.seedTests then
      some (if real then z.seed r u (value σ r D (p.row u) 0).1 else z.freshSeed r u) else none
  | .testTail r v => (σ.record r).bind fun D => if (r, v) ∈ σ'.book.tailTests then
      some (if real then (value σ r D v 0).2 else z.freshTail r v) else none
  | .tailPoint r j => (σ.record r).bind fun D => if j ∈ w.exposedIn σ.book.exposedTail r then
      some fun v => (column σ r D 0 j v).1.2 else none
  | .standing r j => (j ∈ w.exposedIn σ.book.exposedTail r,
      ∃ π ∈ σ.book.cleared, w.attempt π = r.1 ∧ w.point π = j ∧ r.2 j = some (w.keys π), p.party r.1 j ∈ σ.book.corrupt,
      (kept z σ r j).isSome)
  | .bared π => π ∈ σ.book.exposedTail

/-! ## The claims -/
/-- Two processes of a run with at most f exposed parties got T echoes on different records. -/
def TwoRecords : Prop := ∃ π π', w.attempt π = w.attempt π' ∧ (σ.mem π).joins = (σ.mem π').joins ∧
  #(w.exposedIn σ.book.exposed (w.attempt π, (σ.mem π).joins)) ≤ p.f (w.attempt π) ∧ (σ.mem π).passed ∧
  (σ.mem π').passed ∧ ((σ.mem π).counted, (σ.mem π).files) ≠ ((σ.mem π').counted, (σ.mem π').files)
/-- A table that became final beside at most f corrupt parties is not its run's true table. -/
def FalseTable : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ¬ ∃ D ∈ σ.record t.run, t = trueTable σ t.run D
/-- In a run with at most f exposed parties, the tails that a process keeps are not its points of the true sharing. -/
def FalseCarry : Prop := ∃ π y, carry w.plan (w.env z π) (σ.mem π) = some y ∧
  #(w.exposedIn σ.book.exposed (w.attempt π, (σ.mem π).joins)) ≤ p.f (w.attempt π) ∧
  ¬ ∃ D ∈ σ.record (w.attempt π, (σ.mem π).joins),
    ∀ v, y v = (column σ (w.attempt π, (σ.mem π).joins) D 0 (w.point π) v).1.2
/-- The points held under one post lie on no polynomial of degree f. -/
def Bent : Prop := ∃ r i d, ¬ ∃ c, ∀ j y, heldAt σ r i d j = some y → y = at' (p.f r.1) c j
/-- The coin has a value at least, a table became final beside at most f corrupt parties, and at most f parties came
to hold tails in its run. -/
def Few : Prop := 0 < p.c ∧ ∃ t, (t, true) ∈ σ.fixed ∧ #{j ∈ p.committee t.s | (kept z σ t.run j).isSome} ≤ p.f t.s
/-- Under a table that became final in this way, T fields pass on keys that H(pad; ·) was called
on, and open another value than P_v(0). -/
def OtherValue : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v signers J ks, signers ⊆ p.committee t.s ∧ #signers = p.T t.s ∧
  (∀ j ∈ signers, Table.Passes (τ := w.τ) t z.pad v j (J j) (ks j) ∧
    ∀ h ∈ J j, (t.run, v, j, h, ks j h) ∈ σ.book.asked) ∧
  ¬ ∃ D ∈ σ.record t.run, Table.opened (τ := w.τ) t z.pad v signers J ks = value σ t.run D v 0
/-- Under such a table, an uncorrupted party has no field that passes and gives P_v(j). -/
def NoField : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v, ∃ j ∈ p.committee t.s, p.party t.s j ∉ σ.book.corrupt ∧
  let ks h := derived z t.run v j h (t.capsule j h)
  ¬ ∃ D ∈ σ.record t.run, ∃ J, Table.Passes (τ := w.τ) t z.pad v j J ks ∧
    Table.read (τ := w.τ) t z.pad v j J ks = value σ t.run D v j
/-- Under such a table, some keys that a party, corrupt or not, derives pass as a field and give another value than
P_v(j). -/
def FalseField : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v, ∃ j ∈ p.committee t.s, ∃ J,
  Table.Passes (τ := w.τ) t z.pad v j J (fun h => derived z t.run v j h (t.capsule j h)) ∧ ¬ ∃ D ∈ σ.record t.run,
    Table.read (τ := w.τ) t z.pad v j J (fun h => derived z t.run v j h (t.capsule j h)) = value σ t.run D v j

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
instance : Finite (w.Draws Y) := by
  have : Finite (Point p w.τ) := inferInstance
  have : Finite w.τ.PartD := inferInstance
  have : ∀ v, Finite (K → p.Pair v) := fun _ => inferInstance
  have : ∀ v, Finite (F → F → K → p.Pair v) := fun _ => inferInstance
  have : Finite ((v : V) → F → F → K → p.Pair v) := Pi.finite
  have : Finite ((v : V) → p.Tail v) := Pi.finite
  have : Finite (w.τ.Key → K) := Pi.finite
  have : Finite (w.τ.Key → Point p w.τ) := Pi.finite
  have : Finite (w.τ.Run → V → F → F → w.τ.Key → K) := inferInstance
  have : Finite (w.τ.Run → F → F → w.τ.Key → Point p w.τ) := inferInstance
  have : Finite (w.τ.Run → F → (F → w.τ.PartD) → G) := inferInstance
  have : Finite (w.τ.Run → U → p.Head → Y) := inferInstance
  have : Finite (w.τ.Run → (v : V) → F → F → K → p.Pair v) := Pi.finite
  have : Finite (w.τ.Run → (v : V) → p.Tail v) := Pi.finite
  have : Finite (w.τ.Run → F → Blind (F := F) w.τ) := inferInstance
  have : Finite (w.τ.Run → F → p.Coin) := inferInstance
  have : Finite ((w.τ.Run → U → p.Head → Y) × (w.τ.Run → U → Y) × (w.τ.Run → (v : V) → p.Tail v)) := inferInstance
  exact .of_injective (fun z => (z.part, z.blind, z.key, z.pad, z.stream, z.weigh, z.seed, z.freshSeed, z.freshTail))
    fun a b h => by cases a; cases b; simp_all
instance : Fintype (w.Draws Y) := .ofFinite _
instance : Nonempty (w.Draws Y) := ⟨⟨0, 0, fun _ _ _ _ _ => choice ‹_›, fun _ _ _ _ _ => 0, 0, fun _ _ _ => choice ‹_›,
  fun _ _ _ => choice ‹_›, fun _ _ => choice ‹_›, 0⟩⟩
abbrev Adversary (w : Frame p Pr A K G Col k) (Y α : Type) := Prog w.Call (Call.Reply Y) α
def play (rule : w.Book → w.τ.Run → V → Bool → Prop) (real : Bool) (𝒜 : w.Adversary Y α)
    (E : α → w.Draws Y → w.State → Prop) : ℝ :=
  chance (fun z x σ => (reply z σ real (step z σ rule x) x, step z σ rule x)) {} 𝒜 E

variable (w Y)
/-- The setup is sound, two sets of T parties share f + 1, the check's matrices are η-universal, B bounds the number of
sets of f + 2 parties, honest ciphertexts to honest keys decapsulate, and orders, decoders and layout do what their
names say. -/
structure Ok (N B : ℕ) (ε η : ℝ) : Prop where
  setup : p.Ok N ε
  quorum : ∀ s, 2 * p.f s + 1 ≤ p.T s ∧ #(p.committee s) + p.f s < 2 * p.T s ∧ (#(p.committee s)).choose (p.f s + 2) ≤ B
  point : ∀ π, w.point π ∈ p.committee (w.attempt π)
  exact : ∀ r i j, (∀ ρ, w.attempt ρ = r.1 → w.point ρ = j → r.2 j = some (w.keys ρ) →
    ∀ c ∈ w.dealt r i j, w.decaps (.inl ρ) c.1 = c.2) ∧
    w.decaps (.inr (p.party r.1 j)) (w.filed r i j).1 = (w.filed r i j).2
  check : 0 ≤ η ∧ Universal w.base.check η
  streamed : ∀ s M, ∀ i ∈ M, p.f s < #M → w.base.streamed s M i ⊆ M.erase i ∧ #(w.base.streamed s M i) = p.f s
  low : ∀ n M, n ≤ #M → w.base.low n M ⊆ M ∧ #(w.base.low n M) = n
  sound : ∀ s M, Sound (p.f s) (w.base.decCoin s) ∧ Sound (p.f s) (w.base.decShown s M) ∧
    Sound (p.f s) (w.base.decCol s M)
  slots : ∀ s (l l' : Fin (p.f s + 1)), (l.val : F) = l'.val → l = l'
  flat : ∀ s, ∀ M ⊆ p.committee s, ∀ y : Entries p, (∀ v, ∀ j ∉ M, y v j = 0) →
    (∀ v, ∀ j ∈ w.base.low (p.T s) M, (y v j).1 = 0) →
    w.base.unflat s M (w.base.flat s M y) = y
/-- The term Split: l calls of H(weigh; ·), and N reads by each process. -/
def split (N B : ℕ) (η : ℝ) (l : ℕ) : ℝ := (l + Fintype.card Pr * N) * B * η
/-- One record, true values, uniqueness and completeness, under any rule for tests. n bounds the calls of H(pad; ·). -/
def Holds (N B : ℕ) (ε η : ℝ) : Prop := ∀ rule real (𝒜 : w.Adversary Y Unit) (n l : ℕ),
  𝒜.Calls (· matches .hashPad ..) n → 𝒜.Calls (· matches .hashWeigh ..) l →
    play rule real 𝒜 (fun _ _ σ => TwoRecords σ) = 0 ∧
    play rule real 𝒜 (fun _ z σ => FalseTable σ ∨ FalseCarry z σ ∨ NoField z σ ∨ TwoRecords σ ∨ Bent σ ∨ Few z σ) ≤
      split (Pr := Pr) N B η l ∧
    play rule real 𝒜 (fun _ z σ => OtherValue z σ) ≤
      (n + Fintype.card Pr * Fintype.card V * N ^ 2) * ε + split (Pr := Pr) N B η l ∧
    play rule real 𝒜 (fun _ z σ => FalseField z σ) ≤
      Fintype.card Pr * Fintype.card V * N ^ 2 * ε + split (Pr := Pr) N B η l
/-- Secrecy. The first term is Guess for short keys, and m bounds the calls of H(seed; ·). -/
def Hidden (N B : ℕ) (η : ℝ) (rule : w.Book → w.τ.Run → V → Bool → Prop) : Prop :=
  ∀ (𝒜 : w.Adversary Y Bool) (n l m : ℕ), 𝒜.Calls (· matches .hashPad ..) n → 𝒜.Calls (· matches .hashWeigh ..) l →
    𝒜.Calls (· matches .hashSeed ..) m →
      |play rule true 𝒜 (fun b _ _ => b = true) - play rule false 𝒜 (fun b _ _ => b = true)| ≤
        n / Fintype.card K + m / Fintype.card F ^ p.a + split (Pr := Pr) N B η l
def Claim : Prop := ∀ N B ε η, w.Ok N B ε η → w.Holds Y N B ε η ∧ w.Hidden Y N B η Safe
end Frame
end Seed.Session
