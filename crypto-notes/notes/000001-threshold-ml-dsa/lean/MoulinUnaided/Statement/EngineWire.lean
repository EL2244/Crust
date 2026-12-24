import MoulinUnaided.Statement.Engine
import MoulinUnaided.Statement.Encrypted
import MoulinUnaided.Statement.Tosses
import Common.Channels.Statement.Digest
/-! # The lattice engine on real messages

The network of `Moulin/Engine/Network` keeps the engine's channels ideal. Here the honest parties run the same code, and their
messages travel as the specification, specs/moulin-unaided.md, says. Round 0 lists the nonces. Round 1 adds hash commitments to the
pieces of four tosses. An echo carries the opening and one tag for each receiver, on the running digest. Dealt points go
under Encrypt, and the coordinator returns a sum. A toss is `G` at the total of the pieces, and the total of toss 2 in a key
generation or resharing is the seed from which `G` gives the escrow matrices of later sessions. The PRF and the hash are any
functions, and `G` is a random oracle with classical calls. Corruption is static.

*Ideal here:* a nonce is the number of its run, which nobody lists before the run starts. Two honest parties share a uniform
key for each key name, and the adversary names at any time the key that an honest party uses with a corrupt one. Coins are
fresh, and a stream is read as uniform values. The constant elements of the reference string are drawn at the start. The
matrices of a seed serve all parties once `i₀` has read the toss, where the specification stores the seed with the share and
echoes it to new parties. The outputs of all honest parties enter the later protocol when `i₀` passes the last echo.
*More than the protocol gives:* a call that fails a test of the channel code may come again, as may a refused final call, a task may cite any seed of its committee, each echo
has tags for all parties of the session, and one call of `G` gives all streams of a toss or all matrices of a seed.
*Differences:* the name of a session enters `G` whole and not hashed, the digest and the hash of the rest of a reply read all fields of a reply, also those that its round does not use, so the term for collisions is 1 for a hash that skips them, as the specified one does, and
a run makes its first draws when it starts. One committee generates the key. A new party of a resharing starts only on a task whose seed has been read, which
the specification does not test. The coordinator returns the sum of the
ciphertexts, which the receiver forms itself in the specification. The caps on runs and on sessions that deal are kept by refusals that read the corrupt set, as in the
network, so they are devices of the game and no code of a party.
*Left out:* the pads of openings, the zero-share under the pad of the key step, which the adversary names here and
`EngineOuter` adds, ranges of values (C3), the making of keys, running time, and quantum calls of `G`. `WireKeys` and `Exchanges` make
the keys of the later rounds alone, and `MadeKeys` makes those of all rounds. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open Moulin (Fp)
open MoulinUnaided.Engine (Rest)
open MoulinUnaided.Engine.Shared (Naming noStr)
variable {G : Setup} {α β : Type}

/-! ## Names, views and primitives -/
instance : NeZero pieces := ⟨by unfold pieces; positivity⟩
/-- The task with the nonces of round 0. -/
abbrev Name (G : Setup) := Task G × (Party G → ℕ ⊕ ℕ)
def nameOf (d : Digest G) : Name G := (d.1, d.2.getLast?.elim (fun _ => .inr 0) (·.nonces))
/-- An escrow matrix, and the 128 matrices of one seed. -/
abbrev Matrix := Fin 32 → Fin 6 → O
abbrev Matrices := Fin 128 → Matrix
def matrix : PMF Matrix := distM 0 (family fun _ => family fun _ => elt 16 (below Q0))
/-- The input of a stream: an echo with its sender, receiver, view and value, or an encryption. -/
abbrev Input (G : Setup) (D S : Type) := Echo × Party G × Party G × D × List ℕ ⊕ S × Party G × Party G
/-- The PRF with its keys and tags, the hash of names, digests and the rest of a reply, and the encoding of a piece in the
group of pads, which is exclusive or on 64 bytes in the specification. -/
structure Suite (G : Setup) : Type 1 where
  (K Tag W : Type) [finK : Fintype K] [neK : Inhabited K] [finT : Fintype Tag] [neT : Inhabited Tag]
  [addW : AddCommGroup W] [finW : Fintype W] (enc : Piece ≃ W)
  (hash : (Name G ⊕ Piece × Common G) ⊕ Common G → Piece) (F : K → Input G Piece Piece → Tag × Dealt)
attribute [instance] Suite.finK Suite.neK Suite.finT Suite.neT Suite.addW Suite.finW
variable (Γ : Suite G)
/-- The handle that an old party puts in a reply: in a resharing the hash of the reply, for the digest of new parties. -/
def Suite.fill (t : Task G) (r : Common G) : Common G :=
  { r with handle := match t.kind with | .hand .. => Γ.hash (.inr r) | _ => r.handle }
def bare (r : Common G) : Common G := { r with handle := 0 }
/-- What the tag between two parties covers: all common parts between old parties, and else what a new party reads. -/
def between (i j : Party G) (d : Digest G) : Digest G := if i ∈ d.1.old ∧ j ∈ d.1.old then (d.1, d.2.map bare) else d.near
/-- What enters the running digest, which old and new parties share. -/
def Suite.marked (i j : Party G) (d : Digest G) : Digest G :=
  if i ∈ d.1.old ∧ j ∈ d.1.old then Digest.near (d.1, d.2.map (Γ.fill d.1)) else d
/-- The input that the PRF reads. -/
def Suite.hashed : Input G (Digest G) (Name G) → Input G Piece Piece
  | .inl (e, i, j, d, x) => .inl (e, i, j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2, x)
  | .inr (s, i, j) => .inr (Γ.hash (.inl (.inl s)), i, j)
/-- A pair uses the key of the stored share, or the key that it made in this session. -/
abbrev KeyName (G : Setup) := ℕ × ℕ ⊕ Name G
def keyOf (s : Name G) (i j : Party G) : KeyName G := match s.1.kind with
  | .batch _ home no _ => .inl (home, no)
  | .hand P home no _ => if i ∈ P ∧ j ∈ P then .inl (home, no) else .inr s
  | .make _ => .inr s
abbrev Handle (G : Setup) := KeyName G × Party G × Party G
def handle : Input G (Digest G) (Name G) → Handle G
  | .inl (_, i, j, d, _) => (keyOf (nameOf d) i j, min i j, max i j)
  | .inr (s, i, j) => (keyOf s i j, min i j, max i j)
def Echo.number : Echo → ℕ | .one => 0 | .two => 1 | .three => 2 | .four => 3 | .final => 4
/-- The holders of pieces, of whom a task has 128 at most. -/
def holders (s : Name G × Echo) : Finset (Party G) := if #(s.2.pieces s.1.1) ≤ 128 then s.2.pieces s.1.1 else ∅
/-- The four tosses. A view lists the commitments in the reply to round 1. The first honest party is late in tosses 1 to 3,
and all honest receivers are late in toss 4. Toss 2 of a key generation or resharing is seeded. -/
@[reducible] def Suite.plan : Tosses.Plan where
  S := Name G × Echo
  Id := Party G
  κ := Digest G
  M := Piece
  W := Γ.W
  Rnd := Piece
  Fp := Piece
  V := Coins G × Coin
  U := Matrices
  enc := Γ.enc
  μ := unif _
  ν := each 128 fun _ => matrix
  who := holders
  late s := {j ∈ holders s | if s.2 = .four then j ∉ G.C else (honest s.1.1.old).head? = some j}
  seeded s := s.2 = .two ∧ s.1.1.to.isSome
  list s d j := let l := d.2.getLast?.elim [] (·.aux j); let k := 2 * Echo.number s.2
    (l.getD k 0, Γ.enc (l.getD (k + 1) 0))
  N := 128
  few s := by unfold holders; split_ifs <;> simp [*]
  among _ := filter_subset _ _

/-- What the channel code of an honest party `i` does, and the naming of a key by the adversary. -/
inductive Prim
  | tag (e : Echo) (i j : Party G) (d : Digest G) (x : List ℕ) | test (e : Echo) (j i : Party G) (d : Digest G) (x : List ℕ) (t : Γ.Tag)
  | encrypt (s : Name G) (i j : Party G) (m : Dealt) | receive (s : Name G) (i : Party G) (sum : Dealt)
  | toss (x : Tosses.Call Γ.plan) | key (n : KeyName G) (i j : Party G) (k : Γ.K)
abbrev Prim.Ans : Prim Γ → Type
  | .tag .. => Γ.Tag | .test .. => Prop | .encrypt .. | .receive .. => Dealt | .toss x => x.Ans | .key .. => Unit
/-- The keys that the adversary named for pairs with a corrupt party. -/
abbrev Named := KeyName G → Party G → Party G → Γ.K
variable {Γ}
def Named.set (k : Named Γ) (n : KeyName G) (i j : Party G) (y : Γ.K) : Named Γ := update k n (update (k n) i (update (k n i) j y))
/-- The stream that honest `i` reads with the corrupt peer `c`. -/
def Named.read (k : Named Γ) (i c : Party G) (x : Input G (Digest G) (Name G)) : Γ.Tag × Dealt :=
  Γ.F (k (handle x).1 i c) (Γ.hashed x)
/-- Programs that leave the streams of honest pairs open. -/
abbrev Streams (Γ : Suite G) := Prog (Handle G × Input G (Digest G) (Name G)) fun _ => Γ.Tag × Dealt
def stream (k : Named Γ) (i peer : Party G) (x : Input G (Digest G) (Name G)) : Streams Γ (Γ.Tag × Dealt) :=
  if peer ∈ G.C then pure (k.read i peer x) else call (handle x, x)
/-- **The real primitives.** -/
def primitives : (x : Prim Γ) → Named Γ × Tosses.State Γ.plan → Streams Γ (x.Ans × Named Γ × Tosses.State Γ.plan)
  | .tag e i j d x, z => (·.1, z) <$> stream z.1 i j (.inl (e, i, j, between i j d, x))
  | .test e j i d x t, z => (·.1 = t, z) <$> stream z.1 i j (.inl (e, j, i, between j i d, x))
  | .encrypt s i j m, z => (m + ·.2, z) <$> stream z.1 i j (.inr (s, i, j))
  | .receive s i sum, z => (fun l => (sum - l.sum, z)) <$>
      ((s.1.old.erase i).sort (· ≤ ·)).mapM fun j => (·.2) <$> stream z.1 i j (.inr (s, j, i))
  | .toss x, z => (fun r => (r.1, z.1, r.2)) <$> sample (Tosses.host true x z.2)
  | .key n i j k, z => pure ((), z.1.set n i j k, z.2)

/-! ## The parties' own code -/
variable (F : Face G)
/-- A message before the channels: its fields, the echo that it carries, and the points that it deals. -/
structure Said (G : Setup) where (body : Body G) (echo : Option Echo) (dealing : Party G → Dealt)
/-- The channel code starts a run on the matrices `W`, moves it on by a reply with the toss `v` and the received sum `y`, and
lets a session pass. -/
inductive Op | base (x : F.Q) | look | start (j : Party G) (t : Task G) (W : Party G → Matrix)
  | step (c : ℕ) (r : Common G) (held : Fin 192 → Cell → Fp) (v : Coins G × Coin) (y : Dealt) | pass (c : ℕ) (v : F.W)
abbrev Op.Ans : Op F → Type
  | .base x => Option (F.R x) | .look => List (Party G × Digest G × Option Echo) | .start .. | .step .. => Option (Said G)
  | .pass .. => Option F.T
/-- The runs, the sessions that passed, and the point that each run dealt to itself. -/
structure Parties (G : Setup) where (runs : List (Run G)) (passed : List ℕ) (own : ℕ → Dealt)
variable {F} (ρ : Rules G) (s : Crs G)
/-- Runs a step of the engine's model on the runs alone, and reads the message of run `c` of party `i`. -/
def Parties.run (h : Parties G) (c : ℕ) (i : Party G) (p : World G → Mid F (Seen G × World G)) : Mid F (Option (Said G) × Parties G) :=
  (fun r => let τ := r.2.tags.head?; let y (j : Party G) := τ.elim 0 (·.dealing (some j))
    (r.1.map fun m => ⟨m.1, τ.map (·.echo), y⟩, ⟨r.2.runs, h.passed, update h.own c (y i)⟩)) <$> p ⟨h.runs, [], [], []⟩
def parties : (x : Op F) → Parties G → Mid F (x.Ans × Parties G)
  | .base x, h => (·.1, h) <$> answer ρ s (real ρ s) (.base x) ⟨[], [], [], []⟩
  | .look, h => pure (h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), h)
  | .start j t W, h => h.run h.runs.length j (answer ρ { s with W := W } (real ρ s) (.start j t))
  | .step c r held v y, h => do
    let some a := h.runs[c]? | pure (none, h)
    let some (e, k) := a.wait | pure (none, h)
    let given := if e = some .one then if a.party ∈ a.dg.1.new then y + (if a.party ∈ a.dg.1.old then h.own c else 0) else 0 else a.given
    let coin := if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0)
    h.run c a.party fun w => w.settle (real ρ s) c { a with dg := (a.dg.1, r :: a.dg.2), given := given }
      (k ⟨r.body, held, given, coin, if e = some .four then v.2 else 0, none⟩)
  | .pass c v, h => do
    let some a := h.runs[c]? | pure (none, h)
    if a.Leads ∧ a.kept.isSome ∧ c ∉ h.passed then
      (fun r => (r, if r.isSome then { h with passed := c :: h.passed } else h)) <$> (real ρ s).pass ⟨h.runs, [], [], []⟩ c a v
    else pure (none, h)

/-! ## The channel code -/
/-- The adversary starts a run, lists the nonces, replies with the sum of the ciphertexts and the tags, hands the last echo
to `i₀`, calls `G` and names keys. -/
inductive Move (F : Face G) (Γ : Suite G)
  | base (x : F.Q) | start (j : Party G) (t : Task G) | begin (c : ℕ) (nonces : Party G → ℕ ⊕ ℕ)
  | reply (c : ℕ) (r : Common G) (held : Fin 192 → Cell → Fp) (sum : Dealt) (tags : Party G → Γ.Tag)
  | pass (c : ℕ) (v : F.W) (tags : Party G → Γ.Tag) | G (x : Tosses.Hash Γ.plan) | key (n : KeyName G) (i j : Party G) (k : Γ.K)
/-- The engine's fields, the listed commitments or opening, the tags and the ciphertexts. -/
structure Message (Γ : Suite G) where (body : Body G) (listed : List ℕ) (tags : List Γ.Tag) (sealed : List Dealt)
abbrev Move.Reply : Move F Γ → Type
  | .base x => Option (F.R x) | .start .. => Bool | .begin .. | .reply .. => Option (Message Γ) | .pass .. => Option F.T
  | .G x => x.Ans | .key .. => Unit
/-- For each run its nonces, its first message and its last listed entry, and the matrices of each seed. -/
structure Desk (G : Setup) where
  (nonces : ℕ → Option (Party G → ℕ ⊕ ℕ)) (first : ℕ → Body G) (listed : ℕ → List ℕ) (seeded : ℕ × ℕ → Option Matrices)
/-- The committee that generates the key, and the cap on starts of key generations and resharings at their first honest party, failed ones included. -/
structure Limits where (first tries : ℕ)
abbrev Code (F : Face G) (Γ : Suite G) := Prog (Op F ⊕ Prim Γ) (Two (Op.Ans F) (Prim.Ans Γ))
def op (x : Op F) : Code F Γ x.Ans := .ask (.inl x) .ret
def prim (x : Prim Γ) : Code F Γ x.Ans := .ask (.inr x) .ret
/-- The runs of `i₀` in the list that deal shares. -/
def earlier (l : List (Party G × Digest G × Option Echo)) : ℕ :=
  l.countP fun y => (honest y.2.1.1.old).head? = some y.1 ∧ y.2.1.1.to.isSome
/-- The view on which a toss opens. -/
def view (e : Echo) (d : Digest G) : Digest G := if e = .four then d.near else d
/-- C4: each sender's tag fits the digest of `i` and the listed value. -/
def tested (i : Party G) (e : Echo) (d : Digest G) (x : Party G → List ℕ) (tags : Party G → Γ.Tag) : Code F Γ Prop :=
  (∀ ok ∈ ·, ok) <$> (((e.senders d.1).erase i).sort (· ≤ ·)).mapM fun j => prim (.test e j i d (x j) (tags j))
/-- The value of a toss with the matrices of its seed, and the empty one. -/
abbrev Value (G : Setup) := (Coins G × Coin) × Matrices
def Value.none : Value G := (((0, 0, 1, 0), 0), 0)
/-- C5 and the toss, on the listed openings. -/
def readToss (e : Echo) (d : Digest G) (r : Common G) : Code F Γ (Option (Value G)) :=
  prim (.toss (.read (nameOf d, e) (view e d) fun j => (((r.aux j).headD 0 : ℕ) : Piece)))
/-- The tags, then C5 and the toss, then the dealt points. -/
def hear (i : Party G) (d : Digest G) (r : Common G) (sum : Dealt) (tags : Party G → Γ.Tag) :
    Option Echo → Code F Γ (Option (Value G × Dealt))
  | none => pure (some (.none, 0))
  | some e => do
    if ← tested i e d r.aux tags then
      let some v ← if e = .four ∨ i ∈ d.1.old then readToss e d r else pure (some .none) | pure none
      pure (some (v, ← if e = .one ∧ i ∈ d.1.new then prim (.receive (nameOf d) i sum) else pure 0))
    else pure none
/-- The opening, the tags and the ciphertexts that go with a message. -/
def emit (i : Party G) (d : Digest G) (m : Said G) : Code F Γ (Message Γ) := match m.echo with
  | none => pure ⟨m.body, [], [], []⟩
  | some e => do
    let x ← if e ≠ .final ∧ i ∈ e.pieces d.1 then ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e) i (view e d))) else pure []
    let tags ← (((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM fun j => prim (.tag e i j d x)
    pure ⟨m.body, x, tags, ← if e = .one ∧ i ∈ d.1.old then
      ((d.1.new.erase i).sort (· ≤ ·)).mapM fun j => prim (.encrypt (nameOf d) i j (m.dealing j)) else pure []⟩
variable (L : Limits) (W₀ : Party G → Matrix)
/-- The escrow matrices of a task: the constants `W₀` in key generation, and else those of the seed that the task cites. -/
def Desk.matrices (w : Desk G) (t : Task G) : Option (Party G → Matrix) := match t.kind with
  | .make ρ => if ρ = L.first then some W₀ else none
  | .batch _ home no _ | .hand _ home no _ => (w.seeded (home, no % (L.tries + 1))).map fun u j =>
    if j ∈ G.on home then nth u (G.point j - 1) else W₀ j
/-- **The channel code around the parties.** A call that fails a test of this code is refused and may come again. A reply that passes these tests and fails a
test of the engine ends its run. -/
def wire : (x : Move F Γ) → Desk G → Code F Γ (x.Reply × Desk G)
  | .base x, w => (·, w) <$> op (.base x)
  | .G x, w => (·, w) <$> prim (.toss (.G x))
  | .key n i j k, w => (·, w) <$> prim (.key n i j k)
  | .start j t, w => do
    let l ← op .look
    let some W := w.matrices L W₀ t | pure (false, w)
    if (honest t.old).head? = some j ∧ t.to.isSome → earlier l < L.tries then
      let some m ← op (.start j t W) | pure (false, w)
      pure (true, { w with first := update w.first l.length m.body })
    else pure (false, w)
  | .begin c ns, w => do
    let l ← op .look
    let some (i, d, _) := l[c]? | pure (none, w)
    if w.nonces c = none ∧ ns i = .inl c ∧ ∀ j k, ns j = .inl k → k < l.length then
      let x ← List.flatten <$> [Echo.one, .two, .three, .four].mapM fun e => if i ∈ e.pieces d.1 then
        (fun y => [y.1.val, (Γ.enc.symm y.2).val]) <$> prim (.toss (.commit ((d.1, ns), e) i)) else pure [0, 0]
      pure (some ⟨w.first c, x, [], []⟩, { w with nonces := update w.nonces c (some ns), listed := update w.listed c x })
    else pure (none, w)
  | .reply c r held sum tags, w => do
    let l ← op .look
    let some (i, d, e) := l[c]? | pure (none, w)
    let some ns := w.nonces c | pure (none, w)
    let r := { r with nonces := if d.2 = [] then ns else r.nonces }
    let r := if i ∈ d.1.old then Γ.fill d.1 (bare r) else r
    if r.aux i = w.listed c ∧ #(d.1.old ∪ d.1.new) ≤ 256 then
      let some (v, y) ← hear i d r sum tags e | pure (none, w)
      let w := if e = some .two ∧ (honest d.1.old).head? = some i then d.1.to.elim w fun ρ =>
        { w with seeded := update w.seeded (ρ, earlier (l.take c) + 1) (some v.2) } else w
      let some m ← op (.step c r held v.1 y) | pure (none, w)
      let m ← emit i (d.1, r :: d.2) m
      pure (some m, { w with listed := update w.listed c m.listed })
    else pure (none, w)
  | .pass c v tags, w => do
    let some (i, d, _) := (← op .look)[c]? | pure (none, w)
    if #(d.1.old ∪ d.1.new) ≤ 256 then
      if ← tested i .final d (fun _ => []) tags then (·, w) <$> op (.pass c v) else pure (none, w)
    else pure (none, w)
/-- An adversary gets the constant elements of the reference string. -/
abbrev Attacker (F : Face G) (Γ : Suite G) (α : Type) := F.I × Crs G → Prog (Move F Γ) Move.Reply α
def wired (A : Attacker F Γ α) (x : F.I × Crs G) : Code F Γ α :=
  Prod.fst <$> (A x).serve (wire L x.2.W) ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩

/-! ## The real game -/
variable (K : After F α)
abbrev Open (Γ : Suite G) := Prog (K.Z ⊕ Handle G × Input G (Digest G) (Name G)) (Two K.V fun _ => Γ.Tag × Dealt)
/-- The parties' code runs over the later game `K`, and the primitives are real. -/
def below : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    Open K Γ (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$>
      ((ofCoins (parties ρ s x z.1.1)).serve K.around z.1.2).via fun y => .ask (.inl y) .ret
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> (primitives x z.2).via fun y => .ask (.inr y) .ret
/-- The constant elements, with one escrow matrix for each index. -/
def constants {Q : Type} {R : Q → Type} : Prog Q R (Crs G) := do
  let s : Crs G ← draws crs; let c : Matrices ← sample (each 128 fun _ => matrix)
  pure { s with W := fun j => nth c (G.point j - 1) }
/-- The real game with the streams of honest pairs left open. -/
def openGame (A : Attacker F Γ α) : Open K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (wired L A (i, s)).serve (below ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
/-- The same with hashed inputs. This is the solver against the PRF. -/
def toPrf (D : Open K Γ Prop) : Prog (K.Z ⊕ Handle G × Input G Piece Piece) (Two K.V fun _ => Γ.Tag × Dealt) Prop :=
  D.via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
/-- **The chance of a win on real messages.** Each pair of honest parties has a uniform key for each key name. -/
def chance (A : Attacker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (toPrf K (openGame ρ L K A)).serve (underKeys Γ.F) fun _ => none)
/-- The inputs of the hash that serve an input of a stream. -/
def Suite.Hashes (Γ : Suite G) (y : (Name G ⊕ Piece × Common G) ⊕ Common G) : Input G (Digest G) (Name G) → Prop
  | .inl (_, i, j, d, _) => (∃ l ∈ (Γ.marked i j d).2.tails, y = .inl (lastInput (Γ.hash ∘ .inl) (nameOf d) l)) ∨ ∃ r ∈ d.2, y = .inr r
  | .inr (s, _) => y = .inl (.inl s)
/-- Answers by a random function of the inputs before the hash, and returns two inputs of the hash with one value. -/
def toHash (D : Open K Γ Prop) : Prog K.Z K.V (((Name G ⊕ Piece × Common G) ⊕ Common G) × ((Name G ⊕ Piece × Common G) ⊕ Common G)) := do
  let (_, T) ← D.serve (keeps fun _ => unif _) fun _ => none
  let Met y := ∃ x, T x ≠ none ∧ Γ.Hashes y x.2
  let y₀ := .inr ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
  pure (if h : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Γ.hash p.1 = Γ.hash p.2 then h.choose else (y₀, y₀))
/-- Guessed tags, and the guesses in tosses, for `n` messages to honest parties and `q` calls of `G`. -/
def guesses (Γ : Suite G) (n q : ℕ) : ℝ := 256 * n / Fintype.card Γ.Tag + 6 * (q + 520 * n : ℝ) ^ 2 / 2 ^ 512
/-- What real messages cost. -/
def cost (A : Attacker F Γ α) (n q : ℕ) : ℝ := let D := openGame ρ L K A
  prfMany (.random K.ν) Γ.F (toPrf K D) + collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) + guesses Γ n q
end MoulinUnaided.EngineWire
