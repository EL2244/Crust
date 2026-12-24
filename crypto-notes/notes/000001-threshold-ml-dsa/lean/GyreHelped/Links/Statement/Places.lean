import GyreHelped.Links.Statement.Lazy
/-! # The solvers on real links draw streams place by place

In the game on links one call at a stream returns all its `len ≥ 2^60` values, so the solvers of
`GyreHelped.Links.Statement.Lazy` draw that many for each such call. This file removes that cost from the two bounds on forgery and
from the bound on a key that strays, for adversaries that read a stream as one reads an extendable-output function.

**The adversary** makes the moves of the game on links, but for calls at whole streams, and may *peek* at any one place of any
stream under any key. A stream stands for one output of the function for each use, and free access to each place gives the adversary
more. `lift` runs it in the game on links, where a peek is a call at the whole stream of which one value is kept. Each peek counts as a
call of the oracle, so the unit of `Q` changes: if a place takes three bytes, one permutation of cSHAKE256 gives up to 45 places, and at
`2^128` permutations the term `4Q/2^256` is about `2^-120.5` in place of `2^-126`.

**Fine tables.** A table with streams among its entries is kept as a *fine* table (`Fine`), which has no entry for a whole stream
and one cell for each of its places. A peek reads one cell. A party reads the cells of the near places of a stream
(`Engine.Lazy.Near`) and takes zero elsewhere (`thin`). `onKem` is the client of the KEM service and `simulator` the adversary of the ideal
game on fine tables. Otherwise they are those of `Links.Lazy`.

**Claims.** `SameKem`: the client on fine tables has the distribution of the one on whole streams under every host. `Follows`: the
simulator on fine tables wins the ideal game exactly as often as the one on whole streams, and keeps its counts. `Cells`: each of
the two reads one cell for each peek, and at most `(M + N) (M + 8) 2^30` cells for each dealing or take of a process that has started.
`Started` and `Moves`: each forger reads at most one cell of the engine's table for each start, and the simulator makes at most two
moves of the ideal game for each move. `Entries`: no other value under a key is larger than a hand-off's masks. `Unforgeable` and `Unforgeable65` are the bounds of `Links.Lazy` for the lifted adversary, with these solvers on the
right, `OneKey` is the bound of `Links.OneKey`, and `Asks` and `Decapsulates` count calls.

**Figures.** At `M = N = 25`, 128 and 1,024, `2^64` batches and `2^32` key generations, each started at every party, draw under `2^114`,
`2^121` and `2^130` values for streams, whatever `len` is, beside one value for each peek. The count has slack: a helper deals and takes
twice in a batch, on `M` streams. Both ends read one cell, or a helper stops after three reads if the coordinator splits the list of
nonces, which gives under `2^126` at 1,024. One dealing still draws over `2^39`, `2^44`
and `2^50` values, where a whole honest batch at 25 helpers reads about `2^32`. The largest draws are now the answers to the adversary's
other calls. An entry of a hand-off's masks holds `3764 + N d` values, so `2^128` such calls draw just under `2^140` values at `N = 25` and
`2^142` at 1,024, with `d = 11`.

**What stays.** `Q` caps the peeks, but the counts of starts stand in `Cells` and `Started` alone, and in no premise of the bounds. They
charge refused starts too, and pass `2^128` at `2^84`, `2^79` and `2^73` starts. By reading, a refused start reads no stream, a start that goes through
draws one of a party's `N_n` nonces, and each of the `R` runs admits at most `M + N` steps 3 that go through. `Links.Lazy.Names` is
not restated here. The claims count reads of cells and not
draws. That no other call of the oracle by the adversary draws more than an entry of a hand-off's masks is read off the programs and the types of the entries, and the count in bits of
`Engine.Lazy.Solvers` stops at the links. The keys and encapsulations of the runs that may start are made ahead. Work is not counted.
As written, lists are scanned as in `Links.Lazy`, and `thin` picks the near places out of all `len` places. -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Lazy (Near)
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-! ## Fine tables -/

section Fine
variable {G Z : Type} {RG : G → Type} {V : Z → Type}
/-- Which entries of a table are streams, and how their values read as streams. -/
abbrev Streams (p : Setup) (V : Z → Type) := (z : Z) → Option (V z ≃ (Fin p.len → Fq))
/-- One place of one stream. -/
abbrev Place (st : Streams p V) := {z // (st z).isSome} × Fin p.len
/-- A fine table: the entries that are no streams, and the places of streams. -/
abbrev Fine (st : Streams p V) := {z // st z = none} ⊕ Place st
abbrev Fine.Out (st : Streams p V) : Fine st → Type := Two (fun z => V z.1) fun _ => Fq
/-- An entry keeps its distribution, and a place is uniform. -/
def Fine.law (st : Streams p V) (ν : (z : Z) → PMF (V z)) : (x : Fine st) → PMF (x.Out st) | .inl z => ν z.1 | .inr _ => unif Fq
/-- A read of one place. -/
def peek (st : Streams p V) (x : Place st) : Prog (G ⊕ Fine st) (Two RG (Fine.Out st)) Fq :=
  call (R := Two RG (Fine.Out st)) (.inr (.inr x))
/-- A call on a fine table: an entry that is no stream is read, and a stream is read at its near places and is zero elsewhere. -/
def thin (st : Streams p V) : (x : G ⊕ Z) → Prog (G ⊕ Fine st) (Two RG (Fine.Out st)) (Two RG V x)
  | .inl y => call (R := Two RG (Fine.Out st)) (.inl y)
  | .inr z => match h : st z with
    | none => call (R := Two RG (Fine.Out st)) (.inr (.inl ⟨z, h⟩))
    | some e => (fun v => e.symm fun i => if hi : Near p i then v ⟨i, hi⟩ else 0) <$>
        eachOf fun i : {x : Fin p.len // Near p x} => peek st (⟨z, by rw [h]; rfl⟩, i.1)
end Fine

/-- The values under keys that are streams. -/
def ofValue : Streams p (Value.Out (p := p) L) | .deal .. => some (.refl _) | .keyDeal .. => some (.refl _) | _ => none
/-- The streams among the inputs of the oracle of the links. -/
def ofRaw : Streams p (Net.Raw.Out (N := net p L) (κ := κ)) | .use _ _ _ y => ofValue y | _ => none
/-- The streams among the simulator's own tables. -/
def ofOwn : Streams p (Own.Out (p := p) (L := L) (κ := κ))
  | .inr (.inl x) => ofRaw x
  | .inr (.inr (.use _ _ _ y)) => ofValue y
  | _ => none

/-! ## The adversary -/

/-- A call at a whole stream. -/
def whole : Move p L κ → Bool | .raw x => (ofRaw x).isSome | _ => false
/-- A peek: one place of a stream under a key that the adversary names. -/
abbrev Peek (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Place (ofRaw (p := p) (L := L) (κ := κ))
/-- The moves: those of the game on links but calls at whole streams, and peeks. -/
abbrev Ask (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := {mv : Move p L κ // whole mv = false} ⊕ Peek p L κ
abbrev Ask.Reply : Ask p L κ → Type := Two (fun mv => mv.1.Reply) fun _ => Fq
abbrev Adversary (p : Setup) (L : Layer.LockField) (κ : Capsule Key) :=
  (Party p → κ.EK) → Prog (Ask p L κ) Ask.Reply (Run p × Bytes × Sig)
/-- A move in the game on links: a peek calls the whole stream and keeps one value. -/
def lifted : (x : Ask p L κ) → Prog (Move p L κ) Move.Reply x.Reply
  | .inl mv => call (R := Move.Reply) mv.1
  | .inr x => (fun v => (ofRaw x.1.1).get x.1.2 v x.2) <$> call (R := Move.Reply) (.raw x.1.1)
/-- The adversary in the game on links. -/
def lift (𝒜 : Adversary p L κ) : Links.Adversary p L κ := fun keys => (𝒜 keys).via lifted

/-! ## The solvers -/

variable (cap : Cap p) (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The parties' code, which reads streams with the peers in `sees`. Peeks pass on. -/
def parties (sees : Role p → Prop) : (x : Ask p L κ) → State p L →
    Prog (Call p L κ ⊕ Peek p L κ) (Two Call.Reply fun _ => Fq) (x.Reply × State p L)
  | .inl mv, s => (answerWith sees cap.n H expandA sl mv.1 s).via fun c => call (R := Two Call.Reply fun _ => Fq) (.inl c)
  | .inr x, s => (·, s) <$> call (R := Two Call.Reply fun _ => Fq) (.inr x)
/-- The adversary with the parties' code. -/
def served (sees : Role p → Prop) (𝒜 : Adversary p L κ) (keys : Party p → κ.EK) :
    Prog (Call p L κ ⊕ Peek p L κ) (Two Call.Reply fun _ => Fq) ((Run p × Bytes × Sig) × State p L) :=
  (𝒜 keys).serve (parties cap H expandA sl sees) .empty
/-- `Links.wired`, with peeks passed on. -/
def wired : (x : Call p L κ ⊕ Peek p L κ) → Prog (((net p L).Ask κ ⊕ Peek p L κ) ⊕ In p L)
    (Two (Two Net.Ask.Reply fun _ => Fq) In.Out) (Two Call.Reply (fun _ => Fq) x)
  | .inl (.inl x) => call (R := Two (Two Net.Ask.Reply fun _ => Fq) In.Out) (.inl (.inl x))
  | .inl (.inr (.inl x)) => call (R := Two (Two Net.Ask.Reply fun _ => Fq) In.Out) (.inr x)
  | .inl (.inr (.inr x)) => pure x.own
  | .inr x => call (R := Two (Two Net.Ask.Reply fun _ => Fq) In.Out) (.inl (.inr x))
/-- The play of the game on links, ended by the rule `φ`, as a program over the links and peeks (`Links.ends`). -/
def ends (φ : Run p × Bytes × Sig → State p L → Prop) (𝒜 : Adversary p L κ) (keys : Party p → κ.EK) :
    Prog ((net p L).Ask κ ⊕ Peek p L κ) (Two Net.Ask.Reply fun _ => Fq) Prop :=
  (fun y => φ y.1 y.2) <$> aside In.law ((served cap H expandA sl (fun _ => True) 𝒜 keys).via wired)
/-- Programs over the KEM service, the fine table of the oracle and the parties' private seeds. -/
abbrev Seeded (p : Setup) (L : Layer.LockField) (κ : Capsule Key) (S : ℕ) :=
  Prog ((Kem.Ask κ ((net p L).Pair S) ((net p L).Link S) ⊕ Fine (ofRaw (p := p) (L := L) (κ := κ))) ⊕ Run p × Party p)
    (Two (Two Kem.Ask.Reply (Fine.Out ofRaw)) fun _ => Key × Key)
/-- A program that reads no seeds, among those that do. -/
def unseeded {S : ℕ} {α : Type} (c : Prog (Kem.Ask κ ((net p L).Pair S) ((net p L).Link S) ⊕ Fine (ofRaw (p := p) (L := L) (κ := κ)))
    (Two Kem.Ask.Reply (Fine.Out ofRaw)) α) : Seeded p L κ S α :=
  c.via fun y => call (R := Two (Two Kem.Ask.Reply (Fine.Out ofRaw)) fun _ => Key × Key) (.inl y)
/-- The calls of `Lazy.real`, with the oracle as a fine table. -/
def thinned {S : ℕ} : (x : (Kem.Ask κ ((net p L).Pair S) ((net p L).Link S) ⊕ (net p L).Raw κ) ⊕ Run p × Party p) →
    Seeded p L κ S (Two (Two Kem.Ask.Reply Net.Raw.Out) (fun _ => Key × Key) x)
  | .inl y => unseeded (thin ofRaw y)
  | .inr c => call (R := Two (Two Kem.Ask.Reply (Fine.Out ofRaw)) fun _ => Key × Key) (.inr c)
/-- The real links on the fine table, which also answer peeks. -/
def real {S : ℕ} (pub : (net p L).Pair S → κ.EK) : (x : (net p L).Ask κ ⊕ Peek p L κ) → (net p L).Ends κ × List (Run p) →
    Seeded p L κ S (Two Net.Ask.Reply (fun _ => Fq) x × (net p L).Ends κ × List (Run p))
  | .inl x, u => (Lazy.real pub x u).via thinned
  | .inr x, u => (·, u) <$> unseeded (peek ofRaw x)
/-- The play on these links. -/
def seeded (φ : Run p × Bytes × Sig → State p L → Prop) (𝒜 : Adversary p L κ) (pub : (net p L).Pair cap.runs → κ.EK) :
    Seeded p L κ cap.runs Prop :=
  Prod.fst <$> (ends cap H expandA sl φ 𝒜 fun a => pub (none, a)).serve (real pub) (fun _ _ => .idle, [])
/-- **The client of the KEM service**, with each cell and each pair of seeds drawn when it is first read. -/
def onKem (φ : Run p × Bytes × Sig → State p L → Prop) (𝒜 : Adversary p L κ) :
    Kem.Client κ ((net p L).Pair cap.runs) ((net p L).Link cap.runs) := fun pub =>
  aside (Fine.law ofRaw Net.Raw.law) (aside (fun _ => unif (Key × Key)) (seeded cap H expandA sl φ 𝒜 pub))
/-- The simulator's programs: moves of the ideal game, and reads of its own tables as a fine table. -/
abbrev Outer (p : Setup) (L : Layer.LockField) (κ : Capsule Key) :=
  Prog (Engine.Move p L ⊕ Fine (ofOwn (p := p) (L := L) (κ := κ))) (Two Engine.Move.Reply (Fine.Out ofOwn))
/-- `Lazy.respond` on the fine table, which also answers peeks. -/
def respond {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) : (x : Call p L κ ⊕ Peek p L κ) →
    ((net p L).Book κ × Core p) × List (Run p) →
      Outer p L κ (Two Call.Reply (fun _ => Fq) x × ((net p L).Book κ × Core p) × List (Run p))
  | .inl x, u => (Lazy.respond cap z x u).via (thin ofOwn)
  | .inr x, u => (·, u) <$> peek ofOwn (⟨.inr (.inl x.1.1), x.1.2⟩, x.2)
/-- The adversary and the parties' code on shadows, run once against these answers. -/
def run (𝒜 : Adversary p L κ) (z : Kem.Seeds κ ((net p L).Pair cap.runs) ((net p L).Link cap.runs)) :
    Outer p L κ (Run p × Bytes × Sig) :=
  (·.1.1) <$> (served cap H expandA sl Role.Bad 𝒜 fun a => (z.keys (none, a)).1).serve (respond cap z) ((.empty, .empty), [])
/-- **The simulator** on fine tables. -/
def simulator (𝒜 : Adversary p L κ) : Engine.Adversary p L := do
  let z ← sample (Kem.seeds κ ((net p L).host (S := cap.runs)))
  aside (Fine.law ofOwn Own.law) (run cap H expandA sl 𝒜 z)

/-! ## The claims -/

/-- **One distribution.** Under every host, the client on fine tables has the distribution of the one on whole streams. -/
def SameKem : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (count n : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 → ∀ pub,
  (onKem cap H expandA sl (Lazy.wins H expandA sl count n) 𝒜 pub).Same
    (Lazy.onKem cap.runs (Links.ends H expandA sl cap.n (Lazy.wins H expandA sl count n) (lift 𝒜)) pub)
/-- **One chance.** The simulator on fine tables wins the ideal game exactly as often as the one on whole streams, and keeps the ideal
game's counts. -/
def Follows : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (count n Q Nn Qc QG Qb Rk : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 →
    Counted cap H expandA sl (lift 𝒜) Q Nn Qc QG Qb Rk →
  (Layer.W H expandA).Pr (Engine.game H expandA sl count n (simulator cap H expandA sl 𝒜)) =
      (Layer.W H expandA).Pr (Engine.game H expandA sl count n (Lazy.simulator cap H expandA sl (lift 𝒜))) ∧
    Bounded (simulator cap H expandA sl 𝒜) Qc QG Qb Rk
/-- The moves that start a batch, and the steps 3 of the links, after which a key generation begins. -/
def starts : Ask p L κ → Bool := Sum.elim (fun mv => mv.1 matches .start ..) fun _ => false
def thirds : Ask p L κ → Bool := Sum.elim (fun mv => mv.1 matches .third ..) fun _ => false
/-- The places that the parties read for `b` starts and `r` steps 3, at most. A process deals and takes at most eight times each, on at
most `M + N` streams, and a holder reads its streams once more when it stores a key. -/
def room (M N b r : ℕ) : ℕ := (M + N) * ((M + 8) * 2 ^ 30) * (16 * b + 17 * r)
/-- **Few places.** With at most `k` peeks, `b` starts and `r` steps 3, at any party, the client and the simulator each read at most
`k + room M N b r` cells of places. -/
def Cells : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (k b r : ℕ), (∀ keys, (𝒜 keys).Calls Sum.isRight k) →
    (∀ keys, (𝒜 keys).Calls starts b) → (∀ keys, (𝒜 keys).Calls thirds r) →
  (∀ φ pub, (seeded cap H expandA sl φ 𝒜 pub).Calls (fun | .inl (.inr (.inr _)) => true | _ => false) (k + room p.M p.N b r)) ∧
  ∀ z, (run cap H expandA sl 𝒜 z).Calls (fun | .inr (.inr _) => true | _ => false) (k + room p.M p.N b r)
/-- **Figures** for `2^64` batches and `2^32` key generations, each started at every party, at `M = N = 25`, 128 and 1,024, the
counts of starts at which `room` passes `2^128`, and the values of `2^128` entries of hand-off masks. -/
def Figures : Prop :=
  (∀ x ∈ [(25, 114, 83), (128, 121, 78), (1024, 130, 72)], room x.1 x.1 (x.1 * 2 ^ 64) (2 * x.1 * 2 ^ 32) < 2 ^ x.2.1 ∧
    room x.1 x.1 (2 ^ x.2.2) 0 < 2 ^ 128 ∧ 2 ^ 128 < room x.1 x.1 (2 ^ (x.2.2 + 1)) 0) ∧
  2 ^ 128 * (3764 + 25 * 11) < 2 ^ 140 ∧ 2 ^ 128 * (3764 + 1024 * 11) < 2 ^ 142
/-- **The other values under keys.** A hand-off's masks take `q^(3764 + N d)` values, and no value that is no stream takes more. -/
def Entries : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L), L.ℓ * sl.d ≤ 3124 → 0 < p.N →
  (∀ lab g, Nat.card (Value.Out (p := p) L (.handoff lab g)) = q ^ (3764 + p.N * sl.d)) ∧
  ∀ y : Value p, ofValue (L := L) y = none → Nat.card (y.Out L) ≤ q ^ (3764 + p.N * sl.d)
/-- **The engine's cells follow starts.** Each forger reads the cells of at most `b` batches and `r` runs, as in `Links.Lazy.Started`. -/
def Started : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (g n b r : ℕ), (∀ keys, (𝒜 keys).Calls starts b) →
    (∀ keys, (𝒜 keys).Calls thirds r) → ∀ pk, Leaves (fun y => #y.2.toLeft ≤ b ∧ #y.2.toRight ≤ r)
  ((Engine.Lazy.code H expandA sl g n (simulator cap H expandA sl 𝒜) pk).serve (Engine.Lazy.noting H expandA) ∅)
/-- **Few moves.** Against an adversary with at most `a` moves other than calls of the oracle, the simulator makes at most `2a` moves of
the ideal game other than calls of its hashes, as in `Links.Lazy.Moves`. -/
def Moves : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (a : ℕ), (∀ keys, (lift 𝒜 keys).Calls Lazy.acts a) →
  (simulator cap H expandA sl 𝒜).Calls Engine.Lazy.acts (2 * a)
/-- **One key.** A play strays (`Links.OneKey`) with chance at most the terms for links at the client on fine tables. -/
def OneKey : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 →
    Counted cap H expandA sl (lift 𝒜) Q Nn Qc QG Qb Rk →
  Kem.chance (net p L).host false (Net.onKem cap.runs (Links.ends H expandA sl cap.n (fun _ s => s.Strays expandA sl) (lift 𝒜))) ≤
    terms (onKem cap H expandA sl (Lazy.wins H expandA sl 0 0) 𝒜) Q Nn

section Joined
open Common.Regularity
/-- **Unforgeability on real links**, as `Links.Lazy.Unforgeable` for the lifted adversary, with the solvers on fine tables. -/
def Unforgeable : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl (lift 𝒜) Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (Engine.Lazy.toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false (Net.onKem cap.runs (Links.ends H expandA sl cap.n (HeldWins H expandA sl count n) (lift 𝒜))) ≤
    ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true (B₁ g) τ) -
        W.mlwe maskKey (Online.lieTest H expandA false (B₁ g) τ) + W.mlwe maskKey (prep.test H expandA passes (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms (onKem cap H expandA sl (Lazy.wins H expandA sl count n) 𝒜) Q Nn
/-- **The same with the MLWE terms at ML-DSA-65's own instance**, as `Links.Lazy.Unforgeable65`. -/
def Unforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl (lift 𝒜) Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (Engine.Lazy.toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false (Net.onKem cap.runs (Links.ends H expandA sl cap.n (HeldWins H expandA sl count n) (lift 𝒜))) ≤
    ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms (onKem cap H expandA sl (Lazy.wins H expandA sl count n) 𝒜) Q Nn
/-- **Signatures asked for**: each forger of the stock signer in these bounds asks for at most `n` signatures. -/
def Asks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (g n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl (lift 𝒜) Q Nn Qc QG Qb Rk →
  ∀ pk, (prep.toStock H expandA passes (Online.toWrapped H expandA (Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs
    (Engine.Lazy.toBare H expandA sl g n (simulator cap H expandA sl 𝒜))))) pk).Calls Sum.isRight n
end Joined
/-- **Decapsulations asked for**, under any rule at the end: against an adversary that makes at most `a` moves `second` and `third`,
each distinguisher of the KEM asks for at most `(M + N) a` decapsulations and has at most `a` pairs of seeds read. -/
def Decapsulates : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (φ : Run p × Bytes × Sig → State p L → Prop) (a : ℕ),
    (∀ keys, (lift 𝒜 keys).Calls (fun | .second .. | .third .. => true | _ => false) a) →
  (∀ m w, (Kem.opener (net p L).host (onKem cap H expandA sl φ 𝒜) m w).Calls Sum.isRight ((p.M + p.N) * a)) ∧
    ∀ pub, (seeded cap H expandA sl φ 𝒜 pub).Calls Sum.isRight a
end GyreHelped.Links.Places
