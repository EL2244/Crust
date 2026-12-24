import Nunatak.Engine.Keygen.Statement.Wire
/-! # Key generation with broadcasts that are not bound to their run

The byte game of `Statement.Wire` gives an honest party, in rounds 0 and 1, the other honest party's broadcast of the same run
or none. Links that authenticate the sender alone do not give this, and a replay then breaks the key
(`Whole.Bytes.Witness.Replay`). A digest of the run binds it instead. In round 1 each party forms a digest of the roles and of
the three broadcasts of round 0 as it heard them, and sends it with its ciphertexts under its signature. In round 2 it stops
unless both other parties sent its own digest. This file states the game with that check, and reduces it to the byte game.

**The game.** A run holds one *instance* of each honest party. The broadcasts of round 0 carry no authentication, so in round
1 the adversary gives an instance any broadcast in the place of each other party. The broadcasts of round 1 are authenticated
by their sender alone, so in round 2 it gives the other honest party's broadcast of any run, with the digest that was sent with
it. The later rounds and the reads are those of the byte game. The adversary may also *open* any instance at any time, which
shows its state and its coins. The game keeps a *note* of each run, which the adversary could keep
itself, and each event below reads the notes and the adversary's result alone.

**Instances pair across runs.** The check binds an instance to one instance of the other honest party, and not to the one of
its own run. If party `i` of run 0 and the other honest party of run 1 are given each other's broadcasts, their digests agree
and both go on to keep a share. The byte game fixes its pairs before any broadcast is shown, and here the adversary picks them
after it has seen the broadcasts of round 0. So the reduction takes one pair at a time, and `n` runs give `n²` pairs.

**The claims.** `Gated`: an instance forms pair keys or keeps a share only after its check passed. `Binds`: an instance passes
its check only on the digest of the one instance with which it is paired, up to a collision of the digest and `n² / 2^255` for
two equal fresh strings. `Birthday` bounds the collision when the digest is a random oracle. `OnePair`: for each pair of
instances, the chance that the guess is true and the pair is clean is exactly that of `onePair` in the byte game, an adversary
with one run that plays all other instances itself. `Counts` counts its asks. `Reduces` joins these: a win on an instance that the
adversary names is a win of `onePair` for one of the `n²` pairs, up to the terms of `Binds`. `Realizes` takes one clean pair to the
ideal key generation, with the terms of `Wire.RealizesRead` at one run. `Binds` with `Birthday` carries the binding, and the other
claims ask nothing of the digest's strength. `Statement.Order` adds that the pairing holds in both directions and that a message
fails if its digest was formed before the instance's string was shown. `Witness.Bind` shows that a pair of instances of two runs completes, and that a replay breaks the key if
the digest is one constant.

**No claim here bounds a win by itself.** A win is the adversary's own guess, and the adversary may read the share of an instance
that it did not open. A pair of runs that never start is clean, so an idle adversary makes the sum of `Reduces` at least `n`
(`Witness.Idle`). The bound is one-sided, and has content only for a guess that is rare in the byte game. `Whole.Bound` gives the guess
its meaning, a forgery under the key of the pair, and refuses the forger's reads of shares.

**The digest** is any program over the oracles. As a fixed function (`byFunction`), the term for `Collides` is at most the chance
of a written finder of collisions (`Finds` in `Statement.Order`). As a random oracle (`byOracle`) it is at most
`(q + 301 d)² / 2^512`, which is under `2^-255` at `q = 2^128` calls and `d = 2^64` deliveries.

**Cost.** A bound on a key that the adversary picks pays each term of one run `n²` times, where links that are bound to their
run pay it `n` times (`Whole.Bytes`): 40 bits in place of 20 at `n = 2^20`. By hand only ML-KEM's two terms need all pairs,
and these claims do not show it. At `q = 2^128`, `d = 2^64` and `n = 2^20`, by hand, key generation's statistical term becomes
`2^-79` in place of `2^-99` (above `2^-80` by `Witness.Sizes`), ML-KEM-1024's failures `2^-134.8`, the guessed tags `2^-152` and equal fresh
strings `2^-215`. In signing, the masks' estimated spare 14.6, 11.0 and 3.7 bits at `2^60` attempts cover 157, 45 and 3 runs,
in place of 24,833, 2,048 and 12. The factor is a loss of this proof, and no attack is known that meets it. `Whole.Late` pays it on the
terms of key generation alone. `onePair` runs the adversary
once and the honest code of all other instances.

**Modelling choices, each the model's and not the specification's.** One party is corrupt from the start, and calls are
classical. Fresh strings and the coins of ML-KEM are uniform draws, apart for each instance, where the design derives them from
one seed. By hand, an opening stands for a leak of that seed if the derivation is a random oracle, and no term pays for this.
No state is copied or restored. The binding rests on these choices: a repeated seed or a restored copy lets a replay pass again.
The signature on a broadcast of round 1 is ideal: the adversary gives an instance only a broadcast that the other honest party
sent, with its digest, and no term pays for a forged signature (`Statement.Signed` pays for it). The three parties, their
numbers and the keys of their links are the same in all runs, so the digest reads the roles and the broadcasts alone, and not
these keys. Broadcasts travel as values, and bytes that a party refuses in round 1 stand as no broadcast. The two instances of
a run take one set of roles. The adversary may pair instances of two runs, so this costs at most a factor 2 in `n`, which is 2
bits in `n²`. The note marks a pass also if the party then stops. An opened instance goes on as the protocol says. The choices
of `Statement.Wire` for the later rounds hold here too.

**What is left out.** A leak of the key that signs the broadcasts, and runs of an honest party with other peers or under
another number. Imports of a key under the same signing keys, and MACs in place of signatures.
A claim on all pairs at once against an ideal game with a key for each pair: `Realizes` speaks of one pair, beside
which the other instances are real. The batches and signing on a key of this game, which are in `Whole.Bound`. All that
`Statement.Wire` leaves out. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb Y X α : Type} {RX : X → Type} {L : ℕ}

/-! ## The game -/

/-- What an honest party sends each other party in one round, as it travels. -/
abbrev Sent (G : FieldQ) (κ : Kem) := Party → Option (Msg G κ ⊕ Bytes)
/-- The asks of the adversary to the honest parties. -/
inductive Ask (G : FieldQ) (κ : Kem) (Yb : Type)
  /-- Starts a run in the given roles: one instance of each honest party. -/
  | start (roles : Roles)
  /-- Gives the instance of honest party `i` in run `k` the input of its next round. In round 1 the input is the corrupt
  party's broadcast `bad`, and `peer` in the other honest party's place. In round 2 it is `bad` with the digest `d`, and the
  other honest party's broadcast and digest in the run `src`, which is any run or none. In the later rounds it is the bytes
  `xs j` from each other party `j`. -/
  | deliver (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (d : Str64) (src : Option ℕ)
      (xs : Party → Option Bytes)
  /-- Reads the share that the instance kept. -/
  | share (k : ℕ) (i : Party)
  /-- Reads, once the instance has kept its share, the record of the batches under its pair key `K_p` at the name `x`. -/
  | batch (k : ℕ) (i p : Party) (x : Str64)
  /-- Reads the instance's `sid` and pair key with the corrupt party, once it has formed them. -/
  | link (k : ℕ) (i : Party)
  /-- Opens the instance: shows its state and its coins of ML-KEM. -/
  | opens (k : ℕ) (i : Party)
/-- The answers: what the instance sends, with its digest in round 1, or `none` if it stops or has nothing to take; a
share; a record; a `sid` with a pair key; a state with coins. -/
abbrev Ask.Reply : Ask G κ Yb → Type
  | .start _ => Unit
  | .deliver .. => Option (Sent G κ × Option Str64)
  | .share .. => Option Share
  | .batch .. => Option Yb
  | .link .. => Option (Str64 × Str32)
  | .opens .. => Option (PState G κ × (Party → κ.Coins))
/-- An adversary with a result of type `α`. -/
abbrev Adversary (G : FieldQ) (κ : Kem) (Yb α : Type) := Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) α
/-- The digest of the roles and the three broadcasts of round 0: a program that may call the oracles. -/
abbrev Digest (G : FieldQ) (κ : Kem) := Roles → (Party → Hello κ) → Prog (Call G κ) Call.Reply Str64
/-- The digest as a fixed function. -/
def byFunction (f : Roles → (Party → Hello κ) → Str64) : Digest G κ := fun ρ hs => pure (f ρ hs)
/-- The digest as a random oracle: SHA3-512 at the roles and the broadcasts of round 0, with empty broadcasts of round 1. No
name of a run is read at such a point, since party 1 sends one ciphertext. -/
def byOracle : Digest G κ := fun ρ hs => call (R := Call.Reply) (.sha ρ hs fun _ => [])

/-- The note of a run: the roles, and for each honest party its own broadcast of round 0, the broadcast that it was given in
the other honest party's place in round 1, the three broadcasts as it heard them, its digest of them, the run named in round 2 if
its check passed, and whether it was opened. -/
structure Note (κ : Kem) where
  (roles : Roles) (own peer : Party → Option (Hello κ)) (heard : Party → Party → Hello κ) (digest : Party → Option Str64)
  (passed : Party → Option ℕ) (opened : Party → Bool)
/-- A run: the two instances, as the byte game keeps them, and the note. -/
structure Run (G : FieldQ) (κ : Kem) (Y : Type) where (run : Keygen.Run G κ Y) (note : Note κ)

variable (c : Party)
/-- The run that a delivery names, if it has started. -/
def named (s : List (Run G κ Y)) (src : Option ℕ) : Option (Run G κ Y) := src.bind (s[·]?)
/-- **The check of round 2**: the corrupt party's digest `d` and the other honest party's digest in the run `src` both
equal party `i`'s own. -/
def Checks (s : List (Run G κ Y)) (r : Run G κ Y) (i : Party) (d : Str64) (src : Option ℕ) : Prop :=
  r.note.digest i = some d ∧ ((named s src).bind fun u => u.note.digest (third i c)) = some d
/-- The input of party `i` of the run `r` in round 1 or 2, or `none` if the check of round 2 fails. -/
def given (s : List (Run G κ Y)) (r : Run G κ Y) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (d : Str64)
    (src : Option ℕ) : Option (Outbox G κ) :=
  if (r.run.party i).stage = 1 then some (Wire.pairUp c i bad (peer.map .hello))
  else if Checks c s r i d src then some (Wire.pairUp c i bad ((named s src).bind fun u => u.run.sent 1 (third i c) i))
  else none
/-- The broadcast of round 0 that a message holds. -/
def helloOf : Option (Msg G κ) → Option (Hello κ)
  | some (.hello h) => some h
  | _ => none
/-- The end of a delivery to party `i` of the run `r`, in which it sent `o` and its run became `u`. In round 1 the party
forms its digest and adds it to its reply. The rest is the note. -/
def mark (dg : Digest G κ) (s : List (Run G κ Y)) (r : Run G κ Y) (i : Party) (bad : Option (Msg G κ))
    (peer : Option (Hello κ)) (d : Str64) (src : Option ℕ) (o : Option (Sent G κ)) (u : Keygen.Run G κ Y) :
    Prog (Call G κ) Call.Reply (Option (Sent G κ × Option Str64) × Run G κ Y) :=
  let n := r.note
  let round := (r.run.party i).stage
  if round = 1 then do
    let hs (j : Party) := (if j = i then n.own i else if j = c then helloOf bad else peer).getD default
    let g ← if o.isSome then some <$> dg n.roles hs else pure none
    pure (o.map (·, g), ⟨u, { n with peer := update n.peer i peer, heard := update n.heard i hs, digest := update n.digest i g }⟩)
  else pure (o.map (·, none), ⟨u,
    if round = 0 then { n with own := update n.own i (helloOf ((o.bind (· c)).bind Sum.getLeft?)) }
    else if round = 2 ∧ Checks c s r i d src then { n with passed := update n.passed i src } else n⟩)

variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)
/-- Party `i` takes the input `ib`, or refuses (`none`), takes its step and sends: `Wire.deliver` after `Wire.receive`, in the
real mode. -/
def take (r : Keygen.Run G κ (Yb × Wire.Link L)) (i : Party) (ib : Option (Outbox G κ)) :
    GProg G κ X RX (Option (Sent G κ) × Keygen.Run G κ (Yb × Wire.Link L)) := do
  let s := (r.party i).stage
  let (o, r) ← ib.elim (pure (none, r)) (runStep F c expandA .real r i fun _ => none)
  o.elim (pure (none, r.after i s o)) fun x =>
    (fun y => (some y.1, y.2)) <$> Wire.send C nm Mac F c .real .byRecord (r.after i s o) i s x.1
/-- One delivery. In rounds 1 and 2 the party takes what it is given. The other rounds are those of the byte game. -/
def deliver (s : List (Run G κ (Yb × Wire.Link L))) (r : Run G κ (Yb × Wire.Link L)) (i : Party) (bad : Option (Msg G κ))
    (peer : Option (Hello κ)) (d : Str64) (src : Option ℕ) (xs : Party → Option Bytes) :
    GProg G κ X RX (Option (Sent G κ × Option Str64) × Run G κ (Yb × Wire.Link L)) := do
  let (o, u) ← if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then
      take c C nm Mac F expandA r.run i (given c s r i bad peer d src)
    else Wire.deliver C nm Mac F c expandA .real .byRecord r.run i bad false xs
  (mark c dg s r i bad peer d src o u).via oracle
/-- A read that the byte game answers. -/
def read (x : Wire.Ask G κ Yb) (s : List (Run G κ (Yb × Wire.Link L))) :
    GProg G κ X RX (x.Reply × List (Run G κ (Yb × Wire.Link L))) :=
  (fun y => (y.1, s)) <$> Wire.host C nm Mac F c expandA (fun _ => .real) (fun _ => .byRecord) (.inr x) (s.map Run.run)
/-- **The honest parties.** -/
def host : (x : Call G κ ⊕ Ask G κ Yb) → List (Run G κ (Yb × Wire.Link L)) →
    GProg G κ X RX (Two Call.Reply Ask.Reply x × List (Run G κ (Yb × Wire.Link L)))
  | .inl x, s => (·, s) <$> oracle x
  | .inr (.start ρ), s => do
    pure ((), s ++ [⟨← Run.draw ρ, ρ, fun _ => none, fun _ => none, fun _ _ => default, fun _ => none, fun _ => none,
      fun _ => false⟩])
  | .inr (.deliver k i bad peer d src xs), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c ∨ (r.run.party i).done then pure (none, s) else
      (fun y => (y.1, s.set k y.2)) <$> deliver c C nm Mac F expandA dg s r i bad peer d src xs
  | .inr (.share k i), s => read c C nm Mac F expandA (.share k i) s
  | .inr (.batch k i p x), s => read c C nm Mac F expandA (.batch k i p x) s
  | .inr (.link k i), s => read c C nm Mac F expandA (.link k i) s
  | .inr (.opens k i), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c then pure (none, s) else pure (some (r.run.party i, r.run.coins i),
      s.set k { r with note := { r.note with opened := update r.note.opened i true } })
/-- The game, its outer calls left open: the adversary's result and the last runs. -/
def play (B : Adversary G κ Yb α) : GProg G κ X RX (α × List (Run G κ (Yb × Wire.Link L))) :=
  B.serve (host c C nm Mac F expandA dg) []
/-- **The chance of an event** of the adversary's result and the last notes, with random oracles. -/
def chance (E : α → List (Note κ) → Prop) (B : Adversary G κ Yb α) : ℝ :=
  (Env.random Call.law).Pr (((fun y => E y.1 (y.2.map Run.note)) <$>
    play (X := Empty) (RX := fun e => e.elim) c C nm Mac F expandA dg B).via fun
    | .inl x => call x
    | .inr e => e.elim)

/-! ## Events -/

section Events
variable (N : List (Note κ))
/-- Party `i` of run `k` and the other honest party of run `a` are *paired*: both answered round 1, they hold the same roles,
and they heard the same three broadcasts, so that each heard the other's own. -/
def Paired (k : ℕ) (i : Party) (a : ℕ) : Prop := ∃ n n', N[k]? = some n ∧ N[a]? = some n' ∧ (n.digest i).isSome ∧
  (n'.digest (third i c)).isSome ∧ n'.roles = n.roles ∧ n'.heard (third i c) = n.heard i
/-- Some instance passed its check on the digest of an instance that is not the one and only instance paired with it. -/
def Unbound : Prop := ∃ k i n a, N[k]? = some n ∧ n.passed i = some a ∧ ¬ ∀ a', Paired c N k i a' ↔ a' = a
/-- Two instances hold one digest of different inputs. -/
def Collides : Prop := ∃ n ∈ N, ∃ n' ∈ N, ∃ i i' d,
  n.digest i = some d ∧ n'.digest i' = some d ∧ (n.roles, n.heard i) ≠ (n'.roles, n'.heard i')
/-- The pair `K`, the instance of each honest party `i` in run `K i`, is *clean*: neither instance was opened, a broadcast that
one was given in the other's place is the other's own, neither passed its check on the digest of a third instance, and the two
runs have the same roles. -/
def Clean (K : Party → ℕ) : Prop := ∀ i ≠ c, ∀ n, N[K i]? = some n → ¬ n.opened i ∧
  (∀ h, n.peer i = some h → ∃ n', N[K (third i c)]? = some n' ∧ n'.own (third i c) = some h) ∧
  (∀ a, n.passed i = some a → a = K (third i c)) ∧ ∀ n', N[K (third i c)]? = some n' → n'.roles = n.roles
end Events
/-- The adversary names an instance, by its run and party, and guesses. It wins if its guess is true, the instance passed its
check and was not opened, and no opened instance is paired with it. So a win counts on an instance that took the broadcasts of
an opened instance of an earlier run, unless the two are paired (`WinsLater` counts that case too, if the opened instance formed its digest before the named one spoke). -/
def Wins (y : (ℕ × Party) × Prop) (N : List (Note κ)) : Prop := y.2 ∧ ∃ n, N[y.1.1]? = some n ∧ (n.passed y.1.2).isSome ∧
  ¬ n.opened y.1.2 ∧ ∀ a n', Paired c N y.1.1 y.1.2 a → N[a]? = some n' → ¬ n'.opened (third y.1.2 c)

/-! ## The reduction -/

/-- What the reduction keeps of an instance that the byte game plays, after a delivery in which it sent `o`: the count of
its rounds, whether it stopped, and its broadcasts. -/
def shadow (r : Keygen.Run G κ Y) (i : Party) (o : Option (Sent G κ)) : Keygen.Run G κ Y :=
  r.after i (r.party i).stage (o.map fun out =>
    (fun j => (out j).bind Sum.getLeft?, { r.party i with stage := (r.party i).stage + 1 }))
/-- Plays every instance with secrets of its own, but for the instance of each honest party `i` in run `K i`, whose asks
it passes on as asks of run 0 of a byte game. The byte game has no opening, so it answers an opening of such an instance from draws of its own, and the pair is
then not clean. With the first of the two runs it starts that run, takes both broadcasts of round 0
and keeps them until the adversary asks. It lets the other honest party's broadcast through if the adversary gives one, makes
the party stop, by an empty input, if the check fails, and forms the digests itself. -/
def others (K : Party → ℕ) : (x : Call G κ ⊕ Ask G κ Yb) → List (Run G κ (Yb × Wire.Link L)) × (Party → Option (Sent G κ)) →
    GProg G κ (Wire.Ask G κ Yb) Wire.Ask.Reply
      (Two Call.Reply Ask.Reply x × List (Run G κ (Yb × Wire.Link L)) × (Party → Option (Sent G κ))) := fun x (s, z) =>
  let own x := (fun y => (y.1, y.2, z)) <$> host (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply) c C nm Mac F expandA dg x s
  match x with
  | .inr (.start ρ) => if s.length = min (K (c + 1)) (K (c + 2)) then do
      outerCall (Wire.Ask.start ρ)
      let o₁ ← outerCall (Wire.Ask.deliver 0 (c + 1) none false fun _ => none)
      let o₂ ← outerCall (Wire.Ask.deliver 0 (c + 2) none false fun _ => none)
      (fun y => (y.1, y.2.1, fun i => if i = c + 1 then o₁ else o₂)) <$> own (.inr (.start ρ))
    else own (.inr (.start ρ))
  | .inr (.deliver k i bad peer d src xs) => match s[k]? with
    | none => pure (none, s, z)
    | some r => if k ≠ K i ∨ i = c ∨ (r.run.party i).done then own (.inr (.deliver k i bad peer d src xs)) else do
      let round := (r.run.party i).stage
      let stop := round = 2 ∧ ¬ Checks c s r i d src
      let o ← if round = 0 then pure (z i) else
        outerCall (Wire.Ask.deliver 0 i (if stop then none else bad) (¬ stop ∧ (round = 1 → peer.isSome)) xs)
      (fun y => (y.1, s.set k y.2, z)) <$> (mark c dg s r i bad peer d src o (shadow r.run i o)).via oracle
  | .inr (.share k i) =>
    if k = K i ∧ k < s.length then (·, s, z) <$> outerCall (Wire.Ask.share 0 i) else own (.inr (.share k i))
  | .inr (.batch k i p x) =>
    if k = K i ∧ k < s.length then (·, s, z) <$> outerCall (Wire.Ask.batch 0 i p x) else own (.inr (.batch k i p x))
  | .inr (.link k i) =>
    if k = K i ∧ k < s.length then (·, s, z) <$> outerCall (Wire.Ask.link 0 i) else own (.inr (.link k i))
  | x => own x
/-- **The adversary of the byte game for the pair `K`**: all that lies outside these two instances. It runs `B` once, and
answers whether the guess is true and the pair is clean by its own notes. -/
def onePair (K : Party → ℕ) (B : Adversary G κ Yb Prop) : Wire.Adversary G κ Yb :=
  ((fun y => y.1 ∧ Clean c (y.2.1.map Run.note) K) <$> B.serve (others c C nm Mac F expandA dg K) ([], fun _ => none) :
    GProg G κ (Wire.Ask G κ Yb) Wire.Ask.Reply Prop)
/-- The pair of party `c + 1` in run `k₁` and party `c + 2` in run `k₂`. -/
def pair (k₁ k₂ : ℕ) : Party → ℕ := fun i => if i = c + 1 then k₁ else k₂
/-- The guess of an adversary that names an instance, if that instance is in the pair `K`. -/
def within (K : Party → ℕ) (B : Adversary G κ Yb ((ℕ × Party) × Prop)) : Adversary G κ Yb Prop :=
  (fun y => y.2 ∧ y.1.1 = K y.1.2) <$> B
/-- The terms of `Wire.Realizes` at one run, for the adversary `A` with `d` deliveries and `q` calls of the oracles. -/
def loss (A : Wire.Adversary G κ Yb) (d q : ℕ) : ℝ :=
  κ.fails + |κ.drawn.cca .closed (Wire.toCca C nm Mac F c expandA A 0)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Wire.toPrfShared C nm Mac F c expandA A)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Wire.toPrfPair C nm Mac F c expandA A)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (Wire.toPrfMac C nm Mac F c expandA A)| +
    d / 2 ^ 256 + slack G 1 d (q + d)

/-! ## The claims -/

/-- **Keys come after the check.** On all draws and answers, an instance that has answered round 2, and so holds pair keys, or
that keeps a share has passed its check. This holds by the form of the game, for every digest. -/
def Gated : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (α : Type) (B : Adversary G κ Yb α),
    Leaves (fun y => ∀ r ∈ y.2, ∀ i, 3 ≤ (r.run.party i).stage ∨ (r.run.party i).kept.isSome → (r.note.passed i).isSome)
      (play (X := Empty) (RX := fun e => e.elim) c C nm Mac F expandA dg B)
/-- **The check binds.** For every digest and every adversary that starts at most `n` runs and opens any instances, an
instance passes its check on the digest of an instance other than its one and only pair at most as often as two instances
hold one digest of different inputs, plus `n² / 2^255`. It leaves out how rare a collision is. -/
def Binds : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (α : Type) (B : Adversary G κ Yb α) (n : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    chance c C nm Mac F expandA dg (fun _ => Unbound c) B ≤
      chance c C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 255
/-- **Collisions are rare under a random oracle**: at most `(q + 301 d)² / 2^512` for an adversary with at most `d` deliveries and
`q` classical calls of the oracles. The honest parties make at most 301 calls in a delivery. -/
def Birthday : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (α : Type) (B : Adversary G κ Yb α) (d q : ℕ), B.Calls (fun x => x matches .inr (.deliver ..)) d → B.Calls Sum.isLeft q →
    chance c C nm Mac F expandA byOracle (fun _ => Collides) B ≤ (q + 301 * d) ^ 2 / 2 ^ 512
/-- **One pair is one run of the byte game.** For every digest, adversary and pair `K`, the chance that the guess is true and
the pair is clean equals the chance of `onePair` in the byte game. The claim rests on no assumption, and says nothing of a
pair that is not clean. -/
def OnePair : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (B : Adversary G κ Yb Prop) (K : Party → ℕ),
    chance c C nm Mac F expandA dg (fun g N => g ∧ Clean c N K) B =
      Wire.realPr C nm Mac F c expandA (onePair c C nm Mac F expandA dg K B)
/-- **The counts.** If the digest makes at most one call, `onePair` starts one run, makes two deliveries more than the
adversary, and at most 301 more calls of the oracles for each delivery. It leaves out the reads, and steps. -/
def Counts : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (B : Adversary G κ Yb Prop) (K : Party → ℕ) (d q : ℕ), (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) →
    B.Calls (fun x => x matches .inr (.deliver ..)) d → B.Calls Sum.isLeft q →
    (onePair c C nm Mac F expandA dg K B).Calls (fun x => x matches .inr (.start _)) 1 ∧
      (onePair c C nm Mac F expandA dg K B).Calls (fun x => x matches .inr (.deliver ..)) (d + 2) ∧
      (onePair c C nm Mac F expandA dg K B).Calls Sum.isLeft (q + 301 * d)
/-- **A win on a named instance is a win in the byte game.** For every digest and every adversary that starts at most `n`
runs, the chance of `Wins` is at most the sum, over the `n²` pairs, of the chance of `onePair` in the byte game, plus the chance
of a collision of the digest and `n² / 2^255`. It leaves out what the guess means: that is the adversary's, which may hold the
batches, signing and the test of a forgery. The terms of the sum do not ask that a check passed, so they are small only for
such a guess. -/
def Reduces : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (B : Adversary G κ Yb ((ℕ × Party) × Prop)) (n : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    chance c C nm Mac F expandA dg (Wins c) B ≤
      ∑ k₁ ∈ range n, ∑ k₂ ∈ range n,
        Wire.realPr C nm Mac F c expandA (onePair c C nm Mac F expandA dg (pair c k₁ k₂) (within (pair c k₁ k₂) B)) +
      chance c C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 255
/-- **A clean pair realizes the ideal key generation.** Let the records of the batches be read off raw values of `F` by any
function `rd`, as in `Wire.RealizesRead`. For every digest of at most one call, pair `K` and adversary with at most `d` deliveries
and `q` calls of the oracles, the chance that the guess is true and the pair is clean differs from the chance of `onePair`, behind
`Wire.toLink`, in the ideal game by at most the terms of one run. It leaves out the other instances, which stay real, and what
`Wire.RealizesRead` leaves out: among it the step from `F` to KMAC. -/
def Realizes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yr Yb : Type) [Fintype Yr] [Nonempty Yr] [Fintype Yb] [Nonempty Yb] (rd : Yr → Yb) (L : ℕ)
    (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
    (F : Str32 → Name → (Yr × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party) (dg : Digest G κ)
    (B : Adversary G κ Yb Prop) (K : Party → ℕ) (d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) → B.Calls (fun x => x matches .inr (.deliver ..)) d → B.Calls Sum.isLeft q →
    let A := Wire.through rd (onePair c C nm Mac (Wire.readBy rd F) expandA dg K B)
    |chance c C nm Mac (Wire.readBy rd F) expandA dg (fun g N => g ∧ Clean c N K) B -
        idealPr F c expandA (Wire.toLink C nm Mac F c A)| ≤ loss c C nm Mac F expandA A (d + 2) (q + 301 * d)

end Nunatak.Engine.Keygen.Bind
