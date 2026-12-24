import Nunatak.Engine.Keygen.Statement.Game
/-! # The links of key generation as bytes

The real game of `Statement.Game` takes the link between the two honest parties as private and authenticated in order, and
carries the heads of a message as values. The design makes all three links out of pads and tags under the pair keys
(specs/nunatak.md, section 7, Messages). This file states the game in which each message from round 2 on travels as bytes on
an open network, and the claim that it realizes the ideal key generation.

**The bytes.** A *code* writes a body as bytes and reads it back. Party `i` sends its body of round `r`, with bytes `m`, as
`(m xor pad) ‖ tag`. The tag is the MAC of `heads ‖ m` under the key of the link's pair key for the *place* `(r, i)`, and the
pad is the start of that pair key's stream for the place at the name `nm(sid, tag)` (`wrap`). The heads do not travel. The
receiver tests the length, takes off the pad that the tag names, decodes, forms the heads that it expects, and stops unless
the tag holds on them (`unwrap`). The adversary sees the bytes of each message, and from round 2 on it gives an honest party
any bytes as from either other party, also those of another run or round. The games of this file build on `Mode`, `Run`,
`inboxOf` and `runStep` of `Statement.Game` and on `PState.take` of `Statement.Party`.

**The PRF, the MAC and the names.** The record of a pair key under a name holds, beside the values of `Statement.Basic`, a key
of the MAC and a pad for each place (`Link`). The games read the keys at the run's name and the pads at names of pads, and the
claims hold when two such names meet. The MAC (KMAC in the design) is any function, and the claims pay one term for it as a
PRF under uniform keys: the tag travels in the clear, so it must hide the body as well as bind it. The name of a pad
(SHA3-512 in the design) is any function, of which the claims need nothing: an honest party sends one message at each place.

**The claims.** `Links`: with the honest pair's records from random functions, the byte game is the game with the ideal link,
played by `toLink`, up to the MAC's term and one guessed tag for each delivery. `toLink` runs the adversary once. It shows
uniform bytes for a body between the honest parties, relays the body when those bytes arrive at their place, and stops the
receiver at any other bytes. On a link with the corrupt party it wraps and unwraps itself, with the key that the real game
shows, and forms the heads that the honest end expects from what that end sent the corrupt party. `Counts` counts its asks,
and the tags that the solver against the MAC asks.
`Realizes` joins these with the steps for ML-KEM and `F`, taken on the byte game, and with `Keygen.Simulates`.
`RealizesRead` is the form for a record of the batches that is read off raw bytes.

**Costs.** `toPrfMac` asks at most `2 d` tags in `d` deliveries (`Counts`), so it uses at most `2 d` keys: 8 or 9 in a run whose
bytes are all carried, each at most twice. A hybrid from many keys to one pays the number of keys as a factor. An answer to a
solver against `F` is a whole record, also at the name of a pad: the batches' part `Yb` (as raw streams, 5,123,456 bytes
for a seed, and 2,050 pads of the signers' link) and 27 pads of `L` bytes (0.93 MB at the design's `L = 34,529`), of which a party reads one field. In a delivery
`toPrfPair` asks records at up to two new names of pads, where `toPrfMac` draws one pad each. Each read of a batch's record of
the honest pair costs both a whole record, and `n`, `d` and `q` do not bound such reads. Each solver of `RealizesRead` also runs
the reader at each such read. The term of `toCca` is one of IND-CPA (`Statement.Passive`). The keys, the sizes and the calls of the
solvers against ML-KEM and `F` are not counted in a claim.

**Limits of the terms for `F`.** As in `Statement.Game`, they ask `F` to look uniform as one record, and `Ask.batch` shows the
batches' part of a record whole. With the design's record of a batch as `Yb`, which has slots that are always zero, the term
of `toPrfPair` is not small once the adversary reads one such record of the honest pair, already at one run, and `Realizes`
then bounds nothing. `RealizesRead` mends this: the design's record is read off raw bytes of the streams by any function
`rd`, the terms for `F` are on the raw values (the batches' part raw; key generation's own values, the links' keys and pads
still as records), and the ideal game shows `rd` of uniform raw bytes. The design's reader on raw bytes (`Whole.Raw`) gives
the design's record only if no sampler runs past the bytes read (`Whole.Exact`), a term that `RealizesRead` does not carry.
`Whole.Bytes.Witness.Reader` shows the void bound, the instance at the design's reader and the need of that condition.
**No step here ties `F` to KMAC**: the values of key generation come from samplers on labelled streams, and a record of fixed
size costs a further term for a sampler that runs past it. `Nunatak.Whole.Bytes.Kmac` takes that step at raw values,
and counts the keys and queries of both solvers. `Nunatak.Whole.Bytes` (its `realizes'` and `unforgeable'`) rests a bound
on forgeries on `Realizes` at raw values. `Links` and `Counts` have no term for `F`.

**Modelling choices, each the model's and not the specification's.** The broadcasts of rounds 0 and 1 travel as values on
ideal links, as in the real game: an honest party takes the other's broadcast of the same run or none, and the bytes of a
delivery are not read until round 2 has been sent. That these links are authenticated and bound to the run, and that a
party's own draws are uniform, is taken as given (`Statement.Bind` puts the design's check in place of the binding). An input holds the bytes of each sender apart, where the design joins them
after the round's number. The receiver decodes a body before it tests the tag, where the design tests the tag first; it stops
in that round if either fails, and a stop does not show its kind. The design keeps the dealer's opening of `t` of round 6 as
bytes and refuses a value out of range only in round 8; the code that stands for it reads such bytes as an opening of the
other kind, which `PState.takeT` refuses in round 8. The tie to the program gives that code (`readBody` and `readT` of
`Refine.Nunatak`); the witnesses give codes found by counting. The digest of the dealing that heads a signer's first body enters the
tag as the code's bytes of the decoded digest, which are the bytes received for a code that reads each digest from one string
alone. The MAC of the links is a function apart from the oracles of `Statement.Basic`, where the design tells its uses of KMAC
apart by labels and keys.

**What is left out.** What `Statement.Game` leaves out: among it a party whose state is copied or restored, the case for
which the design names a pad by its tag. The links of an import, timing, and calls in superposition. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb X : Type} {RX : X → Type} {L : ℕ}

/-! ## Codes, tags and pads -/

/-- The kind of the body that party `i` sends party `j` in round `r` under the roles `ρ`, or `none` if it sends none: the
table of messages of the specification, from round 2 on. -/
def due (ρ : Roles) (r : ℕ) (i j : Party) : Option Kind :=
  let a := ρ.symm i
  let b := ρ.symm j
  if i = j then none else match r with
  | 2 => if a = 2 then none else if b ≠ 2 then some .digests else if a = 0 then some .dealt else some .signer
  | 3 => if a = 2 then (if b = 0 then some .digestsFinal else some .signerFinal) else if b = 2 then some .final else none
  | 4 => if a ≠ 2 ∧ b ≠ 2 then some .final else none
  | 5 => if a ≠ 0 then some .rho else none
  | 6 => if a = 0 then some (.rhoT (decide (i = j + 1))) else none
  | 7 => if a ≠ 0 then some (.t (decide (i = j + 1))) else none
  | 8 => some .echo
  | _ => none
/-- The body `b` has the kind that is due from `i` to `j` in round `r`, and its levels fit. -/
def Due (ρ : Roles) (r : ℕ) (i j : Party) (b : Body G) : Prop :=
  due ρ r i j = some b.kind ∧ ∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2
/-- A code of bodies as bytes, for pads of `L` bytes. It writes a body, reads the bytes of a body from `i` to `j` in round
`r`, and gives the length of that body. Digests have 64 bytes each, and no two have the same. Each body that is due has the
length of its place and reads back as itself. -/
structure Code (G : FieldQ) (L : ℕ) where
  (enc : Body G → Bytes) (dec : Roles → ℕ → Party → Party → Bytes → Option (Body G)) (len : Roles → ℕ → Party → Party → ℕ)
  (dig : Str64 → Bytes)
  (dig_injective : Injective dig) (dig_length : ∀ g, (dig g).length = 64) (len_le : ∀ ρ r i j, len ρ r i j ≤ L)
  reads : ∀ ρ r i j b, Due ρ r i j b → (enc b).length = len ρ r i j ∧ dec ρ r i j (enc b) = some b
/-- The bytes of the heads: the digest of the dealing, then the six digests of a proof, each if it is there. -/
def Code.heads (C : Code G L) (hd : Heads) : Bytes := hd.1.elim [] C.dig ++ hd.2.elim [] fun g => (List.ofFn g).flatMap C.dig
/-- A tag: 32 bytes. -/
abbrev Tag := Fin 32 → Fin 256
/-- A pad: `L` bytes. -/
abbrev Pad (L : ℕ) := Fin L → Fin 256
/-- The place of a message on its link: its round and its sender. -/
abbrev Place := Fin 9 × Party
/-- The place of the message of party `i` in round `r`. -/
def place (r : ℕ) (i : Party) : Place := (Fin.ofNat 9 r, i)
/-- What a pair key gives the links under a name: for each place a key of the MAC (`nunatak/keygen-link`), read at the run's
name, and a pad (`nunatak/keygen-pad`), read at the name of a pad. -/
abbrev Link (L : ℕ) := (Place → Str32) × (Place → Pad L)
/-- Bytes with the start of a pad added, byte by byte, by XOR. -/
def addPad (x : Bytes) (pad : Pad L) : Bytes := List.zipWith (· ^^^ ·) x (List.ofFn pad)

/-! ## Wrapping and unwrapping -/

/-- The heads that a party expects on the message of party `j` in round `r`, once it keeps the body, as `PState.take` forms
them. -/
def headsFrom (st : PState G κ) (r : ℕ) (j : Party) : PProg G κ Heads := do
  let a := st.roles.symm j
  let δ ← if a = 0 then pure none else some <$> st.delta a
  let g ← match finalOf r a st.role with
    | some p => some <$> st.myDigests p
    | none => pure none
  pure (δ, g)
/-- What one end of a link asks for one message: the tag of some bytes, the pad under a name, and the heads that the
receiver expects on a body. -/
inductive LCall (G : FieldQ) | tag (y : Bytes) | pad (name : Str64) | heads (b : Body G)
/-- The answers. The heads are missing if the receiver cannot form them. -/
abbrev LCall.Reply (L : ℕ) : LCall G → Type | .tag _ => Tag | .pad _ => Pad L | .heads _ => Option Heads
/-- A program of one end of a link. -/
abbrev LProg (G : FieldQ) (L : ℕ) := Prog (LCall G) (LCall.Reply L)
section Wrap
variable (C : Code G L) (nm : Str64 → Bytes → Str64)
/-- The bytes that carry the body `b` with the heads `hd` in the run named `sid`: the body under the pad that the tag names,
then the tag of the heads and the body. -/
def wrap (sid : Str64) (hd : Heads) (b : Body G) : LProg G L Bytes := do
  let t ← call (R := LCall.Reply L) (.tag (C.heads hd ++ C.enc b))
  let p ← call (R := LCall.Reply L) (.pad (nm sid (List.ofFn t)))
  pure (addPad (C.enc b) p ++ List.ofFn t)
/-- The message that the bytes `x` from `j` to `i` in round `r` carry, or `none` if they are refused: they must have the
length of the place, decode once the pad that the tag names is off, and bear the tag of the expected heads and the body. -/
def unwrap (ρ : Roles) (sid : Str64) (r : ℕ) (j i : Party) (x : Bytes) : LProg G L (Option (Msg G κ)) :=
  let n := C.len ρ r j i
  if x.length = n + 32 then do
    let m := addPad (x.take n) (← call (R := LCall.Reply L) (.pad (nm sid (x.drop n))))
    match C.dec ρ r j i m with
    | none => pure none
    | some b => do
      match ← call (R := LCall.Reply L) (.heads b) with
      | none => pure none
      | some hd => do
        let t ← call (R := LCall.Reply L) (.tag (C.heads hd ++ m))
        pure (if List.ofFn t = x.drop n then some (.body hd b) else none)
  else pure none
/-- A message as it travels: a broadcast as a value, and a body as bytes. -/
def travel (sid : Str64) : Option (Msg G κ) → LProg G L (Option (Msg G κ ⊕ Bytes))
  | some (.body hd b) => (fun x => some (.inr x)) <$> wrap C nm sid hd b
  | o => pure (o.map .inl)
/-- What arrives from `j`: no message if no bytes come, the message that the bytes carry, or `none` if they are refused. -/
def arrive (ρ : Roles) (sid : Str64) (r : ℕ) (j i : Party) : Option Bytes → LProg G L (Option (Option (Msg G κ)))
  | none => pure (some none)
  | some x => Option.map some <$> unwrap C nm ρ sid r j i x
end Wrap

/-! ## The byte game -/

/-- The asks of the adversary to the honest parties. -/
inductive Ask (G : FieldQ) (κ : Kem) (Yb : Type)
  /-- Starts a run in the given roles. -/
  | start (roles : Roles)
  /-- Gives honest party `i` of run `k` the input of its next round. For the broadcasts of rounds 0 and 1 it is the corrupt
  party's message `bad` and, if `honest`, the other honest party's, as in the real game. For the later rounds it is the
  bytes `xs j` from each other party `j`. -/
  | deliver (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes)
  /-- Reads the share that honest party `i` kept in run `k`. -/
  | share (k : ℕ) (i : Party)
  /-- Reads, once honest party `i` of run `k` has kept its share, the record of the batches under its pair key `K_p` at the
  name `x` of a batch. -/
  | batch (k : ℕ) (i p : Party) (x : Str64)
  /-- Reads honest party `i`'s `sid` and pair key with the corrupt party, once it has formed them. -/
  | link (k : ℕ) (i : Party)
/-- The answers: what an honest party sends each other party, as it travels, or `none` if it stops or has nothing to take;
a share; a record; a `sid` with a pair key. -/
abbrev Ask.Reply : Ask G κ Yb → Type
  | .start _ => Unit
  | .deliver .. => Option (Party → Option (Msg G κ ⊕ Bytes))
  | .share .. => Option Share
  | .batch .. => Option Yb
  | .link .. => Option (Str64 × Str32)
/-- An adversary of the byte game. -/
abbrev Adversary (G : FieldQ) (κ : Kem) (Yb : Type) := Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) Prop
/-- Where a game takes the honest pair's tags and pads in a run: from the records of its pair key (`byRecord`), or from
outer calls, at the run's name and the place (`outer`). -/
inductive LinkSource (G : FieldQ) (κ : Kem) (X : Type) (RX : X → Type) (L : ℕ) : Type 1
  | byRecord
  | outer (tag : Str64 → Place → Bytes → GProg G κ X RX Tag) (pad : Str64 → Place → Str64 → GProg G κ X RX (Pad L))
/-- The answers to one end of a link, on the tables of its run. -/
abbrev LHost (G : FieldQ) (κ : Kem) (Yb X : Type) (RX : X → Type) (L : ℕ) :=
  (x : LCall G) → Tables G (Yb × Link L) → GProg G κ X RX (x.Reply L × Tables G (Yb × Link L))

variable [Fintype Yb] [Nonempty Yb] (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The links' part of the record of the pair key `K_p` of a party in the state `st`, at the name `x`: `F` under the key,
but for the honest pair's key as the mode `m` says. -/
def linkAt (m : Mode G κ (Yb × Link L) X RX) (st : PState G κ) (p : Party) (x : Str64) (T : Tables G (Yb × Link L)) :
    GProg G κ X RX (Link L × Tables G (Yb × Link L)) :=
  if p = c then (fun v => (v.1.1.2, v.2)) <$> valsRec F m.vals (st.keys p) st.sid (.inr x) T
  else pure ((F (st.keys p) (.inr x)).1.2, T)
/-- The answers to honest party `i` of run `r` for its message of round `rd` on the link with party `j`, sent by `w` (`i` or
`j`). A tag is the MAC under the link's key for the place and a pad is the link's pad for the place, but for the honest pair as
`src` says. The heads are those that `i` forms. -/
def linkHost (m : Mode G κ (Yb × Link L) X RX) (src : LinkSource G κ X RX L) (r : Run G κ (Yb × Link L)) (i : Party)
    (rd : ℕ) (j w : Party) : LHost G κ Yb X RX L
  | .tag y, T => match (if third i j = c then src else .byRecord) with
    | .outer tag _ => (·, T) <$> tag (r.party i).sid (place rd w) y
    | .byRecord => (fun v => (Mac (v.1.1 (place rd w)) y, v.2)) <$> linkAt F c m (r.party i) (third i j) (r.party i).sid T
  | .pad x, T => match (if third i j = c then src else .byRecord) with
    | .outer _ pad => (·, T) <$> pad (r.party i).sid (place rd w) x
    | .byRecord => (fun v => (v.1.2 (place rd w), v.2)) <$> linkAt F c m (r.party i) (third i j) x T
  | .heads b, T => (headsFrom ((r.party i).keep rd j b) rd j).run.serve (answer F c m r i) T
/-- The two messages between honest party `i` and the others: `a` with the corrupt party, and `b` with the other honest
party. -/
def pairUp {α : Type} (i : Party) (a b : Option α) : Party → Option α :=
  fun j => if j = c then a else if j = third i c then b else none
/-- Honest party `i`'s input in run `r`, or `none` if it refuses bytes: the broadcasts as in the real game, and from round 2
on what arrives from the corrupt party and from the other honest party. -/
def receive (m : Mode G κ (Yb × Link L) X RX) (src : LinkSource G κ X RX L) (r : Run G κ (Yb × Link L)) (i : Party)
    (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) :
    GProg G κ X RX (Option (Outbox G κ) × Run G κ (Yb × Link L)) :=
  let st := r.party i
  let take (j : Party) := (arrive (κ := κ) C nm st.roles st.sid (st.stage - 1) j i (xs j)).serve
    (linkHost Mac F c m src r i (st.stage - 1) j j)
  if st.stage ≤ 2 then pure (some (inboxOf c r i bad honest), r) else do
    let (a, T) ← take c r.tables
    let (b, T) ← take (third i c) T
    pure (a.bind fun a => b.map fun b => pairUp c i a b, { r with tables := T })
/-- Honest party `i`'s messages `out` of round `rd` as they travel, in the run `r` after its step. -/
def send (m : Mode G κ (Yb × Link L) X RX) (src : LinkSource G κ X RX L) (r : Run G κ (Yb × Link L)) (i : Party) (rd : ℕ)
    (out : Outbox G κ) : GProg G κ X RX ((Party → Option (Msg G κ ⊕ Bytes)) × Run G κ (Yb × Link L)) := do
  let put (j : Party) := (travel C nm (r.party i).sid (out j)).serve (linkHost Mac F c m src r i rd j i)
  let (a, T) ← put c r.tables
  let (b, T) ← put (third i c) T
  pure (pairUp c i a b, { r with tables := T })
/-- One delivery to honest party `i` of run `r`: it receives, takes its step and sends. It stops if it refuses bytes or its
input. -/
def deliver (m : Mode G κ (Yb × Link L) X RX) (src : LinkSource G κ X RX L) (r : Run G κ (Yb × Link L)) (i : Party)
    (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) :
    GProg G κ X RX (Option (Party → Option (Msg G κ ⊕ Bytes)) × Run G κ (Yb × Link L)) := do
  let s := (r.party i).stage
  let (ib, r) ← receive C nm Mac F c m src r i bad honest xs
  let (o, r) ← ib.elim (pure (none, r)) (runStep F c expandA m r i fun _ => none)
  o.elim (pure (none, r.after i s o)) fun x => (fun y => (some y.1, y.2)) <$> send C nm Mac F c m src (r.after i s o) i s x.1
/-- **The honest parties with the links as bytes**, with the mode `mode k` and the source `src k` for run `k`. Starts and
reads are those of the real game's host; of a record at a name of a batch, the batches' part is shown. -/
def host (mode : ℕ → Mode G κ (Yb × Link L) X RX) (src : ℕ → LinkSource G κ X RX L) :
    (x : Call G κ ⊕ Ask G κ Yb) → List (Run G κ (Yb × Link L)) →
      GProg G κ X RX (Two Call.Reply Ask.Reply x × List (Run G κ (Yb × Link L)))
  | .inl x, s => Keygen.host F c expandA mode (.inl x) s
  | .inr (.start roles), s => Keygen.host F c expandA mode (.inr (.start roles)) s
  | .inr (.deliver k i bad honest xs), s => match s[k]? with
    | none => pure (none, s)
    | some r => if i = c ∨ (r.party i).done then pure (none, s) else
      (fun y => (y.1, s.set k y.2)) <$> deliver C nm Mac F c expandA (mode k) (src k) r i bad honest xs
  | .inr (.share k i), s => Keygen.host F c expandA mode (.inr (.share k i)) s
  | .inr (.batch k i p x), s => (fun y => (y.1.map (·.1), y.2)) <$> Keygen.host F c expandA mode (.inr (.batch k i p x)) s
  | .inr (.link k i), s => Keygen.host F c expandA mode (.inr (.link k i)) s
/-- The byte game with the modes `mode` and the sources `src`, its outer calls left open. -/
def play (mode : ℕ → Mode G κ (Yb × Link L) X RX) (src : ℕ → LinkSource G κ X RX L) (B : Adversary G κ Yb) :
    GProg G κ X RX Prop :=
  Prod.fst <$> B.serve (host C nm Mac F c expandA mode src) []
/-- The chance of the adversary's guess in the byte game with the mode `m` in every run, with random oracles. -/
def chance (m : Mode G κ (Yb × Link L) Empty fun e => e.elim) (B : Adversary G κ Yb) : ℝ :=
  (Env.random Call.law).Pr ((play C nm Mac F c expandA (fun _ => m) (fun _ => .byRecord) B).via fun
    | .inl x => call x
    | .inr e => e.elim)
/-- **The byte game**: ML-KEM and `F` as in the real game. -/
def realPr (B : Adversary G κ Yb) : ℝ := chance C nm Mac F c expandA .real B
/-- The byte game in which every run's honest pair takes its pair key and its records from random functions. -/
def simPr (B : Adversary G κ Yb) : ℝ := chance C nm Mac F c expandA .sim B

/-! ## The adversary of the game with the ideal link -/

/-- What `toLink` keeps of a run: the roles; the rounds that each honest party has answered, and whether it stopped; by round
and honest party, its message to the corrupt party, the body that it took from the corrupt party, and the bytes shown for its
message to the other honest party. -/
structure Note (G : FieldQ) (κ : Kem) where
  (roles : Roles) (stage : Party → ℕ) (stopped : Party → Bool)
  (seen : ℕ → Party → Option (Msg G κ)) (gave : ℕ → Party → Option (Body G)) (shown : ℕ → Party → Option Bytes)
/-- A program that calls the oracles and asks the real game. -/
abbrev Above (G : FieldQ) (κ : Kem) (Yb : Type) := Prog (Call G κ ⊕ Keygen.Ask G κ Yb) (Two Call.Reply Keygen.Ask.Reply)
/-- One ask of the real game. -/
def askReal {Y : Type} (x : Keygen.Ask G κ Y) : Above G κ Y x.Reply := call (R := Two Call.Reply Keygen.Ask.Reply) (.inr x)
/-- One call of an oracle. -/
def askOracle {Y : Type} (x : Call G κ) : Above G κ Y x.Reply := call (R := Two Call.Reply Keygen.Ask.Reply) (.inl x)
/-- The heads that honest party `i`, with the name and key `l` on its link with the corrupt party, expects on that party's
body `b` of round `r`. The dealer forms a signer's digest of the dealing from the key and from the values that it dealt that
signer, and a signer reads it at the head of the other signer's first body. The digests of a proof are those in the heads of
`i`'s own message of that round. -/
def expected (n : Note G κ) (l : Str64 × Str32) (r : ℕ) (i : Party) (b : Body G) : Above G κ (Yb × Link L) (Option Heads) := do
  let a := n.roles.symm c
  let v := (F l.2 (.inr l.1)).2
  let dealt : Option Dealt := if a = 1 then some v.dealt else match n.seen 2 i with
    | some (.body _ (.dealt o _)) => some o
    | _ => none
  let δ : Option (Option Str64) ←
    if a = 0 then pure (some none)
    else if i = n.roles 0 then dealt.elim (pure none) fun o => (some ∘ some) <$> askOracle (.digest v.held (.held o))
    else pure (((if r = a + 1 then some b else n.gave (a + 1) i).bind Body.head).map some)
  let g : Option (Option (Fin 6 → Str64)) := match finalOf r a (n.roles.symm i), n.seen r i with
    | none, _ => some none
    | some _, some (.body hd _) => some hd.2
    | some _, _ => none
  pure (δ.bind fun δ => g.map (δ, ·))
/-- The answers to an end of the link of honest party `i` with the corrupt party, whose name and key are `l`, for the message
of round `r` sent by `w`. -/
def foe (n : Note G κ) (l : Str64 × Str32) (r : ℕ) (i w : Party) : (x : LCall G) → Above G κ (Yb × Link L) (x.Reply L)
  | .tag y => pure (Mac ((F l.2 (.inr l.1)).1.2.1 (place r w)) y)
  | .pad x => pure ((F l.2 (.inr x)).1.2.2 (place r w))
  | .heads b => expected F c n l r i b
/-- The input that `toLink` asks the real game to give party `i` of run `k`. From round 2 on it unwraps the corrupt party's
bytes, and relays the other honest party's message if its bytes are those shown. If bytes are refused, it gives a broadcast
in place of a body, at which the party stops. -/
def input (n : Note G κ) (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) :
    Above G κ (Yb × Link L) (Option (Msg G κ) × Bool) :=
  let r := n.stage i - 1
  let h := third i c
  if n.stage i ≤ 2 then pure (bad, honest) else do
    let l := (← askReal (.link k i)).getD 0
    let a ← (arrive (κ := κ) C nm n.roles l.1 r c i (xs c)).via (foe Mac F c n l r i c)
    pure (match a with
      | some a => if xs h = none ∨ xs h = n.shown r h then (a, (xs h).isSome) else (some (.cts []), false)
      | none => (some (.cts []), false))
/-- The whole message that the real game shows, if it shows one. -/
def whole : Option (Shown G κ) → Option (Msg G κ)
  | some (.msg m) => some m
  | _ => none
/-- The body of a message. -/
def bodyOf : Option (Msg G κ) → Option (Body G)
  | some (.body _ b) => some b
  | _ => none
/-- How `toLink` answers the adversary of the byte game. After a step it wraps the message to the corrupt party, and shows
uniform bytes of the due length for a body to the other honest party. -/
def layer : (x : Call G κ ⊕ Ask G κ Yb) → List (Note G κ) →
    Above G κ (Yb × Link L) (Two Call.Reply Ask.Reply x × List (Note G κ))
  | .inl x, N => (·, N) <$> askOracle x
  | .inr (.start ρ), N => do
    askReal (.start ρ)
    pure ((), N ++ [⟨ρ, fun _ => 0, fun _ => false, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩])
  | .inr (.deliver k i bad honest xs), N => match N[k]? with
    | none => pure (none, N)
    | some n => if i = c ∨ n.stopped i ∨ 10 ≤ n.stage i then pure (none, N) else do
      let (s, h) := (n.stage i, third i c)
      let (bad, honest) ← input C nm Mac F c n k i bad honest xs
      match ← askReal (.deliver k i bad honest) with
      | none => pure (none, N.set k { n with stopped := update n.stopped i true })
      | some view => do
        let l := (← askReal (.link k i)).getD 0
        let a ← (travel C nm l.1 (whole (view c))).via (foe Mac F c n l s i i)
        let x ← List.ofFn <$> sample (unif (Fin (C.len n.roles s i h + 32) → Fin 256))
        let b : Option (Msg G κ ⊕ Bytes) := (view h).map fun | .msg m => .inl m | .kind _ => .inr x
        pure (some (pairUp c i a b), N.set k { n with
          stage := update n.stage i (s + 1)
          seen := update n.seen s (update (n.seen s) i (whole (view c)))
          gave := update n.gave (s - 1) (update (n.gave (s - 1)) i (bodyOf bad))
          shown := update n.shown s (update (n.shown s) i (b.bind Sum.getRight?)) })
  | .inr (.share k i), N => (·, N) <$> askReal (.share k i)
  | .inr (.batch k i p x), N => (fun y => (y.map (·.1), N)) <$> askReal (.batch k i p x)
  | .inr (.link k i), N => (·, N) <$> askReal (.link k i)
/-- **The adversary of the game with the ideal link**: it runs the adversary of the byte game once. -/
def toLink (B : Adversary G κ Yb) : Keygen.Adversary G κ (Yb × Link L) :=
  (Prod.fst <$> B.serve (layer C nm Mac F c) [] : Above G κ (Yb × Link L) Prop)

/-! ## The solvers -/

/-- The solver against ML-KEM for run `k`: `Keygen.toCca` on the byte game. -/
def toCca (B : Adversary G κ Yb) (k : ℕ) (y : κ.drawn.EK × κ.drawn.CT × Str32) :
    Prog (Empty ⊕ κ.drawn.CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop :=
  aside Call.law ((play C nm Mac F c expandA (ccaModes k y.1 y.2.1 y.2.2) (fun _ => .byRecord) B).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Option Str32) Call.Reply) (.inr x)
    | .inr d => call (R := Two (Two (fun _ => Unit) fun _ => Option Str32) Call.Reply) (.inl (.inr d)))
/-- The solver against `F` under the shared secrets: `Keygen.toPrfShared` on the byte game. -/
def toPrfShared (B : Adversary G κ Yb) :
    Prog (Empty ⊕ PrfCall ℕ) (Two (fun _ => Unit) fun _ => (Yb × Link L) × KRec G) Prop :=
  aside Call.law ((play C nm Mac F c expandA (fun k => ⟨.uniform, .outer fun _ x => outerCall (k, x), .byF⟩)
    (fun _ => .byRecord) B).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => (Yb × Link L) × KRec G) Call.Reply) (.inr x)
    | .inr y => call (R := Two (Two (fun _ => Unit) fun _ => (Yb × Link L) × KRec G) Call.Reply) (.inl (.inr y)))
/-- The solver against `F` under the pair keys: `Keygen.toPrfPair` on the byte game. It reads the links' keys and pads from
its challenge too. -/
def toPrfPair (B : Adversary G κ Yb) :
    Prog (Empty ⊕ PrfCall (ℕ × Str64)) (Two (fun _ => Unit) fun _ => (Yb × Link L) × KRec G) Prop :=
  aside Call.law ((play C nm Mac F c expandA (fun k => ⟨.uniform, .random, .outer fun s x => outerCall ((k, s), x)⟩)
    (fun _ => .byRecord) B).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => (Yb × Link L) × KRec G) Call.Reply) (.inr x)
    | .inr y => call (R := Two (Two (fun _ => Unit) fun _ => (Yb × Link L) × KRec G) Call.Reply) (.inl (.inr y)))
/-- The handle of a key of the MAC between honest parties: the run, the run's name and the place. -/
abbrev Handle := ℕ × Str64 × Place
/-- The outer calls of the solver against the MAC: a record of the honest pair, a pad, and a tag. -/
abbrev MacCall := PrfCall (ℕ × Str64) ⊕ (Handle × Str64) ⊕ (Handle × Bytes)
/-- Their answers. -/
abbrev MacCall.Reply (G : FieldQ) (Yb : Type) (L : ℕ) : MacCall → Type :=
  Two (fun _ => (Yb × Link L) × KRec G) (Two (fun _ => Pad L) fun _ => Tag)
/-- One outer call of the solver against the MAC. -/
def askMac (y : MacCall) : GProg G κ MacCall (MacCall.Reply G Yb L) (MacCall.Reply G Yb L y) := outerCall y
/-- The byte game in which the honest pair's records, pads and tags are outer calls. -/
def macPlay (B : Adversary G κ Yb) : GProg G κ MacCall (MacCall.Reply G Yb L) Prop :=
  play C nm Mac F c expandA (fun k => ⟨.uniform, .random, .outer fun s x => askMac (.inl ((k, s), x))⟩)
    (fun k => .outer (fun s pl y => askMac (.inr (.inr ((k, s, pl), y)))) fun s pl x => askMac (.inr (.inl ((k, s, pl), x)))) B
/-- What the solver against the MAC draws itself: the oracles, the records and the pads. -/
abbrev OwnCall (G : FieldQ) (κ : Kem) := Call G κ ⊕ PrfCall (ℕ × Str64) ⊕ (Handle × Str64)
/-- Their values. -/
abbrev OwnCall.Reply (Yb : Type) (L : ℕ) : OwnCall G κ → Type :=
  Two Call.Reply (Two (fun _ => (Yb × Link L) × KRec G) fun _ => Pad L)
/-- Their laws: that of each oracle, and uniform records and pads. -/
def OwnCall.law : (x : OwnCall G κ) → PMF (OwnCall.Reply Yb L x)
  | .inl x => x.law
  | .inr (.inl _) => unif _
  | .inr (.inr _) => unif _
/-- **The solver against the MAC** as a PRF under many keys: the honest pair of each run reads its records and its pads from
random functions that the solver draws, and its tags from the challenge, at the handle of the run, its name and the place. -/
def toPrfMac (B : Adversary G κ Yb) : Prog (Empty ⊕ Handle × Bytes) (Two (fun _ => Unit) fun _ => Tag) Prop :=
  aside OwnCall.law ((macPlay C nm Mac F c expandA B).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Tag) (OwnCall.Reply Yb L)) (.inr (.inl x))
    | .inr (.inl y) => call (R := Two (Two (fun _ => Unit) fun _ => Tag) (OwnCall.Reply Yb L)) (.inr (.inr (.inl y)))
    | .inr (.inr (.inl y)) => call (R := Two (Two (fun _ => Unit) fun _ => Tag) (OwnCall.Reply Yb L)) (.inr (.inr (.inr y)))
    | .inr (.inr (.inr y)) => call (R := Two (Two (fun _ => Unit) fun _ => Tag) (OwnCall.Reply Yb L)) (.inl (.inr y)))

/-! ## Records read off raw bytes -/

/-- The function `F` with the batches' part of each record read by `rd`. -/
def readBy {Yr : Type} (rd : Yr → Yb) (F : Str32 → Name → (Yr × Link L) × KRec G) : Str32 → Name → (Yb × Link L) × KRec G :=
  fun K x => ((rd (F K x).1.1, (F K x).1.2), (F K x).2)
/-- The adversary that runs `B` once, passes its asks on, and shows it `rd` of each record of a batch. -/
def through {Yr : Type} (rd : Yr → Yb) (B : Adversary G κ Yb) : Adversary G κ Yr :=
  B.via fun
    | .inl x => call (R := Two Call.Reply Ask.Reply) (.inl x)
    | .inr (.start ρ) => call (R := Two Call.Reply Ask.Reply) (.inr (.start ρ))
    | .inr (.deliver k i bad honest xs) => call (R := Two Call.Reply Ask.Reply) (.inr (.deliver k i bad honest xs))
    | .inr (.share k i) => call (R := Two Call.Reply Ask.Reply) (.inr (.share k i))
    | .inr (.batch k i p x) => Option.map rd <$> call (R := Two Call.Reply (Ask.Reply (Yb := Yr))) (.inr (.batch k i p x))
    | .inr (.link k i) => call (R := Two Call.Reply Ask.Reply) (.inr (.link k i))

/-! ## The claims -/

/-- **The bytes realize the link.** For every field, ML-KEM, code, name of pads, MAC, function `F`, ExpandA, corrupt party
and adversary with at most `d` deliveries: with the honest pair's keys and records from random functions, the chance of its
guess in the byte game is that of `toLink` in the game with the ideal link (`Keygen.simPr`), up to the advantage of
`toPrfMac` against the MAC and one guessed tag for each delivery. It leaves out the steps from ML-KEM and `F` to random
functions, which `Realizes` pays. -/
def Links : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (B : Adversary G κ Yb) (d : ℕ), B.Calls (fun x => x matches .inr (.deliver ..)) d →
    |simPr C nm Mac F c expandA B - Keygen.simPr F c expandA (toLink C nm Mac F c B)| ≤
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac C nm Mac F c expandA B)| + d / 2 ^ 256
/-- **The counts.** `toLink` starts as many runs and makes as many deliveries as the adversary of the byte game, and one more
call of the oracles for each delivery. `toPrfMac` asks its challenge for at most two tags in each delivery. It leaves out the
calls of the solvers against ML-KEM and `F`. -/
def Counts : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (B : Adversary G κ Yb) (n d q : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    B.Calls (fun x => x matches .inr (.deliver ..)) d → B.Calls Sum.isLeft q →
    (toLink C nm Mac F c B).Calls (fun x => x matches .inr (.start _)) n ∧
      (toLink C nm Mac F c B).Calls (fun x => x matches .inr (.deliver ..)) d ∧
      (toLink C nm Mac F c B).Calls Sum.isLeft (q + d) ∧ (toPrfMac C nm Mac F c expandA B).Calls Sum.isRight (2 * d)
/-- **Key generation with its links as bytes realizes the ideal key generation**, against one corrupt party that runs the
network from round 2 on, with ideal broadcasts in rounds 0 and 1, classical calls of random oracles and perfect state.
For every adversary of the byte game that starts at most `n` runs, makes at most `d` deliveries and at most `q` calls of the
oracles, the chance of its guess in the byte game and that of `toLink` in the ideal game differ by at most the terms
of `Keygen.Realizes`, with solvers that run the byte game, the advantage of `toPrfMac` against the MAC, and one guessed tag
for each delivery; `slack` stands at `t = q + 2 d + 2 ^ 12 n`. At the design's record of a batch as `Yb` the term of `toPrfPair`
is not small and the claim bounds nothing (`RealizesRead` is the form for that record), and `F` is not tied to KMAC. It leaves out what
`Keygen.Realizes` leaves out. -/
def Realizes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (B : Adversary G κ Yb) (n d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    B.Calls (fun x => x matches .inr (.start _)) n → B.Calls (fun x => x matches .inr (.deliver ..)) d →
    B.Calls Sum.isLeft q →
    |realPr C nm Mac F c expandA B - idealPr F c expandA (toLink C nm Mac F c B)| ≤
      ∑ k ∈ range n, (κ.fails + |κ.drawn.cca .closed (toCca C nm Mac F c expandA B k)|) +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared C nm Mac F c expandA B)| +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair C nm Mac F c expandA B)| +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac C nm Mac F c expandA B)| +
        d / 2 ^ 256 + slack G n d (q + d)
/-- **The same, with the batches' records read off raw bytes.** Let `F` give raw values `Yr` for the batches, and let the parties'
records be read off them by any function `rd` (`readBy`). The byte game under that function and the ideal game, whose
functionality draws uniform raw values and whose adversary shows `rd` of them (`through`), differ by at most the terms of
`Realizes` for `F` on raw values. So the terms for `F` ask that the raw values look uniform, and nothing of `rd`. It does not tie
`F` to KMAC, and leaves out what `Realizes` leaves out. -/
def RealizesRead : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yr Yb : Type) [Fintype Yr] [Nonempty Yr] [Fintype Yb] [Nonempty Yb] (rd : Yr → Yb) (L : ℕ)
    (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yr × Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (B : Adversary G κ Yb) (n d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    B.Calls (fun x => x matches .inr (.start _)) n → B.Calls (fun x => x matches .inr (.deliver ..)) d →
    B.Calls Sum.isLeft q →
    |realPr C nm Mac (readBy rd F) c expandA B - idealPr F c expandA (toLink C nm Mac F c (through rd B))| ≤
      ∑ k ∈ range n, (κ.fails + |κ.drawn.cca .closed (toCca C nm Mac F c expandA (through rd B) k)|) +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared C nm Mac F c expandA (through rd B))| +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair C nm Mac F c expandA (through rd B))| +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac C nm Mac F c expandA (through rd B))| +
        d / 2 ^ 256 + slack G n d (q + d)

end Nunatak.Engine.Keygen.Wire
