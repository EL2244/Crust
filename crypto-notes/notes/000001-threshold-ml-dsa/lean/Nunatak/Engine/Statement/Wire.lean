import Nunatak.Engine.Statement.Bound
/-! # The signers' link as bytes

The real game of `Statement.Real` takes the link between two honest signers as private and authenticated, in order. The design
makes that link out of pads and MACs under seed `C` (specs/nunatak.md, section 4, Algorithm 7). This file states the game in which
each body of a signer travels as bytes, and the claim that it is no easier to win than the game with the ideal link.

**The bytes.** A *code* writes a body as bytes and reads it back, at the body's place in its sender's run. The *transcript*
`T` of a run is the bytes of its six digests, then those of the plain bodies of the exchange, in order. Signer `i` sends its
body number `j`, with bytes `m`, as `(m ‖ MAC(k, body-i, T ‖ m)) xor pad`, where `T` is the transcript before the body, `k` is
seed `C`'s exchange key, and the pad is the start of the stream of `C`'s pair key at the name `Name(sid, T)`, for `i` and
`j` (`wrap`). The receiver takes the pad off at its own transcript and count, tests the MAC before it reads anything, and
decodes (`unwrap`). Bytes under 32, bytes whose MAC fails, bytes that do not decode and bytes past the 1024th body fail its run.
The forger delivers any bytes to any run, whether the other signer is honest or corrupt.

**The PRF and the oracles.** A pair key and a name give one record: the seed of `Statement.Basic` and the pads, one for each
signer and count. So one PRF `Fw` serves names of batches and names of pads under one key. The games read a
record's seed at names of batches and its pads at names of pads, and the claim holds when two such names meet. `Name`
(SHA3-512) and the MAC of a body (KMAC) are random oracles, which the forger may call in its second stage.

**The claim.** `Realizes`: a forger of the byte game wins at most as often as the forger `toLink` wins the real game with the
ideal link and random seeds (`randGame`, in which a slip counts as a win), up to the PRF under the keys that the adversary lacks
(`prfMany`, whose solvers run the byte game once), a guessed MAC for each delivery, and two transcripts with one name.
`toLink` runs the forger once. It shows uniform bytes of the right length for a body between two honest signers, relays a
body when the forger delivers those bytes at their place, and fails the run on any other bytes. With a corrupt signer it wraps
and unwraps itself, since it holds seed `C`. It passes the key of each call of the body's MAC to one call of the engine's
MAC, so that a call under a hidden key is a slip of the real game. `Passes` says how many asks and calls `toLink` makes.
`Joined`, `Bounded`, `Unforgeable` and `StrongUnforgeable` carry the claim down to the game with ideal preprocessing, to the
counts of the forger's asks and calls, and to the assumptions.

**Modelling choices, each the model's and not the design's.** A pad has `L` bytes at most, for a bound `L` that each honest body
meets, and longer bytes fail the run. A run takes 1024 bodies at most, as the specification sets (an honest signer sends
under 64). `Name` is an oracle of its own, where the design hashes requests and transcripts with one function, on
inputs of two forms; the MAC of a body is one too, where the design tells its MACs apart by labels. The transcript holds the
code's bytes of each body taken, where the design holds the bytes received; these are equal for a code that reads each body
from one string alone. The dealer's part for `E₂` is delivered apart from `E₁`'s first body. A refusal does not show its kind. A run in which a slip came, or in which a signer's link
passed a body that the other honest signer did not send at that place, counts as won.

**The PRF term and its cost.** `prfMany` asks `Fw` to look uniform as one record for each key and name. The design's PRF is
not uniform as one record; the step from KMAC on labelled streams to this term is `Statement.Labels`'s `WireLabelled`
(proved). An answer of the
challenge is a whole record, of which the solvers read the seed or the first bytes of one pad: about `2^35` bits of seed and
`2050 L` bytes of pads. The law `sends` covers a body with all 31 halves, so `L` is at least about 348,000 at the design's
sizes, and the pads have `2^32.4` bits or more. Each wrap and unwrap between honest signers reads a record at a new name.

**Witnesses.** `Statement.Layout` gives a code of Algorithm 7's layout (pads of 350,053 bytes), and `Statement.Carried` runs
the honest schedule over bytes in each role of the corrupt party, to a delivered batch and, if the values pass both tests, a
signature on every path (`SignsOverBytes`).

**What is not covered.** The links of signing and of key generation (key generation's are `Keygen.Statement.Wire`'s), timing,
quantum calls of the oracles, and what `Statement.Real` leaves out. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Finset Function Common Nunatak.Protocol
open scoped BigOperators

variable (F : Field₂) (M : EtaMac) (L : ℕ)

/-! ## Codes and transcripts -/
/-- The place of a body in its sender's run: the counts of halves and of levels that the sender sent before it. -/
abbrev Place := ℕ × ℕ
/-- The place after the given bodies of one sender. -/
def placeAfter {F : Field₂} (bs : List (Body F)) : Place := ((bs.flatMap (·.halves)).length, (bs.filterMap (·.level)).length)
/-- A code of bodies as bytes, for pads of `L` bytes. It reads the plan, the sender and the place. Digests have 64 bytes
each, and no two have the same. No body is empty as bytes. Each body that an honest signer can send next decodes to itself,
has the length of its shape, and fits in a pad with its MAC. -/
structure Code where
  (enc : Plan → Signer → Place → Body F → Bytes) (dec : Plan → Signer → Place → Bytes → Option (Body F)) (dig : B64 → Bytes)
  (dig_injective : Injective dig) (dig_length : ∀ g, (dig g).length = 64) (dec_nil : ∀ p i a, dec p i a [] = none)
  sends : ∀ (I : Inputs F M) (P : Part F M) (st : RunState F M), I.rq.plan.Ok → Leaves (fun b =>
    let e := enc I.rq.plan I.me (placeAfter st.mine)
    dec I.rq.plan I.me (placeAfter st.mine) (e b) = some b ∧ (e b).length = (e b.shape).length ∧ (e b).length + 32 ≤ L)
    (I.nextBody P st)
/-- The MAC of a body: 32 bytes. -/
abbrev Tag := Fin 32 → Fin 256
/-- The pads under one pair key and one name: a stream of `L` bytes for each signer and each count from 0 to 1024. -/
abbrev Pads := Signer → Fin 1025 → Fin L → Fin 256
/-- What a pair key gives a name: the seed and the pads. -/
abbrev Record := Seed F M × Pads L
variable {F M L}
/-- The bytes of each body of signer `i`, each at its place. -/
def Code.bodies (C : Code F M L) (p : Plan) (i : Signer) (bs : List (Body F)) : List Bytes :=
  bs.mapIdx fun j b => C.enc p i (placeAfter (bs.take j)) b
/-- Two lists in turn, the first list first. -/
def weave {α : Type} : List α → List α → List α
  | a :: as, b :: bs => a :: b :: weave as bs
  | [], bs => bs
  | as, [] => as
/-- The transcript of a run: the digests, then the bodies of both signers in turn, `E₁`'s first. -/
def Code.transcript (C : Code F M L) (v : View F) : Bytes :=
  let mine := C.bodies v.plan v.me v.mine; let theirs := C.bodies v.plan (1 - v.me) v.theirs
  (List.ofFn v.gs).flatMap C.dig ++ (if v.me = 0 then weave mine theirs else weave theirs mine).flatten
/-- Bytes with the start of a pad added, byte by byte, by XOR. -/
def addPad (x : Bytes) (pad : Fin L → Fin 256) : Bytes := List.zipWith (· ^^^ ·) x (List.ofFn pad)
/-- A count of bodies as the index of a pad. -/
def toIndex (j : ℕ) : Fin 1025 := ⟨min j 1024, by omega⟩

/-! ## Wrapping and unwrapping -/
/-- The oracles of the link: the name of a pad, from the batch's name and a transcript, and the MAC of a body of signer `i`
under a key. -/
inductive Hash | name (s : Sid) (T : Bytes) | mac (k : B32) (i : Signer) (x : Bytes)
/-- Their answers. -/
abbrev Hash.Reply : Hash → Type | .name .. => Sid | .mac .. => Tag
/-- Their values are uniform. -/
def Hash.ν : (y : Hash) → PMF y.Reply | .name .. => unif Sid | .mac .. => unif Tag
section Wrap
variable {Q : Type} {R : Q → Type} (C : Code F M L) (hash : (y : Hash) → Prog Q R y.Reply) (k : B32)
  (pad : Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256))
/-- The bytes that carry body `b`, sent on the link `v` as it stood before `b`, under the exchange key `k` and the pads. -/
def wrap (v : View F) (b : Body F) : Prog Q R Bytes := do
  let T := C.transcript v
  let m := C.enc v.plan v.me (placeAfter v.mine) b
  let name ← hash (.name v.sid T)
  let t ← hash (.mac k v.me (T ++ m))
  pure (addPad (m ++ List.ofFn t) (← pad name v.me (toIndex v.mine.length)))
/-- The body that the bytes `x` carry to the link `v`, or `none` if they are refused. -/
def unwrap (v : View F) (x : Bytes) : Prog Q R (Option (Body F)) :=
  if v.theirs.length < 1024 ∧ 32 ≤ x.length ∧ x.length ≤ L then do
    let T := C.transcript v
    let name ← hash (.name v.sid T)
    let y := addPad x (← pad name (1 - v.me) (toIndex v.theirs.length))
    let m := y.take (x.length - 32)
    let t ← hash (.mac k (1 - v.me) (T ++ m))
    pure (if y.drop (x.length - 32) = List.ofFn t then C.dec v.plan (1 - v.me) (placeAfter v.theirs) m else none)
  else pure none
end Wrap
/-- The link as it stood before its last body was sent, with that body. -/
def _root_.Nunatak.Engine.View.last (v : View F) : Option (View F × Body F) :=
  v.mine.getLast?.map fun b => ({ v with mine := v.mine.dropLast }, b)

/-! ## The byte game -/
/-- The asks of the real game that do not touch the signers' link. -/
def apart : RAsk F M → Bool | .part .. | .body .. | .relay .. | .spoil .. | .view .. => false | _ => true
variable (F M)
/-- The asks of the byte game. -/
inductive Ask
  /-- A call of an oracle of the link. -/
  | hash (y : Hash)
  /-- An ask of the real game that does not touch the link. -/
  | pass (x : RAsk F M) (h : apart x)
  /-- Run `r` takes its part of the dealer's message. -/
  | part (r : ℕ) (x : Part F M) (mac : B32)
  /-- Run `r` takes bytes on its link to the other signer. -/
  | bytes (r : ℕ) (x : Bytes)
/-- The answers. A run answers its next body as bytes, if it sends one, and whether it is now delivered, or `none` if it
refuses or fails. -/
abbrev Ask.Reply : Ask F M → Type
  | .hash y => y.Reply | .pass x _ => x.Reply | .part .. | .bytes .. => Option (Option Bytes × Bool)
/-- A forger of the byte game: as a forger of the real game, with these asks. -/
structure Forger (W : World) where
  (σ : Type) (first : Key → W.Prog ((Party → ModPair) × (Party → PairKey) × σ))
  (rest : σ → Prog ((W.Q ⊕ Call F M) ⊕ Ask F M) (Two (Two W.R (Call.Reply F M)) (Ask.Reply F M)) (Bytes × Sig))
variable {F M}
/-- The other signer of the link sent body `b` at the place where the link takes it, under the same name and digests. -/
def Sent (z : RState F M) (v : View F) (b : Body F) : Prop :=
  ∃ r ∈ z.runs, ∃ v' ∈ r.view, v'.sid = v.sid ∧ v'.me = 1 - v.me ∧ v'.gs = v.gs ∧ v'.mine[v.theirs.length]? = some b
section Host
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (C : Code F M L) (h : Hook F M W Q R σ)
  (hash : (y : Hash) → Prog Q R y.Reply) (pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256))
  (A : Mat) (c : Corruption) (piece : Party → ModPair)
/-- The answer of run `i` as bytes: if the engine's answer `y` holds a body, the run's last body, wrapped under seed `C`, whose
key is the one that the dealer lacks. -/
def answer (i : ℕ) (y : Option (Option (Body F) × Bool)) (u : RState F M × σ) :
    Prog Q R (Option (Option Bytes × Bool) × (RState F M × σ)) :=
  match y, (u.1.runs[i]?.bind Run.view).bind View.last with
  | some (some _, done), some (v, b) => do
    let (seed, s) ← h.src (v.plan.roles 0) none v.sid u.2
    pure (some (some (← wrap C hash seed.exchangeMac (pad (v.plan.roles 0)) v b), done), (u.1, s))
  | y, _ => pure (y.map fun o => (none, o.2), u)
/-- **The honest parties with the link as bytes**, over the engine of `Statement.Real` and a hook, with the oracles `hash` and
the pads of the key that each party lacks. The state holds the engine's, the hook's, and, for the win alone, whether a link
between two honest signers passed a body that was not sent there. The engine notes the key of a call of the body's MAC as it
notes that of its own MAC, for its slips. -/
def host : (x : (W.Q ⊕ Call F M) ⊕ Ask F M) → (RState F M × σ) × Prop →
    Prog Q R (Two (Two W.R (Call.Reply F M)) (Ask.Reply F M) x × ((RState F M × σ) × Prop))
  | .inl y, (u, f) => (fun r => (r.1, (r.2, f))) <$> engine h A c piece (.inl y) u
  | .inr (.hash y), ((z, s), f) => do
    let z := match y with
      | .mac k _ _ => ({ z with forgerKeys := z.forgerKeys ++ [k] } : RState F M).keyCheck (h.hiddenKeys s)
      | .name .. => z
    pure (← hash y, ((z, s), f))
  | .inr (.pass x _), (u, f) => (fun r => (r.1, (r.2, f))) <$> engine h A c piece (.inr x) u
  | .inr (.part i x mac), (u, f) => do
    let (y, u) ← engine h A c piece (.inr (.part i x mac)) u
    (fun r => (r.1, (r.2, f))) <$> answer C h hash pad i y u
  | .inr (.bytes i x), ((z, s), f) =>
    match z.runs[i]?, z.runs[i]?.bind Run.view with
    | some r, some v =>
      if v.live then do
        let (seed, s) ← h.src (v.plan.roles 0) none v.sid s
        match ← unwrap C hash seed.exchangeMac (pad (v.plan.roles 0)) v x with
        | none => pure (none, ((z.failRun i r, s), f))
        | some b => do
          let f := f ∨ (¬ c.At v.plan.roles (roleOf (1 - v.me)) ∧ ¬ Sent z v b)
          let (y, u) ← z.takeBody h A c piece i r b s
          (fun r => (r.1, (r.2, f))) <$> answer C h hash pad i y u
      else pure (none, ((z, s), f))
    | _, _ => pure (none, ((z, s), f))
end Host

section Game
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (W : World) (c : Corruption) (C : Code F M L) (Fw : PairKey → Sid → Record F M L)
/-- The seeds of the PRF's records. -/
def seeds : PairKey → Sid → Seed F M := fun k s => (Fw k s).1
/-- Notes a read of the seed `v` of a hidden key, for the engine's slips alone, as `Hook.random` does: the seed, and at its
first read for the request `rq` that has the name, the keys that the honest parties use of it. -/
def note (st : RandState F M) (p : Party) (rq : Option Request) (sd : Sid) (v : Seed F M) : RandState F M :=
  let st := { st with seeds := update st.seeds (p, sd) (some v) }
  match rq with
  | some rq => if (p, sd) ∈ st.readSeeds then st else
      { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v }
  | none => st
section Play
variable {Q : Type} {R : Q → Type} (lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y))
  (hash : (y : Hash) → Prog Q R y.Reply) (seed : Party → Sid → Prog Q R (Seed F M))
  (pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256))
/-- The real hook, with the oracles reached by `lift` and the seeds of the keys that the adversary lacks read by `seed`. The
seeds of the other keys are the PRF's under the named keys. -/
def hook (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) : Hook F M W Q R (RandState F M) where
  ora y st := (·, st) <$> lift y
  hiddenKeys st := st.hiddenKeys
  src p rq sd st := if hiddenKey c p then (fun v => (v, note st p rq sd v)) <$> seed p sd else pure (seeds Fw (keys p) sd, st)
  sign x st := (fun r => (r.1, { st with proto := r.2 })) <$>
    (Protocol.parties W c a s piece (.inr x) st.proto).via fun y => lift (.inl y)
  settle seedP rq sd z st := pure (let r := records c a piece seedP rq sd z st.proto; ({ st with proto := r.1 }, r.2))
/-- The byte game, with the seeds and pads of the keys that the adversary lacks read by `seed` and `pad`. It runs as the real
game does, except that it notes slips on keys, which `Hook.real` never does. The forger wins as it does there, by a forgery or a slip, or if a link between two
honest signers passed a body that was not sent. -/
def play (strong : Bool) (B : Forger F M W) : Prog Q R Prop := do
  let a ← W.matrix.via fun y => lift (.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => lift (.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let pads (p : Party) (name : Sid) (i : Signer) (j : Fin 1025) : Prog Q R (Fin L → Fin 256) :=
    if hiddenKey c p then pad p name i j else pure ((Fw (keys p) name).2 i j)
  let ((m, σ), ((z, st), f)) ← (B.rest x).serve (host C (hook W c Fw lift seed a s piece keys) hash pads a.2 c piece)
    ((RState.init F M, RandState.init), False)
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => lift (.inl y)
  pure ((ok ∧ if strong then (m, some σ) ∉ st.proto.log else m ∉ st.proto.log.map Prod.fst) ∨ Bad z ∨ f)
end Play
/-- **The byte game**, as a program of the world, the engine's oracles and the link's: the keys that the adversary lacks are
uniform, and their seeds and pads are the PRF's. -/
def gameBody (strong : Bool) (B : Forger F M W) :
    Prog ((W.Q ⊕ Call F M) ⊕ Hash) (Two (Two W.R (Call.Reply F M)) Hash.Reply) Prop := do
  let k ← sample (unif (Party → PairKey))
  play W c C Fw (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y)) (fun p sd => pure (Fw (k p) sd).1)
    (fun p name i j => pure ((Fw (k p) name).2 i j)) strong B
/-- **The byte game**, with the oracles of the engine and of the link random. -/
def game (strong : Bool) (B : Forger F M W) : W.Prog Prop := aside (ν F M) (aside Hash.ν (gameBody W c C Fw strong B))
/-- The byte game with the records of the keys that the adversary lacks left as calls: the program of the PRF's solvers. -/
def openProg (strong : Bool) (B : Forger F M W) : Prog (W.Q ⊕ Party × Sid) (Two W.R fun _ => Record F M L) Prop :=
  let record (p : Party) (s : Sid) : Prog (((W.Q ⊕ Party × Sid) ⊕ Call F M) ⊕ Hash)
      (Two (Two (Two W.R fun _ => Record F M L) (Call.Reply F M)) Hash.Reply) (Record F M L) :=
    call (Sum.inl (Sum.inl (Sum.inr (p, s))))
  aside (ν F M) (aside Hash.ν (play W c C Fw
    (fun | .inl y => call (Sum.inl (Sum.inl (Sum.inl y))) | .inr y => call (Sum.inl (Sum.inr y))) (fun y => call (Sum.inr y))
    (fun p s => (·.1) <$> record p s) (fun p name i j => (·.2 i j) <$> record p name) strong B))
end Game

/-! ## The forger of the game with the ideal link -/
section Link
variable {W : World} (c : Corruption) (C : Code F M L) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey)
/-- A program that asks the real game and calls the link's oracles. -/
abbrev LinkProg (W : World) (F : Field₂) (M : EtaMac) :=
  Prog (((W.Q ⊕ Call F M) ⊕ RAsk F M) ⊕ Hash) (Two (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) Hash.Reply)
/-- One ask of the real game. -/
def askReal (x : RAsk F M) : LinkProg W F M x.Reply :=
  call (R := Two (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) Hash.Reply) (Sum.inl (Sum.inr x))
/-- One call of an oracle of the link. -/
def askHash (y : Hash) : LinkProg W F M y.Reply :=
  call (R := Two (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) Hash.Reply) (Sum.inr y)
/-- The bytes shown for the bodies between honest signers, by the batch's name, the sender and the count. -/
abbrev Shown := Sid × Signer × ℕ → Option Bytes
/-- The answer of run `i` as bytes: its last body wrapped, if the other signer is corrupt, and else uniform bytes of the length
of the body's shape and a MAC, which are kept. -/
def shownAnswer (i : ℕ) (y : Option (Option (Body F) × Bool)) (S : Shown) :
    LinkProg W F M (Option (Option Bytes × Bool) × Shown) := do
  match y, (← askReal (.view i)).bind View.last with
  | some (some _, done), some (v, b) =>
    if c.At v.plan.roles (roleOf (1 - v.me)) then do
      let K := keys (v.plan.roles 0)
      pure (some (some (← wrap C askHash (Fw K v.sid).1.exchangeMac (fun name i j => pure ((Fw K name).2 i j)) v b), done), S)
    else do
      let x ← List.ofFn <$> sample (unif (Fin ((C.enc v.plan v.me (placeAfter v.mine) b).length + 32) → Fin 256))
      pure (some (some x, done), update S (v.sid, v.me, v.mine.length) (some x))
  | y, _ => pure (y.map fun o => (none, o.2), S)
/-- How `toLink` answers the forger of the byte game. -/
def layer : (x : (W.Q ⊕ Call F M) ⊕ Ask F M) → Shown → LinkProg W F M (Two (Two W.R (Call.Reply F M)) (Ask.Reply F M) x × Shown)
  | .inl y, S => (·, S) <$> call (R := Two (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) Hash.Reply) (Sum.inl (Sum.inl y))
  | .inr (.hash (.name s T)), S => (·, S) <$> askHash (.name s T)
  | .inr (.hash (.mac k i x)), S => do
    let _ ← call (R := Two (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) Hash.Reply)
      (Sum.inl (Sum.inl (Sum.inr (.mac k (.sign 0 [] 0 [])))))
    (·, S) <$> askHash (.mac k i x)
  | .inr (.pass x _), S => (·, S) <$> askReal x
  | .inr (.part i x mac), S => do shownAnswer c C Fw keys i (← askReal (.part i x mac)) S
  | .inr (.bytes i x), S => do
    match ← askReal (.view i) with
    | some v =>
      if v.live then
        if c.At v.plan.roles (roleOf (1 - v.me)) then do
          let K := keys (v.plan.roles 0)
          match ← unwrap C askHash (Fw K v.sid).1.exchangeMac (fun name i j => pure ((Fw K name).2 i j)) v x with
          | some b => shownAnswer c C Fw keys i (← askReal (.body i b)) S
          | none => do askReal (.spoil i); pure (none, S)
        else if v.theirs.length < 1024 ∧ S (v.sid, 1 - v.me, v.theirs.length) = some x then do
          shownAnswer c C Fw keys i (← askReal (.relay i)) S
        else do askReal (.spoil i); pure (none, S)
      else pure (none, S)
    | none => pure (none, S)
/-- **The forger of the game with the ideal link**: it runs the forger of the byte game once, with the link's oracles its own. -/
def toLink (B : Forger F M W) : Engine.Forger F M W where
  σ := (Party → PairKey) × B.σ
  first pk := do let (named, keys, x) ← B.first pk; pure (named, keys, (keys, x))
  rest y := aside Hash.ν (Prod.fst <$> (B.rest y.2).serve (layer c C Fw y.1) fun _ => none)
end Link

/-! ## The claims -/
/-- The forger makes at most `n` asks that a run answers on its link (parts and bytes), and at most `q` calls of `Name`. -/
def Forger.Counts {W : World} (B : Forger F M W) (n q : ℕ) : Prop :=
  ∀ x, (B.rest x).Calls (fun | .inr (.part ..) | .inr (.bytes ..) => true | _ => false) n ∧
    (B.rest x).Calls (fun | .inr (.hash (.name ..)) => true | _ => false) q
/-- A guessed MAC at one of `n` deliveries, and two of `q + 2n` transcripts with one name. -/
def linkLoss (n q : ℕ) : ℝ := n / 2 ^ 256 + (q + 2 * n) ^ 2 / 2 ^ 512
/-- **The bytes realize the link.** For every world, code, function in place of the PRF, corruption, ordinary or strong game,
and forger with its counts: it wins the byte game at most as often as `toLink` wins the real game with random seeds, up to the PRF
term of the byte game and `linkLoss`. The claim leaves the slips of the real game to that game's bound. -/
def Realizes : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (strong : Bool) (c : Corruption) (B : Forger F M W) (n q : ℕ), B.Counts n q →
  W.Pr (game W c C Fw strong B) ≤ W.Pr (randGame W c (seeds Fw) strong false (toLink c C Fw B)) +
    Common.Channels.prfMany W.env Fw (openProg W c C Fw strong B) + linkLoss n q
/-- **The byte game realizes the ideal preprocessing.** The forger wins the byte game at most as often as the simulator of
`Statement.Sim`, run on `toLink`, wins `Statement.Protocol`'s game, up to the PRF term of the byte game, the chance of a slip
of `toLink` with random seeds, and `linkLoss`. -/
def Joined : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (strong : Bool) (c : Corruption) (B : Forger F M (.plain H expandA)) (n q : ℕ),
  B.Counts n q →
  let W : World := .plain H expandA
  let B' := toLink c C Fw B
  W.Pr (game W c C Fw strong B) ≤ W.Pr (Protocol.game W M strong c (sim W c (seeds Fw) B')) +
    Common.Channels.prfMany W.env Fw (openProg W c C Fw strong B) + W.Pr (badGame W c (seeds Fw) strong B') + linkLoss n q
/-- A class of asks and calls of the real game, read on those of the byte game: bytes count as a body or a relayed body, a call
of the body's MAC as a call of the engine's MAC, and a call of `Name` as nothing. -/
def back {W : World} (o : FAsk F M W → Bool) : (W.Q ⊕ Call F M) ⊕ Ask F M → Bool
  | .inl y => o (.inl y)
  | .inr (.hash (.name ..)) => false
  | .inr (.hash (.mac k ..)) => o (.inl (.inr (.mac k (.sign 0 [] 0 []))))
  | .inr (.pass x _) => o (.inr x)
  | .inr (.part i x mac) => o (.inr (.part i x mac))
  | .inr (.bytes i _) => decide (o (.inr (.relay i)) ∨ ∃ b, o (.inr (.body i b)))
/-- **The counts pass.** In each class of asks and calls that holds no view and no failed link, `toLink` makes at most as many
as the forger of the byte game makes in that class read on its own asks. -/
def Passes : Prop := ∀ (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L) (Fw : PairKey → Sid → Record F M L)
    (c : Corruption) (B : Forger F M W) (o : FAsk F M W → Bool) (m : ℕ),
  (∀ i, o (.inr (.view i)) = false) → (∀ i, o (.inr (.spoil i)) = false) → (∀ x, (B.rest x).Calls (back o) m) →
  ∀ y, ((toLink c C Fw B).rest y).Calls o m
/-- The forger keeps to the budget of `Statement.Bound`, read on its own asks. -/
def Forger.Within {W : World} (B : Forger F M W) (b : Budget) : Prop :=
  ∀ x, (B.rest x).Calls (back FAsk.isRun) b.runs ∧ (B.rest x).Calls (back FAsk.isStart) b.starts ∧
    (B.rest x).Calls (back FAsk.isName) b.names ∧ (B.rest x).Calls (back FAsk.isKey) b.keys ∧
    (B.rest x).Calls (back FAsk.isRead) b.reads ∧ (B.rest x).Calls (back FAsk.isPart) b.parts ∧
    (B.rest x).Calls (back FAsk.isBody) b.bodies ∧ (B.rest x).Calls (back FAsk.isWeights) b.weights ∧
    (B.rest x).Calls (back FAsk.isChain) b.chain ∧ (B.rest x).Calls (back FAsk.isRequest) b.requests
/-- **The same, by counts.** `Joined` with the chance of a slip bounded by `slipBound` at the forger's budget. -/
def Bounded : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Code F M L)
    (Fw : PairKey → Sid → Record F M L) (strong : Bool) (c : Corruption) (B : Forger F M (.plain H expandA)) (n q : ℕ)
    (b : Budget), B.Counts n q → B.Within b →
  let W : World := .plain H expandA
  W.Pr (game W c C Fw strong B) ≤ W.Pr (Protocol.game W M strong c (sim W c (seeds Fw) (toLink c C Fw B))) +
    Common.Channels.prfMany W.env Fw (openProg W c C Fw strong B) + slipBound F b + linkLoss n q
/-- The forger makes at most `N` signing requests. -/
def Forger.Requests {W : World} (B : Forger F M W) (N : ℕ) : Prop :=
  ∀ x, (B.rest x).Calls (fun | .inr (.pass (.sign y) _) => y.isRequest | _ => false) N
/-- **Unforgeability with the link as bytes**, ordinary game: the terms of `Statement.Sim`'s `Unforgeable` for `toLink`, with
the PRF term of the byte game, and `linkLoss`. -/
def Unforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Code F M L) (Fw : PairKey → Sid → Record F M L) (c : Corruption) (N Lp n q : ℕ) (B : Forger F M (.plain H expandA)),
  B.Counts n q → B.Requests N → 6 ≤ Lp →
  let W : World := .plain H expandA
  let B' := toOnline W c (sim W c (seeds Fw) (toLink c C Fw B))
  W.Pr (game W c C Fw false B) ≤ W.euf65 true Lp (toStock W Lp B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (detachTest W false B' τ) - W.mlwe maskKey (detachTest W true B' τ) +
      W.mlwe maskKey (maskTest W Lp N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    Common.Channels.prfMany W.env Fw (openProg W c C Fw false B) + W.Pr (badGame W c (seeds Fw) false (toLink c C Fw B)) +
    linkLoss n q
/-- **Strong unforgeability with the link as bytes**: the terms of `Statement.Sim`'s `StrongUnforgeable` for `toLink`, with the
PRF term of the byte game, and `linkLoss`. It leaves out what that claim leaves out. -/
def StrongUnforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Code F M L) (Fw : PairKey → Sid → Record F M L) (c : Corruption) (N Lp n q : ℕ) (B : Forger F M (.plain H expandA)),
  B.Counts n q → B.Requests N → 6 ≤ Lp →
  let W : World := .plain H expandA
  let B' := toOnline W c (sim W c (seeds Fw) (toLink c C Fw B))
  W.Pr (game W c C Fw true B) ≤ W.suf65 true Lp (toStock W Lp B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (strongDetachTest W false B' τ) - W.mlwe maskKey (strongDetachTest W true B' τ) +
      W.mlwe maskKey (nearTest W N B' τ) + W.mlwe maskKey (strongMaskTest W Lp N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * Lp / 2 ^ 25600 +
    N * M.forgery + Common.Channels.prfMany W.env Fw (openProg W c C Fw true B) +
    W.Pr (badGame W c (seeds Fw) true (toLink c C Fw B)) + linkLoss n q
end Nunatak.Engine.Wire
