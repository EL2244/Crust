import Stateless.Steps.Statement.Adder
import Stateless.Statement.Sessions
import Nunatak.Engine.Statement.Batch
/-! # One party of the stateless signer

This file holds what an honest party does on one request (sections 3 and 6 to 10 of the specification `specs/nunatak-stateless.md`, whose sections, tables and
algorithms this file cites by number): it starts a session, opens
each delivery under its view, runs the adder of `Statement.Adder` on every coordinate, proves and checks by the distributed
proof of Nunatak's engine (`Nunatak.Engine.Check`), takes off the masks of the output, and runs steps 6 to 9. It follows
the specification's plans and its proof in five levels. The design in `proofs/stateless-four.md` has another plan for `w` and a proof that halves in 14 to
20 levels (specification, section 13), which this file does not cover.

**What a party reads.** Party `i` holds the seeds and pieces `j ≠ i`, its three pair keys and its cookie key. The code below gets all
four pieces through its `Hook`. That the code of party `i` reads no piece `i` and draws under no key that it lacks is
`Stateless.Held.readsHeld'`.

**No state.** A party is a function of its request and of the oracles. A request holds the whole session so far, as the
specification's Replay does. Start is a Replay with no delivery. Next runs on a cache that holds an earlier request, so it is a
Replay of that request with one more delivery, and whether the cache fits follows from earlier answers. So a party that is
reset, copied or rewound is the same function, and the adversary may send any request any number of times.

**Views.** The first view hashes `μ`, the kind, the plan, the roles and the items. After each round a party hashes its view with
six *slots*, the hashes of the ciphertexts between the three roles, and tests the slots of its own messages. Streams of the
adder, pads, MACs on links and the key of the MAC on masks read the view, and the streams of a proof read the prover's view.

**Oracles.** The hash `𝖦'`, the stream of a point and the stream of the weights are random oracles that the adversary may call
(`Call`). The values of the PRF and the MAC under a stored key are `Draw`s. Of the rows of Table 6, those for pieces and tag keys
("nonce", "attempt", "tag-key", "tag-mask") are the values of `Statement.Sessions`. The rows of key import and storage, and the rows "request",
"answers" and "stop", which name a request in a reply or in a notice of refusal, are left out. They have purposes of their own and read
no value of a session that the coordinator lacks. The row "stamp" is left out too, and a request bears no stamp here, since only the digests of a whole request read it. `kd` and the version of the rules are constants of the one key, and are left out.
Pair keys have no names here, so the rows "pair-name" and "held-set", the name in front of each message and the hash of key tags at the end of an
evaluator's message to the dealer are left out. By hand: a corrupt dealer gave the set or can form it, and an honest dealer's set is the true one, under a
pad that the corrupt party `J` lacks.

**The chain of coins** differs from that of Nunatak's engine. Here `h_i = 𝖦'(s, h_{i-1}, M_i)` under a salt `s`, and the point of a level is
a separate call on `h_i`. So the engine's claims on each level apply, and its claims under Fiat-Shamir do not apply as they stand.
The last point reads a level that depends on the second verifier's mask, so hiding from the first verifier rests on the salt.

**Choices of the model.**
* Messages of steps 1 to 5 are values of one finite group (`Body`). A message uses the fields and places that its round
  names (`shape`), and a pad is a uniform value of the group. A ciphertext outside its shape is refused. This stands for the
  lengths and encodings of Table 12.
* Messages of steps 6 to 9 travel in the clear under the MAC of their link, as `Statement.Sessions` shows them. The design
  encrypts them too.
* The dealer sends the tags on `ξ` with each attempt of a nonce, where the specification sends them once for the nonce. An
  honest dealer repeats one value, and a corrupt one has more freedom.
* The MAC on masks has one writing in blocks for all sessions and no block for the length, since a view fixes the length. The
  specification's MAC is not an instance of `Setup`: it puts `B` blocks at the powers `B + 1` down to 2 and the length at power 1, so
  its degree is 1537 at 1536 blocks, against 1536 here. The loss has room for it (`loss`).
* Steps 7 to 9 take more than the specification does, which only helps the adversary. A pass at step 7 carries one tag on all eleven
  polynomials, the sum of the specification's two, so errors of a corrupt dealer that cancel pass here and stop there. A failure may
  be shown on any set of polynomials that shows it, and step 8 ignores entries after the first pass of a nonce. The limits
  on the length of a message (`2^16` bytes) and on the count of facts (5120) are dropped. A session takes any bytes as `M'`, where the specification's party forms `M'` from the context and message that its caller approves (Algorithm 8).
* A refusal shows no reason, where the specification returns one of eleven (Table 1). Reasons are outside the claims. The
  argument that they add nothing is by hand, as follows. In steps 1 to 5 a round has one test beside those of order, shape, link
  and facts, which the adversary can make itself. In steps 7 to 9, `J` knows whether the values and tags that it sent or dealt are
  true, and it knows `ψ'` or `ψ` before each test of a verdict. So it can compute each reason but Verify, unless a false value passes a
  tag, which costs `q^-9` more for each request. Verify is then the reason that remains. This needs (T3) to be tested before the tests
  of Verify, as Algorithm 20 does, since these read the dither and the mask of the piece that `J` lacks.
* The code below is shared by the real game and the simulator. They differ in a `Hook` alone. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Nunatak (index)
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 Field₂ Stream LevelVals FinalPair Weights TagWords encodeTag decodeTag relCap tablesOf)
open Nunatak.Engine.Check.Field (level pair₁ pair₂ test nodes)
open Stateless.Sessions (Index Item Session Poly Tag Claims Finals Pieces Fact label Opens UpTo LowerFailed respPolys)

/-! ## Sessions -/

/-- A session with its kind and plan byte. A session for nonces lists each nonce with the interval `[0, 1)`. -/
structure Sess where (kind : Kind) (plan : Bool) (S : Session)
/-- The items in increasing order. -/
def Sess.list (s : Sess) : List Item := ((List.finRange 1024).product (List.finRange 1024)).filter fun i => decide (s.S.Lists i)
/-- The rules of section 6.1: three distinct roles, an item, at most 8 nonces in a session for nonces, and in one for attempts
an interval of at most 16 attempts on each nonce, with each nonce below the least plus 4. So there are at most 64 items. -/
def Sess.Valid (s : Sess) : Prop := s.S.Distinct ∧ s.list ≠ [] ∧ match s.kind with
  | .nonces => (∀ ν, ∀ r ∈ s.S.items ν, r = (0, 1)) ∧ s.list.length ≤ 8
  | .attempts => (∀ ν, ∀ r ∈ s.S.items ν, r.1 < r.2 ∧ r.2 ≤ 1024 ∧ r.2 ≤ r.1 + 16) ∧
      ∀ ν ν' : Index, (s.S.items ν).isSome → (s.S.items ν').isSome → (ν : ℕ) < ν' + 4
/-- The places of the roles: 0 for `D`, 1 for `E₁` and 2 for `E₂`. -/
abbrev Place := Fin 3
/-- The party in a place. -/
def Sess.party (s : Sess) : Place → Party := ![s.S.D, s.S.E₁, s.S.E₂]
/-- The other evaluator's place. -/
def across (y : Place) : Place := if y = 1 then 2 else 1
/-- The session's circuit, and its count of coordinates for each item. -/
def Sess.C (s : Sess) : Circuit := circuitOf s.kind s.plan
def Sess.width (s : Sess) : ℕ := match s.kind with | .nonces => 1280 | .attempts => 1536
/-- What the first view reads beside `μ`: all of the session but its message. -/
abbrev Header := Kind × Bool × Party × Party × Party × (Index → Option (ℕ × ℕ))
def Sess.header (s : Sess) : Header := (s.kind, s.plan, s.S.D, s.S.E₁, s.S.E₂, s.S.items)
/-- A message from place `x` to place `y` is due in reply `n` (Table 11). -/
def Sess.Due (s : Sess) (n : ℕ) (x y : Place) : Prop :=
  let E := s.C.E
  x ≠ y ∧ (if n ≤ E then (x = 0 ∧ y = 2) ∨ (1 ≤ n ∧ x ≠ 0 ∧ y ≠ 0) else if n = E + 1 then True else if n = E + 2 then y ≠ 0
    else if n = E + 3 then x ≠ 0 ∧ y ≠ 0
    else s.kind = .attempts ∧ ((n = E + 5 ∧ x = 1 ∧ y = 2) ∨ ((n = E + 4 ∨ n = E + 6) ∧ x = 2 ∧ y = 1)))
/-- The last reply of the party in place `y`. -/
def Sess.last (s : Sess) (y : Place) : ℕ :=
  if y = 0 then s.C.E + 2 else if s.kind = .nonces then s.C.E + 4 else if y = 2 then s.C.E + 6 else s.C.E + 7

/-! ## Messages -/

/-- A bit for each item, coordinate and wire (or opening, or top place): a stream of the adder, or the bits of a message. -/
abbrev Planes := Fin 64 → Fin 1536 → Fin 256 → Bit
/-- An evaluator's halves of the masks `η`. -/
abbrev Tops := Fin 64 → Fin 1536 → Fin 4 → Bit
/-- The field of the proofs, with a one-to-one writing of halves of masks in blocks (`GF(2^256)` and 1536 blocks in the design). -/
structure Setup where (F : Field₂) (blocks : ℕ) (write : Tops → Fin blocks → F.E) (inj : Injective write)
variable (P : Setup)
/-- The MAC on masks, `β + Σ_j x_j Δ^j`, under the key `(Δ, β)`. -/
def Setup.mac (k : P.F.E × P.F.E) (x : Tops) : P.F.E := k.2 + ∑ j, P.write x j * k.1 ^ (j.val + 1)
/-- The coins of a proof: `h₀` and the five points. -/
abbrev Coins := B64 × (Fin 5 → P.F.E)
/-- The dealer's tags for one prover, by the place of the item and the polynomial. -/
abbrev TagList := Fin 64 → Poly → TagWords
/-- A message of steps 1 to 5: bits, the levels of a proof, coins, a view or a hash, a pair, a MAC on masks, and tags, in this
order. A message written `(x, y, 0)` has 0 in all later fields. -/
abbrev Body := Planes × (Fin 5 → LevelVals P.F) × Coins P × B64 × FinalPair P.F × P.F.E × TagList
namespace Body
variable {P} (b : Body P)
/-- The fields of a message by name. -/
@[simp] abbrev bits : Planes := b.1
@[simp] abbrev levels : Fin 5 → LevelVals P.F := b.2.1
@[simp] abbrev coins : Coins P := b.2.2.1
@[simp] abbrev hash : B64 := b.2.2.2.1
@[simp] abbrev pair : FinalPair P.F := b.2.2.2.2.1
@[simp] abbrev mac : P.F.E := b.2.2.2.2.2.1
@[simp] abbrev tags : TagList := b.2.2.2.2.2.2
end Body
/-- What a link carries: a ciphertext of steps 1 to 5, or a message of step 6, 7 or 8. -/
inductive Payload | sealed (ct : Body P) | six (m : Claims) | seven (m : Claims) | eight (m : Finals)
/-- A payload with its MAC. -/
abbrev Wire := Payload P × B32
/-- A delivery: the message from each place, if any, and the slot of each ordered pair of places. -/
structure Delivery where (from' : Place → Option (Wire P)) (slots : Place → Place → Option B64)
/-- A fact (Table 13). The rounding of a nonce holds its value. -/
inductive Known | rounded (ν : Index) (g : Vec 5 (ZMod 8)) | failedAttempt (i : Item) | failedNonce (ν : Index)
/-- A given fact, with the party's own cookie or the directed MACs of the two other members in the order of their places. -/
abbrev Given := Known × (B32 ⊕ B32 × B32)
/-- A request to a party, which its caller approves for the session's message. -/
structure Request where (party : Party) (sess : Sess) (facts : List Given) (deliveries : List (Delivery P))
/-- A reply: a message to each place, the facts of the last round with a cookie and directed MACs, and any signature. -/
structure Reply where (out : Place → Option (Wire P)) (reports : List (Known × B32 × (Party → B32))) (sig : Item → Option Sig)

/-! ## Oracles -/

/-- The random oracles, by purpose (Table 6). -/
inductive Call
  | first (l : Dig) (h : Header) | next (V : B64) (slots : Place → Place → Option B64) | slot (w : Wire P)
  | prover (y : Place) (V : B64) (x : Option (B32 × Planes)) | start (s : B32) (VP : B64)
  | chain (s : B32) (h : B64) (m : LevelVals P.F) | point (h : B64) | weights (VP h : B64)
  | verdict (VP : B64) (c : Coins P) | used (c : Coins P)
abbrev Call.Reply : Call P → Type
  | .point .. => P.F.Point | .weights .. => Weights P.F
  | .first .. | .next .. | .slot .. | .prover .. | .start .. | .chain .. | .verdict .. | .used .. => B64
/-- Each answer is uniform; a point is uniform on the elements that are no node. -/
def Call.law : (x : Call P) → PMF (Call.Reply P x)
  | .point .. => unif P.F.Point | .weights .. => unif (Weights P.F)
  | .first .. | .next .. | .slot .. | .prover .. | .start .. | .chain .. | .verdict .. | .used .. => unif B64
/-- A stored key: the seed `k_j`, the key of a pair, or a cookie key. -/
inductive KeyName | seed (j : Party) | pair (p : Sym2 Party) | cookie (i : Party)
/-- Party `J` holds the key. -/
def KeyName.HeldBy (J : Party) : KeyName → Prop | .seed j => j ≠ J | .pair p => J ∈ p | .cookie i => i = J
/-- The values under stored keys, by purpose (Table 6). Pieces and the keys of tags are those of `Statement.Sessions`. -/
inductive Draw
  | adder (j : Party) (V : B64) | proofOne (k : KeyName) (VP : B64) | proofTwo (k : KeyName) (VP : B64)
  | pad (i l : Party) (V : B64) | etaKey (j : Party) (V : B64) | salt (k : KeyName) (V₀ : B64)
  | link (i l : Party) (V : B64) (x : Payload P) | cookie (i : Party) (mu : Dig) (f : Known)
  | directed (i l : Party) (mu : Dig) (f : Known)
abbrev Draw.Reply : Draw P → Type
  | .adder .. => Planes | .proofOne .. => Stream P.F | .proofTwo .. => P.F.E | .pad .. => Body P
  | .etaKey .. => P.F.E × P.F.E | .salt .. | .link .. | .cookie .. | .directed .. => B32
/-- The key of a draw. -/
def Draw.key : Draw P → KeyName
  | .adder j _ | .etaKey j _ => .seed j | .proofOne k _ | .proofTwo k _ | .salt k _ => k
  | .pad i l _ | .link i l .. | .directed i l .. => .pair s(i, l) | .cookie i .. => .cookie i
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Under a key that the corrupt party lacks, each draw is uniform. -/
def Draw.law : (x : Draw P) → PMF (Draw.Reply P x)
  | .adder .. => unif Planes | .proofOne .. => unif (Stream P.F) | .proofTwo .. => unif P.F.E | .pad .. => unif (Body P)
  | .etaKey .. => unif (P.F.E × P.F.E) | .salt .. | .link .. | .cookie .. | .directed .. => unif B32

/-! ## What the real game and the simulator supply -/

/-- What a party knows when its session has passed step 4: its place, the session, the label of `μ`, `g` of the listed nonces
from its facts, and the tags that it took from the dealer, by item. -/
structure Ctx where (me : Place) (sess : Sess) (l : Dig) (g : Index → Vec 5 (ZMod 8)) (tags : Item → Poly → Tag)
/-- The rounding of each coordinate of each item. -/
abbrev Rounded := Item → Fin 1536 → ℕ
/-- The parts in which the real game and the simulator differ. A program in `OptionT` may refuse. `Memo` is what `unmask` hands on to the
later rounds of the same request: nothing in the real game, and in the simulator the answer of the game of sessions at step 5,
that is, the roundings and the tags of `J`. -/
structure Hook (Q : Type) (R : Q → Type) (Memo : Type) where
  /-- The oracles, and the values under stored keys. -/
  (ro : (x : Call P) → Prog Q R (Call.Reply P x)) (draw : (x : Draw P) → Prog Q R (Draw.Reply P x))
  /-- The pieces that the adder reads. -/
  pieces : Pieces
  /-- The tags that an honest dealer gives the prover `p` for the verifier `W` on an item. -/
  dealTags : (l : Dig) → (p W : Party) → Item → Prog Q R (Poly → Tag)
  /-- Step 5: from the view `V_{E+1}`, the evaluator's halves of `η` and the dealer's MAC on them, what it sends. -/
  unmask : Ctx → B64 → Tops → P.F.E → OptionT (Prog Q R) (Tops × P.F.E × Memo)
  /-- The rounding that the evaluator goes on with: in the real game the one that it computed, and in the simulator the one in `Memo`. -/
  settle : Memo → Rounded → Rounded
  /-- Steps 6 to 9. -/
  step6 : Ctx → Memo → Rounded → OptionT (Prog Q R) Claims
  step7 : Ctx → Memo → Rounded → Claims → OptionT (Prog Q R) Claims
  step8 : Ctx → Memo → Rounded → Claims → OptionT (Prog Q R) Finals
  step9 : Ctx → Memo → Rounded → Claims → Finals → OptionT (Prog Q R) (Item → Option Sig)

variable {P} {Q Memo : Type} {R : Q → Type} (h : Hook P Q R Memo) (A : Mat)
/-- Refuses unless `p` holds. -/
def need (p : Prop) : OptionT (Prog Q R) Unit := if p then pure () else failure
/-- Refuses on `none`. -/
def some' {α : Type} (x : Option α) : OptionT (Prog Q R) α := OptionT.mk (pure x)

/-! ## Inputs and tables of the adder -/
section Inputs
variable (s : Sess) (l : Dig)
/-- The item at place `k` of the list. -/
def Sess.item (k : Fin 64) : Item := s.list.getD k (0, 0)
/-- Coordinate `i` of the item at place `k` belongs to the session. -/
def Sess.Uses (k : Fin 64) (i : Fin 1536) : Prop := (k : ℕ) < s.list.length ∧ (i : ℕ) < s.width
/-- The index of piece `j` on a coordinate (section 5.2): of `X_j` at precision 17, or of `X'_j` at precision 15. -/
def pieceIndex (F : Pieces) (j : Party) (k : Fin 64) (i : Fin 1536) : ℕ :=
  let x := F l (s.item k).1
  match s.kind with
  | .nonces => if hi : (i : ℕ) < 5 * 256 then index 8 17 (x.1 j ⟨i, hi⟩) else 0
  | .attempts => let p := x.2 (s.item k).2 j; index 16 15 (x'Of A (x.1 j) (maskImage A p) p.2.2 i)
/-- The number `r` that both evaluators hold: the indices of the two pieces that neither lacks, and 1 for a nonce, or the index of
the shift and 2 for an attempt. -/
def publicPart (F : Pieces) (g : Index → Vec 5 (ZMod 8)) (k : Fin 64) (i : Fin 1536) : ℕ :=
  (∑ j ∈ univ \ {s.S.E₁, s.S.E₂}, pieceIndex A s l F j k i) +
    match s.kind with | .nonces => 1 | .attempts => index 16 15 (shiftOf A (g (s.item k).1) i) + 2
/-- The bits of one coordinate, with 0 past place 255. -/
def Planes.at (x : Planes) (k : Fin 64) (i : Fin 1536) : ℕ → Bit := fun w => if hw : w < 256 then x k i ⟨w, hw⟩ else 0
/-- The tables of one side of a proof (section 8): coordinate `c` goes to lane `c mod 16`, with all its relations in order. -/
def tables (rel : Fin 64 → Fin 1536 → List (List Bit × Bit)) : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  tablesOf fun x => ((List.range (s.list.length * s.width)).filter (· % 16 = x)).flatMap fun c =>
    rel (Fin.ofNat 64 (c / s.width)) (Fin.ofNat 1536 (c % s.width))
/-- The count of products in a lane of the proof of the party in place `x`. (These are the slots of a lane in the engine's proof, and
not the six slots of a view.) -/
def Sess.slots (x : Place) : ℕ := s.list.length * s.width / 16 *
  if x = 0 then 2 * s.C.counts.1.sum else (s.C.opens.map (·.val.terms.length)).sum
/-- The part of a message from place `x` to place `y` that reply `n` uses (Table 12), with 0 elsewhere. -/
def shape (n : ℕ) (x y : Place) (b : Body P) : Body P :=
  let E := s.C.E
  let keeps (w : ℕ) : Prop := if x = 0 then s.C.dealtIn n w else y ≠ 0 ∧ (s.C.opensIn n w ∨ (n = E + 3 ∧ w < s.C.κ))
  (fun k i w => if s.Uses k i ∧ keeps w then b.bits k i w else 0,
    fun j p => if n = E + 1 ∧ (y = 2 ∨ (x = 2 ∧ y = 1)) ∧ (p : ℕ) < Nunatak.Engine.Check.count (s.slots x) j
      then b.levels j p else 0,
    if n = E + 1 ∧ (y = 0 ∨ (x = 0 ∧ y = 1)) then b.coins else 0,
    if (n = E + 1 ∧ y = 0) ∨ n = E + 2 then b.hash else 0,
    if n = E + 2 then b.pair else 0,
    if (n = E + 1 ∧ x = 0) ∨ n = E + 3 then b.mac else 0,
    fun k p => if n = E + 1 ∧ x = 0 ∧ s.kind = .attempts ∧ (k : ℕ) < s.list.length then b.tags k p else 0)
/-- An evaluator's halves of `η` on the session's coordinates. -/
def topsOf (half : Fin 64 → Fin 1536 → List Bit) : Tops :=
  fun k i t => if s.Uses k i ∧ (t : ℕ) < s.C.κ then s.C.eta (half k i) t else 0
end Inputs

/-! ## The proofs (section 8) -/
/-- The weights of a proof, from the prover's view and `h₀`. -/
def weightsAt (VP h₀ : B64) : Prog Q R (ℕ → P.F.E) := do
  let w ← h.ro (.weights VP h₀)
  pure fun j => if hj : j < relCap then w ⟨j, hj⟩ else 0
/-- The chain of coins under a salt: `h₀` from the salt and the prover's view, the weights, and for each level the next hash on the
salt, the last hash and the level's values, with its point. `lv` gives a level from the weights and the points so far. -/
def chain (salt : B32) (VP : B64) (lv : (ℕ → P.F.E) → (Fin 5 → P.F.E) → Fin 5 → LevelVals P.F) :
    Prog Q R ((Fin 5 → LevelVals P.F) × Coins P × (ℕ → P.F.E)) := do
  let h₀ ← h.ro (.start salt VP)
  let w ← weightsAt h VP h₀
  let (_, pts, ms) ← (List.finRange 5).foldlM (fun (z : B64 × (Fin 5 → P.F.E) × (Fin 5 → LevelVals P.F)) i => do
    let m := lv w z.2.1 i
    let h' ← h.ro (.chain salt z.1 m)
    let pt ← h.ro (.point h')
    pure (h', update z.2.1 i pt.1, update z.2.2 i m)) (h₀, 0, 0)
  pure (ms, (h₀, pts), w)
/-- The tables of one side: the counts of products, the factors and the constants. -/
abbrev Side := List ℕ × (ℕ → Bit) × (ℕ → Bit)
/-- The prover: its levels and coins, with the streams under the keys `k₁` and `k₂` that it shares with its verifiers. -/
def prove (k₁ k₂ : KeyName) (salt : B32) (VP : B64) (T₁ T₂ : Side) : Prog Q R ((Fin 5 → LevelVals P.F) × Coins P) := do
  let st ← h.draw (.proofOne k₁ VP); let pv ← h.draw (.proofTwo k₂ VP)
  let c ← chain h salt VP fun w pts => level P.F T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2 w st pv pts
  pure (c.1, c.2.1)
/-- The first verifier's pair, on the coins that the prover sent. It refuses a point that is a node. -/
def verifyOne (k₁ : KeyName) (VP : B64) (c : Coins P) (T : Side) : OptionT (Prog Q R) (FinalPair P.F) := do
  need (∀ j x, c.2 j ≠ P.F.nd x)
  let st ← OptionT.lift (h.draw (.proofOne k₁ VP)); let w ← OptionT.lift (weightsAt h VP c.1)
  pure (pair₁ P.F T.1 T.2.1 T.2.2 w st c.2)
/-- The second verifier's pair, and the coins that it derives from the levels. -/
def verifyTwo (k₂ : KeyName) (salt : B32) (VP : B64) (ms : Fin 5 → LevelVals P.F) (T : Side) :
    Prog Q R (FinalPair P.F × Coins P) := do
  let pv ← h.draw (.proofTwo k₂ VP)
  let c ← chain h salt VP fun _ _ => ms
  pure (pair₂ P.F T.1 T.2.1 T.2.2 c.2.2 ms pv c.2.1.2, c.2.1)

/-! ## The rounds (section 9) -/
/-- What a party holds within one request: its views, its streams by round, the halves that `E₂` took from `D`, the shares that
it sent and took, its last messages, its pairs and hashes on the two proofs that it checks, the dealer's MAC and tags, and the
values of steps 5 to 7. -/
structure Run (P : Setup) (Memo : Type) where
  (views : ℕ → B64) (stA stB : ℕ → Planes) (got mine theirs : Planes) (sent : Place → Option (Wire P))
  (pairD pairO : FinalPair P.F) (hashD hashO : B64) (macD : P.F.E) (tags : Item → Poly → Tag)
  (memo : Option Memo) (out : Rounded) (m6 m7 : Claims)
/-- What a round gives before encryption: plain messages, facts and a signature. -/
structure Said (P : Setup) where (out : Place → Option (Payload P)) (facts : List Known) (sig : Item → Option Sig)
/-- Nothing, or messages alone. -/
def Said.only (out : Place → Option (Payload P)) : Said P := ⟨out, [], fun _ => none⟩
/-- The plain message of steps 1 to 5 from place `x`. -/
def bodyFrom (inbox : Place → Option (Payload P)) (x : Place) : OptionT (Prog Q R) (Body P) :=
  match inbox x with | some (.sealed b) => pure b | _ => failure
/-- The rounding `g` of a nonce and `w₁` of an attempt, read from an output of the adder. -/
def Rounded.g (o : Rounded) (ν : Index) : Vec 5 (ZMod 8) := fun i => (o (ν, 0) (Fin.castLE (by norm_num) i) : ZMod 8)
def Rounded.w1 (o : Rounded) (i : Item) : Vec 6 (ZMod 16) := fun k => (o i k : ZMod 16)
/-- The facts on a failed attempt: it failed, and its nonce failed if it is the last attempt. -/
def failedFacts (i : Item) : List Known := .failedAttempt i :: if (i.2 : ℕ) = 1023 then [.failedNonce i.1] else []
/-- The form of a message of step 8 (Algorithm 20): entries on opened attempts alone, and a release only on all of `ψ` and
once each lower nonce has failed. -/
def Formed8 (S : Session) (m7 : Claims) (m8 : Finals) : Prop := ∀ i, ∀ e ∈ m8 i, UpTo S (Opens m7) i ∧ Opens m7 i ∧
  (e.2.isSome → e.1.ps = respPolys ∧ LowerFailed S (Opens m7) (fun j => ∃ cl, m8 j = some (cl, none)) i.1)

section Rounds
variable (s : Sess) (l : Dig) (g : Index → Vec 5 (ZMod 8))
/-- The halves of `E₁` on a coordinate, which `D` and `E₁` form from piece `E₂` and stream A. -/
def Run.half₁ (z : Run P Memo) (k : Fin 64) (i : Fin 1536) : List Bit :=
  s.C.first (pieceIndex A s l h.pieces s.S.E₂ k i) fun n => (z.stA n).at k i
/-- The halves of `E₂` as it forms them from piece `E₁`, stream B and the halves that it took. -/
def Run.half₂ (z : Run P Memo) (k : Fin 64) (i : Fin 1536) : List Bit :=
  s.C.second (pieceIndex A s l h.pieces s.S.E₁ k i) (fun n => (z.stB n).at k i) (z.got.at k i)
/-- The halves of `E₂` as `D` forms them. -/
def Run.dealt₂ (z : Run P Memo) (k : Fin 64) (i : Fin 1536) : List Bit :=
  s.C.dealt (z.half₁ h A s l k i) (pieceIndex A s l h.pieces s.S.E₁ k i) fun n => (z.stB n).at k i

/-- Reply `n` of the dealer (Algorithm 14). -/
def dealerRound (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) : OptionT (Prog Q R) (Said P) := do
  let V := z.views n
  let half (y : Place) := if y = 1 then z.half₁ h A s l else z.dealt₂ h A s l
  if n ≤ s.C.E then
    pure (.only fun y => if y = 2 then some (.sealed (fun k i w => (half 2 k i).getD w 0, 0)) else none)
  else if n = s.C.E + 1 then OptionT.lift do
    let VP ← h.ro (.prover 0 V none)
    let salt ← h.draw (.salt (.seed s.S.E₁) (z.views 0))
    let (ms, c) ← prove h (.seed s.S.E₂) (.seed s.S.E₁) salt VP
      (tables s fun k i => s.C.dealerRel true (half 1 k i)) (tables s fun k i => s.C.dealerRel false (half 2 k i))
    let part (y : Place) : Prog Q R (Option (Payload P)) := do
      let key ← h.draw (.etaKey (s.party y) V)
      let tags ← each 64 fun k => if s.kind = .attempts ∧ (k : ℕ) < s.list.length then
        h.dealTags l (s.party y) (s.party (across y)) (s.item k) else pure 0
      pure (some (.sealed (0, ms, c, 0, 0, P.mac key (topsOf s (half y)), fun k p => encodeTag (tags k p))))
    let one ← part 1; let two ← part 2
    pure (.only ![none, one, two])
  else do
    let verdict (y : Place) : OptionT (Prog Q R) (Option (Payload P)) := do
      let b ← bodyFrom inbox y
      let p ← verifyOne h (.seed (s.party (across y))) b.hash b.coins (tables s fun k i => s.C.openerRel₁ (half y k i))
      let x ← OptionT.lift (h.ro (.verdict b.hash b.coins))
      pure (some (.sealed (0, 0, 0, x, p, 0, 0)))
    let onOne ← verdict 1; let onTwo ← verdict 2
    pure (.only ![none, onTwo, onOne])

/-- Reply `n` of the evaluator in place `y` (Algorithm 15), on the plain messages of delivery `n - 1`. -/
def evaluatorRound (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Prog Q R) (Said P × Run P Memo) := do
  let E := s.C.E; let o := across y
  let one (x : Place) : Bit := if x = 1 then 1 else 0
  let toOther (b : Payload P) : Place → Option (Payload P) := fun x => if x = o then some b else none
  let half (z : Run P Memo) := if y = 1 then z.half₁ h A s l else z.half₂ h A s l
  let r := publicPart A s l h.pieces g
  let pair := KeyName.pair s(s.S.E₁, s.S.E₂)
  let ctx (z : Run P Memo) : Ctx := ⟨y, s, l, g, z.tags⟩
  if n = 0 then pure (.only fun _ => none, z)
  else if n ≤ E + 1 then do
    -- Steps 1 to 3: take the dealt halves and the other's shares, and open the next values.
    let dealt ← if y = 2 then Body.bits <$> bodyFrom inbox 0 else pure 0
    let heard ← if 2 ≤ n then Body.bits <$> bodyFrom inbox o else pure 0
    let z := { z with got := z.got + dealt, theirs := z.theirs + heard }
    let e := z.mine + z.theirs
    let shares : Planes := fun k i j => if s.Uses k i ∧ s.C.opensIn n j then
      (s.C.opens[(j : ℕ)]?).elim 0 (s.C.share (one y) (half z k i) (r k i) (e.at k i)) else 0
    let z := { z with mine := z.mine + shares }
    if n ≤ E then pure (.only (toOther (.sealed (shares, 0))), z) else OptionT.lift do
      let salt ← h.draw (.salt pair (z.views 0))
      let VP ← h.ro (.prover y (z.views n) (some (salt, shares)))
      let (ms, c) ← prove h (.seed (s.party o)) pair salt VP (tables s fun k i => s.C.openerRel₁ (half z k i))
        (tables s fun k i => s.C.openerRel₂ (one y) (r k i) (e.at k i) (z.mine.at k i))
      pure (.only fun x => if x = o then some (.sealed (shares, ms, 0)) else if x = 0 then
        some (.sealed (0, 0, c, VP, 0)) else none, z)
  else if n = E + 2 then do
    -- Step 4, first half: check the other's proof as second verifier, and the dealer's as first or second.
    let b ← bodyFrom inbox o; let d ← bodyFrom inbox 0
    let V := z.views (E + 1)
    let z := { z with theirs := z.theirs + b.bits }
    let salt ← OptionT.lift (h.draw (.salt pair (z.views 0)))
    let VP ← OptionT.lift (h.ro (.prover o V (some (salt, b.bits))))
    let (pairO, c) ← OptionT.lift (verifyTwo h pair salt VP b.levels
      (tables s fun k i => s.C.openerRel₂ (one o) (r k i) ((z.mine + z.theirs).at k i) (z.theirs.at k i)))
    let hashO ← OptionT.lift (h.ro (.verdict VP c))
    let VD ← OptionT.lift (h.ro (.prover 0 V none))
    let T := tables s fun k i => s.C.dealerRel (y = 1) (half z k i)
    let (pairD, cD) ← if y = 1 then (·, d.coins) <$> verifyOne h (.seed s.S.E₂) VD d.coins T else OptionT.lift do
      verifyTwo h (.seed s.S.E₁) (← h.draw (.salt (.seed s.S.E₁) (z.views 0))) VD d.levels T
    let hashD ← OptionT.lift (h.ro (.used cD))
    need (∀ k p, (decodeTag (d.tags k p)).isSome)
    let tags (i : Item) (p : Poly) : Tag := (decodeTag (d.tags (Fin.ofNat 64 (s.list.idxOf i)) p)).getD 0
    pure (.only (toOther (.sealed (0, 0, 0, hashD, pairD, 0, 0))),
      { z with pairD, pairO, hashD, hashO, macD := d.mac, tags })
  else if n = E + 3 then do
    -- Step 4, second half, and step 5: both verdicts hold, and the halves of `η` go out with the dealer's MAC.
    let b ← bodyFrom inbox o; let d ← bodyFrom inbox 0
    need (d.hash = z.hashO ∧ test P.F d.pair z.pairO ∧ b.hash = z.hashD ∧
      if y = 1 then test P.F z.pairD b.pair else test P.F b.pair z.pairD)
    let (η, mac, memo) ← h.unmask (ctx z) (z.views (E + 1)) (topsOf s (half z)) z.macD
    let planes : Planes := fun k i w => if hw : (w : ℕ) < 4 then η k i ⟨w, hw⟩ else 0
    pure (.only (toOther (.sealed (planes, 0, 0, 0, 0, mac, 0))), { z with memo := some memo })
  else do
    let memo ← some' z.memo
    if n = E + 4 then do
      -- The other's halves of `η` under the dealer's MAC, and the rounding.
      let b ← bodyFrom inbox o
      let key ← OptionT.lift (h.draw (.etaKey (s.party o) (z.views (E + 1))))
      need (b.mac = P.mac key fun k i t => b.bits k i (Fin.castLE (by norm_num) t))
      let out := h.settle memo fun x i => let k := Fin.ofNat 64 (s.list.idxOf x)
        s.C.output (r k i) ((z.mine + z.theirs).at k i) (s.C.eta (half z k i)) (b.bits.at k i)
      let z := { z with out }
      if s.kind = .nonces then pure (⟨fun _ => none, s.list.map fun x => .rounded x.1 (out.g x.1), fun _ => none⟩, z)
      else if y = 2 then (fun m => (.only (toOther (.six m)), z)) <$> h.step6 (ctx z) memo out
      else pure (.only fun _ => none, z)
    else match inbox o with
      | some (.six m6) => do
        need (n = E + 5)
        let m7 ← h.step7 (ctx z) memo z.out m6
        pure (⟨toOther (.seven m7), (s.list.filter fun i => decide ((m7 i).isSome ∧ ¬ Opens m7 i)).flatMap failedFacts,
          fun _ => none⟩, { z with m6, m7 })
      | some (.seven m7) => do
        need (n = E + 6)
        let m8 ← h.step8 (ctx z) memo z.out m7
        pure (⟨toOther (.eight m8), s.list.flatMap fun i => if UpTo s.S (Opens m7) i ∧ ¬ Opens m7 i then failedFacts i
          else if ∃ cl, m8 i = some (cl, none) then [.failedNonce i.1] else [], fun _ => none⟩, z)
      | some (.eight m8) => do
        need (n = E + 7 ∧ Formed8 s.S z.m7 m8)
        let σ ← h.step9 (ctx z) memo z.out z.m6 m8
        pure (⟨fun _ => none, s.list.flatMap fun i => if ∃ cl, m8 i = some (cl, none) then [.failedNonce i.1] else [], σ⟩, z)
      | some (.sealed _) => failure
      | none => pure (.only fun _ => none, z)

/-! ## Links and views (section 6.2) -/
/-- Encrypts a message of reply `n` from place `x` to place `y` under the view `V`, and adds its MAC. -/
def encrypt (n : ℕ) (V : B64) (x y : Place) (m : Payload P) : Prog Q R (Wire P) := do
  let c ← match m with
    | .sealed b => (fun pad => Payload.sealed (shape s n x y (b + pad))) <$> h.draw (.pad (s.party x) (s.party y) V)
    | m => pure m
  pure (c, ← h.draw (.link (s.party x) (s.party y) V c))
/-- Tests the MAC and the shape of a message of reply `n` from place `x` to place `y`, and decrypts it. -/
def decrypt (n : ℕ) (V : B64) (x y : Place) (w : Wire P) : OptionT (Prog Q R) (Payload P) := do
  need (w.2 = (← OptionT.lift (h.draw (.link (s.party x) (s.party y) V w.1))))
  match w.1 with
  | .sealed c => do
    need (shape s n x y c = c)
    let pad ← OptionT.lift (h.draw (.pad (s.party x) (s.party y) V))
    pure (.sealed (shape s n x y (c - pad)))
  | m => pure m
/-- The slot of a message: its hash, or nothing. -/
def slotOf : Option (Wire P) → Prog Q R (Option B64) | some w => some <$> h.ro (.slot w) | none => pure none
/-- Opens delivery `n` at place `y` (Algorithm 7): exactly the due messages came, the party's four slots hold the hashes of what it
sent and took, and each message opens under the view. It gives the plain messages and the next view. -/
def openDelivery (y : Place) (n : ℕ) (d : Delivery P) (z : Run P Memo) :
    OptionT (Prog Q R) ((Place → Option (Payload P)) × B64) := do
  need (∀ x, d.slots x x = none ∧ ((d.from' x).isSome ↔ s.Due n x y))
  let inbox ← each 3 fun x => if x = y then pure none else do
    need (d.slots y x = (← OptionT.lift (slotOf h (z.sent x))))
    need (d.slots x y = (← OptionT.lift (slotOf h (d.from' x))))
    match d.from' x with
    | some w => some <$> decrypt h s n (z.views n) x y w
    | none => pure none
  pure (inbox, ← OptionT.lift (h.ro (.next (z.views n) d.slots)))
/-- Reply `n` at place `y` under the view `V`: draw the round's streams, run the round and encrypt its messages. -/
def round (y : Place) (n : ℕ) (V : B64) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Prog Q R) (Said P × Run P Memo) := do
  let a ← if n ≤ s.C.E + 1 ∧ y ≠ 2 then OptionT.lift (h.draw (.adder s.S.E₂ V)) else pure 0
  let b ← if n ≤ s.C.E + 1 ∧ y ≠ 1 then OptionT.lift (h.draw (.adder s.S.E₁ V)) else pure 0
  let z := { z with views := update z.views n V, stA := update z.stA n a, stB := update z.stB n b }
  let (said, z) ← if y = 0 then (·, z) <$> dealerRound h A s l n inbox z else evaluatorRound h A s l g y n inbox z
  let sent ← OptionT.lift (each 3 fun x => (said.out x).elim (pure none) fun m => some <$> encrypt h s n V y x m)
  pure (said, { z with sent })
end Rounds

/-! ## A request -/
/-- A given fact holds at place `y`: it carries the party's own cookie, or the directed MACs of both other members. -/
def holds (s : Sess) (l : Dig) (y : Place) (f : Given) : OptionT (Prog Q R) Unit :=
  match f.2 with
  | .inl c => do need (c = (← OptionT.lift (h.draw (.cookie (s.party y) l f.1))))
  | .inr (a, b) => do
    need (a = (← OptionT.lift (h.draw (.directed s.S.D (s.party y) l f.1))))
    need (b = (← OptionT.lift (h.draw (.directed (s.party (across y)) (s.party y) l f.1))))
/-- The value of the first given rounding of `ν`. -/
def givenG (fs : List Given) (ν : Index) : Option (Vec 5 (ZMod 8)) :=
  fs.findSome? fun f => match f.1 with | .rounded ν' g => if ν' = ν then some g else none | _ => none
/-- Start (Algorithms 12 and 21): the session follows its rules and names the party. An evaluator of a session for attempts
refuses unless each given fact holds and the needed facts are given. It gives the party's place and `g` of the listed nonces. -/
def start (l : Dig) (rq : Request P) : OptionT (Prog Q R) (Place × (Index → Vec 5 (ZMod 8))) := do
  let s := rq.sess
  need s.Valid
  let y ← some' ((List.finRange 3).find? fun y => s.party y = rq.party)
  if y = 0 ∨ s.kind = .nonces then pure (y, 0) else do
    rq.facts.forM (holds h s l y)
    let given (f : Known) : Prop := f ∈ rq.facts.map Prod.fst
    need (∀ ν, (∀ r ∈ s.S.items ν, (givenG rq.facts ν).isSome ∧ ∀ a : Index, (a : ℕ) < r.1 → given (.failedAttempt (ν, a))) ∧
      (s.S.items ν = none → (∃ ν' > ν, (s.S.items ν').isSome) → given (.failedNonce ν)))
    pure (y, fun ν => (givenG rq.facts ν).getD 0)
/-- The rounds of a request that started (Algorithm 8, Replay): reply 0, then one reply for each delivery. The answer is the
last reply, with a cookie and directed MACs on each fact of its round. -/
def rounds (l : Dig) (rq : Request P) (y : Place) (g : Index → Vec 5 (ZMod 8)) : OptionT (Prog Q R) (Reply P) := do
  let s := rq.sess
  need (rq.deliveries.length ≤ s.last y)
  let V₀ ← OptionT.lift (h.ro (.first l s.header))
  let z₀ : Run P Memo := ⟨0, 0, 0, 0, 0, 0, fun _ => none, 0, 0, 0, 0, 0, 0, none, 0, fun _ => none, fun _ => none⟩
  let (said, z) ← rq.deliveries.zipIdx.foldlM (fun (x : Said P × Run P Memo) d => do
    let (inbox, V) ← openDelivery h s y d.2 d.1 x.2
    round h A s l g y (d.2 + 1) V inbox x.2) (← round h A s l g y 0 V₀ (fun _ => none) z₀)
  let reports ← OptionT.lift (said.facts.mapM fun f => do
    let c ← h.draw (.cookie rq.party l f)
    let macs ← each 4 fun j => if j = rq.party then pure 0 else h.draw (.directed rq.party j l f)
    pure (f, c, macs))
  pure ⟨z.sent, reports, said.sig⟩
end Stateless.Steps
