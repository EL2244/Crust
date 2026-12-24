import Refine.Seed.Statement.Batch
import Refine.Seed.Statement.SessionTop
import Refine.Seed.Statement.KeyForms
import Seed.Statement.PhaseDigests

/-!
# The keys phase's bounds hold for the game played with the inner call of the code's rounds

In the code's game an adversary hands a party the bytes of a delivery and gets what varve-keys returns: the bytes or the
abort of Member::step or, once the party has shown its seed, the abort or the named and silent parties of
Member::blame. The carry of a void batch goes to Member::new for the next one. A root of keys becomes final on the
bytes of a proof that the code's test passes. The other calls are those of Seed.Statement.PhaseDigests. Beside the
code's members the game keeps the machine's state, which moves on the posts that Refine.Seed.Log reads, with no filter
but ML-DSA's verification, and the events speak of this state. The claims say that the code answers as the machine does
and holds its state, that a written-out wrapper turns each adversary into one of Seed.Statement.PhaseDigests with the
same chance of each event, and that the bounds of that game follow. Three terms are added: Forge, the advantage of a
written-out reduction against ML-DSA for each key, the chance that two inputs of the digests meet, and the chance that
two different parts agree on all that the code sends, which needs equal ciphertexts and equal blinding values in the rests. ML-DSA and ML-KEM enter on bytes, as in
Refine.Seed.SessionTop. At FIPS 203's failure rate the bound on a jam, which silences three events, is void from about 2^87 calls or
2^67 rounds (see Small).

What stays outside. (1) The oracles are the model's, on objects, and the adversary calls them on objects. Each round of
each party runs under its own outside calls, which read the bytes that it hashes as the object that they encode in that
round. The draws and the digest of a run ignore the context that the code passes, and the digest of the slices read ignores its bytes.
H(post; ·) on heads other than dealings and H(batch; ·) are tables of their own. That one hash on bytes serves for all
is not claimed. (2) The game's parts have places that the code does not send, so bytes stand for the newest part that
an honest dealer made, the adversary hashed or, in a replay, the shown seeds give, and that the bytes fit. All malformed parts and slices share one digest.
Malformed dealings are named by 32 bytes of their digests. (3) The game gives slices a label of their own, so the
premise Lengths leaves out the plans in which a slice is as long as a part (16 pairs of a committee size 4 ≤ N ≤ 128 and a number of keyed views up to 2^14, 4
of them with N = 3f + 1). (4) The root of keys is the code's function of squares, digits and opened list, with
fixed hashes and matrices, and no claim binds a leaf to it. The secrecy of a sealed message is not claimed. (5) What the
session leaves is given: one table, the parties left out, and tails shared at degree f, which the adversary may know.
Batch seeds, the coins of signatures and the keys for the phase are independent draws or fixed values, not expansions
of the seed that the session hands on. The session's sid and the table's run and root are fixed before the keys are
drawn, where the code hashes sid from the lasting keys and the run from joins that hold the keys for the phase. (6) All keys of ML-DSA are honest draws, those of parties corrupt from the start
too, and no premise ties lasting keys to ext::lasting_pair and lasting_key, though the witness
Refine.Seed.Witness.Keyed.ok_met meets Ok with them. No round runs if a key for the phase fails.
Forge's game takes the caller's coins, which asks more of ML-DSA than the stock game. (7) A party takes no more rounds
after its digits if the squares give no view a key. (8) The chain is the call fix, and the adversary builds proofs from
the replies of the last step: the game has no call for the end of a batch with keys. The call erase closes a party, but for the round that signs the root, and
hides its secrets at corruption, and no claim ties it to Member::erased. (9) The wrapper and the reduction draw their
tables whole, and Costs counts their calls; that lazy sampling gives the same law is not proved for them. (10) For
ML-KEM the premise Scattered holds at 2^-255 for all but 2^-111 of the functions PRF (Lemma 6 of proofs/varve-padding.md), and it is not shown for SHAKE256. The
figures take δ = 2^-255: under each valid key, two coins
at most give one ciphertext. (11) That the keys
have the distribution of FIPS 203 is claimed of the values that the simulator's world gives its challenger (FrameCoded,
with Refine.Seed.KeyForms), and no claim plays ML-KEM's security on them. (12) The game runs step, the inner call of Member::round.
A round is this call, unless the delivery is early on a timely log (Refine.Seed.Batch.Round); then it gives TooFew and changes nothing. The
test reads the delivery, public keys and contexts alone, so an adversary can make it and skip the call. That step is not proved, so the claims bind
round only off a timely log. The machine has no such wait, and in the game a delivery without the member's own post, at a step other than
decide, silences Misblamed, RanOut and Apart. These three never happen off a timely log, so no claim bounds them for round. The calls of the
test are not counted. In the same way the game runs blame, the inner call of finish at a void end, without the wait for the member's own seed
(Refine.Seed.Batch.Void). The step from blame to finish is not proved either, so the claims bind finish only off a timely log, and the wait
earns no bound.
Adversaries are classical.
-/

noncomputable section
namespace Refine.Seed.BatchTop

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Common Refine.Seed.Batch
open _root_.Seed (Kem Sig chance)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Game Host Scene Act active
  nameOf runOf frameOf countedOf context view catchUp recorded seedsIn joinsIn trueSlices trueRead)
open _root_.Seed.Phase.Real (kinds Dealt Hashes In DCall Peek dHost serveD dPlay mark Code toObjects)
open Session (Wide rising parties present packF unpackF setOfPoints octets)
open SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded Forger)

/-! ## What is fixed before the draw -/

/-- Pure functions for ML-KEM, ML-DSA and the hashes that the game does not draw, the key generation of lasting keys,
the coins of signatures by party, batch and step, and the code's outside calls for each set of functions. Then what the
session leaves: the fixed table and its root, the parties left out at the start, the points of the tails and the
parties that hold theirs. The game exposes limit parties at most. -/
structure Given (st : setup.Setup) where
  base : Calls
  lasting : Key → ext.SigningKey × mldsa.verify.PublicKey
  hedge : F → ℕ → ℕ → Key
  ext : Calls → varve_keys.Ext
  table : table.Table
  root : Dig
  first : Finset F
  tail : F → Fin (keys st * 205) → F
  holds : Finset F
  limit : ℕ

variable {α : Type} {st : setup.Setup} (G : Given st)

def ground : Ground := ⟨G.root, dig G.table.head.run⟩
/-- ML-KEM-1024 and ML-DSA on bytes, as in Refine.Seed.SessionTop. -/
def session : SessionTop.Given Unit :=
  ⟨G.base.S, G.lasting, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => (G.ext G.base).toExt⟩
def kem : Kem Wide Key (Block 1568) (List ℕ) Ct Key := SessionTop.kem (session G)
def sig (lasting : Bool) : Sig Key Vk (Option ext.SigningKey) Msg Key (Option (List ℕ)) :=
  SessionTop.sig (session G) lasting

variable (st) in
abbrev Frame := Game F (kinds F Key (Block 1568) Ct st.f.val) Key (Fin (keys st * 8268 + 36) → F) (Columns st)
  (Batch.Places st) (Fin (keys st * 8268)) (Fin (keys st * 44)) (Fin (keys st * 205)) Dig 36 st.f.val
/-- The response that names a malformed dealing. It is not 0 where each dealing that unpacks is. -/
def marked (u : Key) (κ : Bool) (x : F) (c : Fin 36) : F :=
  if κ ∧ x = 0 then (if h : c.val < 32 then (((u ⟨c.val, h⟩).val + 1 : ℕ) : F) else 1) else 0
/-- The code's committee, matrices, orders, layout, forms, decoders and root. The game's own seeds and KEM are not
read. -/
def bareFrame : Frame st :=
  let q := plan G.base st (ground G) 0 0
  { base := { committee := q.committee, T := q.T, timely := q.timely, «name» := Prod.mk, run := Prod.mk, part := id
              id := fun r i d => (r, i, d), junk := fun r i u => (r, i, fun _ => none, marked u), junky := (· = none)
              blank := 0, counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk, root := q.root
              kem := ⟨fun a => (0, a), fun _ _ => (none, 0), fun _ _ => 0⟩, check := q.check, streamed := q.streamed
              place := q.place, mask := q.mask, square := q.square, digit := q.digit, lin := q.lin, const := q.const
              decDigits := q.decDigits, decCol := q.decCol }
    seed := fun _ _ => 0, kemSeed := fun n i s => (n, i, s), coins := fun r i s j => (r, i, s, j), limit := G.limit
    solve := fun _ _ _ => 0, cover := fun _ _ => 0, first := G.first, tail := G.tail, holds := G.holds }
variable (st) in
/-- The sets of parties that the term Split counts. -/
def sets : ℕ := max (st.n.val.choose (st.f.val + 2)) ((st.n.val + 1).choose (2 * st.f.val + 2))
/-- The game, with the written solver and cover for its simulator. -/
def frame : Frame st := { bareFrame G with solve := KeyForms.solve, cover := KeyForms.cover G.base }
abbrev τ := _root_.Seed.Phase.Real.τ (frame G).toCore Dig
/-- The draws of the game, and the host that they give. -/
abbrev Y := _root_.Seed.Phase.Real.Secrets F Key Wide Key (Block 1568) st.f.val × Dealt (frame G).toCore × Hashes (frame G).toCore Dig
variable {G} in
def host (y : Y G) : Host F (τ G) := dHost (kem G) y.1 y.2.1 y.2.2
variable (st) in
/-- A table of H(batch; ·) on the names of batches. -/
abbrev Names := Fin (st.f.val + 2) × Finset F → Dig
/-- A party's key for the phase (false) and its lasting key (true). -/
abbrev Holder := F × Bool

/-! ## The game's objects and the code's -/

variable {G} (h : In (frame G).toCore Dig → Dig) (T : Posts) (Nm : Names st) (vk : Holder → Vk)
variable (G) in
/-- A part that fails the check of each reader: no member is a node of the first sharing alone. -/
def failing : Part F (τ G) := (none, fun κ => if κ then some 0 else none)
/-- The digests of no part, of that part, of no slice and of a slice of zeros. -/
def marks : List Dig := [h (.part none), h (.part (some (failing G))), h (.slice none), h (.slice (some 0))]
/-- A point of the sharing κ among a active parties, without the places that the code does not send. -/
def cut (a : ℕ) (κ : Bool) (y : Batch.Places st → F) : Batch.Places st → F := fun c => if c.val < len st κ a then y c else 0
def cutPart (a : ℕ) (y : Part F (τ G)) : Part F (τ G) := (y.1, fun κ => (y.2 κ).map fun p => (cut a κ p.1, p.2))
variable (G) in
/-- The part that bytes hold, in one of three shapes: both points streamed, the second alone, or none. -/
def parsed (a : ℕ) (b : List ℕ) : Option (Part F (τ G)) :=
  let size κ := packedLen (len st κ a + 36)
  let rest κ : Option (Point F (τ G)) := (unpackF ((b.drop (1568 + if κ then size false else 0)).take (size κ))
    (len st κ a + 36)).map (pointOf st (len st κ a))
  let c : Ct := some (toBlock _ b)
  if b.length = 1568 then some (c, fun _ => none)
  else if b.length = 1568 + size false then (rest false).map fun p => (c, fun κ => if κ then none else some p)
  else if b.length = 1568 + size false + size true ∧ ∀ κ, (rest κ).isSome then some (c, rest) else none
/-- The game's parts have places that the code does not send. Bytes stand for the first of the known parts that they
fit, and else for the part with zeros there. All malformed bytes stand for the failing part. -/
def partUp (known : List (Part F (τ G))) (a : ℕ) (b : List ℕ) : Option (Part F (τ G)) :=
  if b = [] then none else
    some (((parsed G a b).map fun p => (known.find? (cutPart a · = p)).getD p).getD (failing G))
/-- The digest at a place of a list of slices. The code gives empty bytes the digest of no part and other bytes that do
not unpack that of the failing part, where the game has the digest of no slice. -/
def sliceUp (d : Dig) : Dig :=
  if d = h (.part none) ∨ d = h (.part (some (failing G))) then h (.slice none)
  else if d = h (.slice none) then h (.part none) else d
def short (d : Dig) : Key := fun i => d ⟨i.val, by omega⟩
/-- The body of party i's post with the digest d. A post of slices of the squares with a body, or with the digest of the failing part,
is no honest post, and it shows d at its sender's own place, which names no other party's slice. -/
def bodyUp (d : Dig) (i : F) : Body F (types st) → Body F (τ G)
  | .join ek => .join (toBlock _ ek) | .deal x => .deal x | .state x => .state x
  | .spread x => .spread fun j => if j ∉ committee st then h (.slice none) else
      if j = i ∧ ((x 0).isRight ∨ ∃ l ∈ committee st, x l = .inl (h (.part (some (failing G))))) then d
      else sliceUp h ((x j).elim id id)
  | .gather x => .gather x | .decide x => .decide x | .reveal s => .reveal s | .digits x => .digits x
  | .spreadKeys x => .spreadKeys (x.map fun x j => if j ∉ committee st then h (.slice none) else
      sliceUp h ((x j).elim id id))
  | .gatherKeys x => .gatherKeys x | .show x => .show x | .malformed s u => .malformed s (short u)
/-- An honest post as the code's. The digests of its slices are made again from their bytes. -/
def postDown (y : Post F (τ G)) : Post F (types st) :=
  (.sid, match y.2.1 with
    | .join ek => .join (ofBlock ek) | .deal x => .deal x | .state x => .state x | .spread x => .spread (.inl ∘ x)
    | .gather x => .gather x | .decide x => .decide x | .reveal s => .reveal s | .digits x => .digits x
    | .spreadKeys x => .spreadKeys (x.map (.inl ∘ ·)) | .gatherKeys x => .gatherKeys x | .show x => .show x
    | .malformed s _ => .malformed s 0,
    fun j => (y.2.2.1 j).map fun p => (ctBytes p.1, p.2), y.2.2.2)

variable (known : List (Part F (τ G))) (m : Member F (τ G))
def joinsDown (J : F → Option (Block 1568)) : F → Option (List ℕ) := fun j => (J j).map ofBlock
/-- The game's member as a state of Refine.Seed.Batch's machine, but for the posts that it has noted. -/
def bare : Member F (types st) :=
  { batch := m.batch, out := m.out, last := m.last, joins := m.joins.map joinsDown, held := m.held
    shares := fun i => (m.shares i).map fun y κ => cut (committee st \ m.out).card κ (y κ), values := m.values
    squares := m.squares, went := m.went, digits := m.digits, opened := m.opened, twice := m.twice, found := m.found }
def ctxDown : Ctx (τ G) → Ctx (types st)
  | .name n => .name (Nm n) | .run r => .run (r, committee st \ m.out) | .counted c => .counted c | .go g => .go g
  | .sid => .sid
variable (G) in
def proc (j : F) : Process := ⟨j.val, 0, if j ∈ G.holds then List.ofFn (G.tail j) else []⟩

/-! ## The code's hashes, read by a member in the state m -/

/-- The dealing that a head holds, as an input of the game's digest. -/
def postIn (c : Dig) (j : ℕ) (head : List ℕ) : Option (In (frame G).toCore Dig) :=
  let count := head.getD 1 0
  if 2 + 48 * count ≤ head.length ∧ head.getD 0 0 = 18 then
    match (bodyOf { G.base with S := { G.base.S with part := fun _ => h (.part none) } } st (proc G 0) (bare m) .deal j
      ⟨0, Log.digestsIn head count, head.drop (2 + 48 * count), [], none, false⟩).1 with
    | .deal d => some (.id (c, j, d)) | _ => none
  else none
/-- Bytes hold a part in the rounds that make and read dealings, a part or a slice in a replay, and else a slice. -/
def partIn (b : List ℕ) : In (frame G).toCore Dig :=
  let part : In (frame G).toCore Dig := .part (partUp known (committee st \ m.out).card b)
  let slice (w : ℕ) (other : In (frame G).toCore Dig) : In (frame G).toCore Dig :=
    (unpackF b w).elim other fun l => .slice (some (columns st l))
  if b = [] ∨ m.last = some .join ∨ m.last = some .deal then part
  else if m.last = some .reveal then slice (width st) part
  else slice (if m.went then keysWidth (st := st) (m.squares.getD 0) else width st) (.part (some (failing G)))
/-- H(post; ·) and H(part; ·). -/
def reading : Calls := { G.base with S := { G.base.S with
  post := fun c j head => ((postIn h m c j head).map h).getD (tabled T c j head)
  part := fun b => h (partIn known m b) } }
/-- All calls of party j in a round from the state m: the digests, the oracles and the draws y of the game. J holds the
joins under which the round runs, ρ the digest of the slices that it reads, junk the digests of the malformed dealings
that it replays, and sk the seed of the party's key for the phase. -/
def callsOf (y : Y G) (J : F → Option (Block 1568)) (ρ : Dig) (junk : F → Option Dig) (sk : Key) (j : F) : Calls :=
  let h := y.2.2.1
  let n : Fin (st.f.val + 2) × Finset F := (m.batch, m.out)
  let a := (committee st \ m.out).card
  { G.base with
    S := { (reading h T known m).S with
      run := fun _ b => h (.run (n, decoded (st := st)
        (fun J => (present (parties st) (joinsDown J)).flatMap fun x => x.1.val :: x.2) (fun _ => True) b))
      counted := fun r b => h (.counted (r, fun i => (decoded (st := st)
        (fun x => (present (parties st) x).flatMap fun x => x.1.val :: Log.bytesOf x.2) (fun _ => True) b i).map
          fun d => if junk i = some d then (host y).plan.junk r i (short d) else d))
      drawWide := fun s i _ _ _ => y.1.2.1 (n, i, s)
      drawKey := fun s i _ p l => if p = 1 then y.1.2.2 ((n, J), i, s, l) else if p = 6 then sk else
        if p = 8 then y.1.1 n i else if p = 9 then G.hedge j m.batch.val l else 0
      drawValues := fun s i _ p _ l => fit l
        (if p = 4 then List.ofFn (y.2.1.1 (n, J) i s) else List.ofFn (n := 36) (y.2.1.2 (n, J) i s))
      pad := fun _ _ _ _ _ l => fit l []
      stream := fun r κ i i' c l => fit l (pointList (len st (κ = 1) a) (y.2.2.2.1 r (κ = 1) i i' c))
      weigh := fun r κ i ds l => fit l (List.ofFn (y.2.2.2.2 r (κ = 1) i
        (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) fun i' => ds.getD (i'.val - 1) 0))) }
    batch := fun _ b x => Nm (.ofNat _ (b - 1), epsilon fun X => X ⊆ committee st ∧ setOfPoints X = x)
    go := fun c b => h (.go (c, fun s => if (square st s).isSome then
      ((unpackF b (keys st * 8224)).getD []).getD (s.1.val * width st + s.2.val) 0 else 0))
    read := fun _ => ρ }

/-! ## One round as the machine reads and writes it -/

variable (t : Trail) (j : F)
/-- The member with the posts that it has noted. -/
def down : Member F (types st) := { bare m with
  seen := fun s i => (m.seen s i).bind fun y => (t.first s i).map fun x =>
    (ctxDown Nm m y.1, (bodyOf (reading h T known m) st (proc G j) (bare m) s i x).1) }
variable (G) in
/-- The carry that the session hands to party j: the first batch, with the keys of the parties that are not left out. -/
def carryOf : session.Carry :=
  ⟨st.sid, G.table.head.run, ⟨⟨keyArr 0⟩, word j, st.sid⟩, 1#usize, vec ((rising G.first).map word),
    ringOf (present (rising (committee st \ G.first)) fun i => (vk (i, false)).getRight?.bind G.base.S.phaseKey),
    ⟨vec ((proc G j).tails.map word)⟩⟩
variable (G) in
/-- Each party that is not left out has a key for the phase. -/
def Keyed : Prop := ∀ i ∈ committee st \ G.first, ∃ u ∈ (vk (i, false)).getRight?, u ≠ [] ∧ (G.base.S.phaseKey u).isSome
/-- The steps whose posts a round reads. The first round reads nothing. -/
def Reads (s : Step) : Prop := ∃ l ∈ m.last, s = l ∨ s = .decide ∨ s = .gather ∨ (l = .reveal ∧ s.noted)

variable (b : List ℕ)
def postAt (k : Ctx (τ G)) (s : Step) (i : F) : Option Log.Message := if Reads m s then
  postOf (reading h T known m) st (proc G j) (bare m) (carryOf G vk j) b (ctxDown Nm m k) s i else none
/-- Party i's post x as the game's. Parts and slices count for the last step alone. A slice that did not come gets one
with another digest. -/
def gotUp (s : Step) (i : F) (x : Log.Message) : Got F (τ G) :=
  let y := bodyOf (reading h T known m) st (proc G j) (bare m) s i x
  let a := (committee st \ m.out).card
  let u := bodyUp h x.id i y.1
  if m.last ≠ some s then (u, none, none) else match u with
  | .deal _ => (u, partUp known a (partBytes a y.2.1), none)
  | .spread d => (u, y.2.1.map fun _ => failing G,
      if y.2.1 = none ∧ y.2.2 = none ∧ d j = h (.slice none) then some 0 else y.2.2)
  | _ => (u, y.2.1.map fun _ => failing G, y.2.2)
/-- The inbox that reads each step s under the context k s, with a second post as in Refine.Seed.Batch. -/
def inboxAt (k : Step → Ctx (τ G)) : Inbox F (τ G) :=
  (fun s i => (postAt h T Nm vk known m j b (k s) s i).map fun x => (k s, gotUp h T known m j s i x),
    fun s i => ((postAt h T Nm vk known m j b (k s) s i).filter fun x => x.twice ∨ ∃ y ∈ t.first s i, y.id ≠ x.id).map
      fun x => (k s, if (gotUp h T known m j s i x).1 = .malformed s 0 then .malformed s 1 else .malformed s 0))

variable (y : Y G)
/-- The contexts under which the member reads, as in Refine.Seed.Batch. -/
def contexts (s : Step) : Ctx (τ G) :=
  let q := (host y).plan
  let k := context q (catchUp q m (inboxAt y.2.2.1 T Nm vk known m t j b (context q m)))
  if m.last ≠ some .reveal then context q m s
  else if s = .spread ∨ s = .gather then
    .counted (recorded q (catchUp q m (inboxAt y.2.2.1 T Nm vk known m t j b k))) else k s
def inbox : Inbox F (τ G) := inboxAt y.2.2.1 T Nm vk known m t j b (contexts T Nm vk known m t j b y)
/-- The trail after a round that leads to m'. A new batch starts with an empty one. -/
def trailTo (m' : Member F (τ G)) : Trail := if m'.last = none then {} else
  { posted := if m'.last = some .reveal then t.posted else m'.last
    first := fun s i => t.first s i <|> if (m'.seen s i).isSome then
      postAt y.2.2.1 T Nm vk known m j b (contexts T Nm vk known m t j b y s) s i else none
    read := b :: t.read }
def steps : List Step :=
  [.join, .deal, .state, .spread, .gather, .decide, .reveal, .digits, .spreadKeys, .gatherKeys, .show]
/-- The signatures that pass on the entries of the delivery, at the steps that the round reads. -/
def passed : List (Holder × Msg × Option (List ℕ)) := (steps.filter (Reads m ·)).flatMap fun s =>
  ((Log.entriesFrom b 0).getD []).filterMap fun e =>
    (Log.accept (reading y.2.2.1 T known m).S.toCalls st.n.val (carryOf G vk j).keys
      (contextOf st (ctxDown Nm m (contexts T Nm vk known m t j b y s))) (number s) j.val b e).map fun p =>
        ((e.sender, false), (Log.context, Log.bytesOf p.id), some (Log.within b p.sig))
/-- What a round returns: the bytes of a post, an abort, or the named and the silent parties of a void batch. -/
abbrev Answer := List ℕ ⊕ Abort ⊕ Finset F × Finset F
/-- The answer where the machine moves from m to m' on the inbox i and posts nothing. -/
def silent (q : Plan F (τ G)) (i : Inbox F (τ G)) (m' : Member F (τ G)) : Answer :=
  if m'.last = none then .inr (.inr (m'.found.getD (∅, ∅)))
  else if m.last = some .join ∧ ∀ l ∈ active q m, (joinsIn q m (view q m i).1 l).isSome then .inr (.inl .Order)
  else .inr (.inl .TooFew)
/-- The answer where the machine does not move: none if there is no member for this batch. -/
def stays : Option Answer :=
  if m.last = none then none else some (.inr (.inl (if m.last = some .show then .Order else .TooFew)))
/-- The parts that a post makes. -/
def made (o : Post F (τ G)) : List (Part F (τ G)) := (parties st).filterMap o.2.2.1
/-- The parts and the head of the post o, which the party makes as it moves from m to m'. -/
def partsOf (m' : Member F (τ G)) (o : Post F (τ G)) : List (List ℕ) := partsBytes st (bare m') (postDown o)
def headOf (m' : Member F (τ G)) (o : Post F (τ G)) : List ℕ :=
  Log.headOf (reading h T (made o ++ known) m).S.toCalls (last st (bare m'))
    (bodyBytes st (proc G j) (bare m') (postDown o).2.1) (partsOf m' o)
/-- Who signs the post, what, and on which coins. -/
def toSign (m' : Member F (τ G)) (o : Post F (τ G)) : Holder × Msg × Key :=
  ((j, o.1 matches .sid), (Log.context, Log.bytesOf ((reading h T known m).S.post (contextOf st (ctxDown Nm m o.1))
    j.val (headOf h T known m j m' o))), G.hedge j m.batch.val (last st (bare m')))
def sealed (m' : Member F (τ G)) (o : Post F (τ G)) (s : Option (List ℕ)) : Answer :=
  s.elim (.inr (.inl .Signing)) fun s => .inl (Log.replyOf (headOf h T known m j m' o) s (partsOf m' o))
variable (st) in
/-- The lasting keys of the parties. -/
def lastingRing : setup.Keyring := ringOf (present (parties st) fun i => (vk (i, true)).getLeft?)
variable (G) in
/-- The calls under which a proof of a root is tested, and the proof b of T signatures on the root δ. -/
def testing : Calls := { G.base with S := SessionTop.testing (session G) T }
variable (G) in
def Proof (δ : Dig) (b : Slice U8) : Prop :=
  Session.Proves (testing G T).S { st with keys := lastingRing st vk } 27 δ (Rust.nats b.val)

/-! ## The code's game -/

variable (G) in
/-- The calls of Seed.Statement.PhaseDigests but rounds and roots; a round on a delivery's bytes; a root of keys with
the bytes of a proof; H(post; ·) on bytes and H(batch; ·) on names; verification keys, and their seeds once the holder
is read; and signatures of lasting keys on messages under another context and on posts of other steps or sessions. -/
inductive CCall
  | game (c : DCall (frame G).toCore Dig) | round (j : F) (b : Slice U8) | fix (k : Dig) (b : Slice U8)
  | post (c : Dig) (j : ℕ) (head : List ℕ) | «name» (n : Fin (st.f.val + 2) × Finset F) | verifyKey (a : Holder)
  | signSeed (a : Holder) | sign (a : F) (m : Msg) (coins : Key)
  | signPost (a : F) (c : Dig) (j : ℕ) (head : List ℕ) (coins : Key)
abbrev CCall.Reply : CCall G → Type
  | .game c => Option (c.Reply Wide Key) | .round .. => Option Answer | .fix .. => Unit | .post .. => Dig
  | .name _ => Dig | .verifyKey _ => Vk | .signSeed _ => Option Key | .sign .. => Option (List ℕ)
  | .signPost .. => Option (List ℕ)
variable (G) in
abbrev Adversary (α : Type) := Prog (CCall G) CCall.Reply α
/-- Rounds and roots come on bytes alone. -/
def Bare : DCall (frame G).toCore Dig → Prop | .act (.round ..) | .act (.fix _) => True | _ => False
/-- A part that the adversary hashes becomes known. -/
def noted : DCall (frame G).toCore Dig → List (Part F (τ G)) | .hash (.part (some p)) => p :: known | _ => known
/-- What a lasting key signs outside the phase's roots. -/
def outside : CCall G → Option (Holder × Msg × Key)
  | .sign a m c => if m.1 ≠ Log.context ∧ (∀ v ∈ m.1, v < 256) ∧ (∀ v ∈ m.2, v < 256) ∧ m.1.length ≤ Usize.max ∧
      m.2.length ≤ Usize.max then some ((a, true), m, c) else none
  | .signPost a c j head r => if head.length < 2 ^ 64 ∧ (∀ x ∈ head, x < 256) ∧
      ¬ (c = dig st.sid ∧ head.getD 0 0 = 27) then
      some ((a, true), (Log.context, Log.bytesOf (tabled T c j head)), r) else none
  | _ => none
/-- A key for the phase is read once its party is exposed, and a lasting key once its party is corrupt. -/
def Read (σ : Scene F (τ G)) (a : Holder) : Prop := if a.2 then a.1 ∈ σ.corrupt else a.1 ∈ σ.exposed
/-- Party j takes no round: it is left out at the start, corrupt, or erased and not at the round that signs the root, a key for the phase failed, or T go signatures came
on squares that give no view a key. -/
def Closed (σ : Scene F (τ G)) : Prop :=
  j ∉ committee st \ G.first ∨ j ∈ σ.corrupt ∨ (j ∈ σ.wiped ∧ (σ.mem j).last ≠ some .gatherKeys) ∨ ¬ Keyed G vk ∨
    ((σ.mem j).went ∧ ranks (st := st) ((σ.mem j).squares.getD 0) = [])

/-- The game's state, each party's trail, the known parts, the messages that each holder signed, whether two inputs of
the digests met or two different parts of a round agreed on their bytes, and whether a round read a forged post, whose signature passed under an unexposed
party's key for the phase on a digest that this key did not sign. -/
structure GhostOf (τ : _root_.Seed.Phase.Types) where
  σ : Scene F τ
  trail : F → Trail := fun _ => {}
  known : List (Part F τ) := []
  signed : List (Holder × Msg) := []
  met : Prop := False
  forged : Prop := False
inductive OutcomeOf (τ : _root_.Seed.Phase.Types)
  | closed | broken | stays | moves (m : Member F τ) (o : Option (Post F τ))
variable (G) in
abbrev Ghost := GhostOf (τ G)
variable (G) in
abbrev Outcome := OutcomeOf (τ G)

variable (g : Ghost G)
/-- The state in which every post counts, so that no filter acts but the signatures that Log reads. -/
def unfiltered (σ : Scene F (τ G)) : Scene F (τ G) := { σ with exposed := Finset.univ }
def inboxOf : Inbox F (τ G) := inbox T Nm vk g.known (g.σ.mem j) (g.trail j) j b y
/-- One round of the machine on the delivery b. -/
def outcome : Outcome G :=
  if Closed vk j g.σ then .closed else if (g.σ.mem j).last ≠ none ∧ Log.entriesFrom b 0 = none then .broken else
  match (host y).out (unfiltered g.σ) j (inboxOf T Nm vk j b y g) with
  | none => .stays
  | some (m', o) => .moves m' o
open _root_.Seed.Phase (parts) in
/-- The parts that the round makes: those of its dealing, or those that the shown seeds give in a replay. -/
def fresh : List (Part F (τ G)) :=
  let m := g.σ.mem j; let q := (host y).plan; let i := inboxOf T Nm vk j b y g
  if m.last = some .reveal then (parties st).flatMap fun l => (parties st).filterMap fun r =>
    (seedsIn q m (view q m i).1 l).bind fun s =>
      parts q ((host y).tablesOf m i) (frameOf q (catchUp q m i)) l s r
  else match outcome T Nm vk j b y g with | .moves _ (some o) => made o | _ => []
/-- The digests of the malformed dealings that a replay reads. -/
def junk (l : F) : Option Dig :=
  let m := g.σ.mem j; let n := catchUp (host y).plan m (inboxOf T Nm vk j b y g)
  if m.last = some .reveal then match n.seen .deal l with
    | some (_, .malformed ..) => ((trailTo T Nm vk g.known m (g.trail j) j b y n).first .deal l).map (·.id)
    | _ => none
  else none
/-- The calls under which the code runs this round. -/
def callsAt (sk : Key) : Calls :=
  let m := g.σ.mem j; let q := (host y).plan; let i := inboxOf T Nm vk j b y g
  let ρ : Dig := if m.last = some .reveal then
      trueRead q ((host y).tablesOf m i) (catchUp q m i) (seedsIn q m (view q m i).1)
    else match outcome T Nm vk j b y g with | .moves _ (some (_, .gather (some x), _)) => x.1 | _ => 0
  callsOf T Nm (fresh T Nm vk j b y g ++ g.known) m y ((host y).listed m i) ρ (junk T Nm vk j b y g) sk j
/-- Two inputs of the digests meet in this round, or two different parts that it makes agree on their bytes. Two marks are equal. Or the delivery shows one of the collisions of
Refine.Seed.Batch. Or a slice that came, was made or was made again has the digest of one of the first three marks. Or two parts that the
round makes differ only where the code sends nothing. Or the party reads a post of slices in its own name whose digest
is that of its own slice. Or, in a replay, a noted post of slices has the digest of its
sender's own true slice, or a held dealing that of a malformed one. Or the game's filter drops a post of an unexposed
party that signed each digest under which a signature of its key passed. -/
def Meets : Prop :=
  let h := y.2.2.1; let m := g.σ.mem j; let t := g.trail j; let q := (host y).plan; let i := inboxOf T Nm vk j b y g
  let H := callsAt T Nm vk j b y g 0; let d := down h T Nm g.known m t j; let c := carryOf G vk j
  let n := catchUp q m i; let sl := trueSlices q ((host y).tablesOf m i) n (seedsIn q m (view q m i).1)
  ¬ (marks h).Nodup ∨
  Clashes H st (ground G) (proc G j) d c t b ∨ Repeats H st (ground G) (proc G j) d c t b ∨
  (m.last = some .reveal ∧ Mimics H st (ground G) (proc G j) d c t b) ∨
  (∃ z, h (.slice (some z)) ∈ (marks h).take 3 ∧ ((∃ s l, ∃ x ∈ i.1 s l, x.2.2.2 = some z) ∨
    (∃ m' o l, outcome T Nm vk j b y g = .moves m' (some o) ∧ o.2.2.2 l = some z) ∨
    (m.last = some .reveal ∧ ∃ l r, sl l r = some z))) ∨
  (∃ p ∈ fresh T Nm vk j b y g, ∃ p' ∈ fresh T Nm vk j b y g, p ≠ p' ∧
    cutPart (committee st \ m.out).card p = cutPart (committee st \ m.out).card p') ∨
  (m.last = some .spread ∧ ∃ x ∈ postAt h T Nm vk g.known m j b (contexts T Nm vk g.known m t j b y .spread) .spread j,
    ∃ k u, (j, k, Body.spread u) ∈ g.σ.log ∧ x.id = u j) ∨
  (m.last = some .reveal ∧ ∃ l,
    (∃ x ∈ (trailTo T Nm vk g.known m t j b y n).first .spread l, x.id = h (.slice (sl l l))) ∨
    ∃ x ∈ m.held l, junk T Nm vk j b y g l = some (q.id (runOf q m) l x)) ∨
  ∃ l ∉ g.σ.exposed, (∃ s, ((host y).filtered g.σ i).1 s l ≠ i.1 s l ∨ ((host y).filtered g.σ i).2 s l ≠ i.2 s l) ∧
    ∀ o ∈ passed T Nm vk g.known m t j b y, o.1 = (l, false) → (o.1, o.2.1) ∈ g.signed
variable (G) in
/-- The root that the keys' root k gives, and the message that party l signs on a root. -/
def rootOf (k : Dig) : Dig := G.base.shown G.root k
variable (st) in
def rootMsg (δ : Dig) (l : ℕ) : Msg := (Log.context, Log.bytesOf (tabled T (dig st.sid) l ([27, 0] ++ Log.bytesOf δ)))

/-- The signature that a call asks for. -/
def asked : CCall G → Option (Holder × Msg × Key)
  | .round j b => match outcome T Nm vk j (Rust.nats b.val) y g with
    | .moves m' (some o) => some (toSign y.2.2.1 T Nm g.known (g.σ.mem j) j m' o) | _ => none
  | c => outside T c
/-- The state after a call. cert says which proofs of a root pass. A meeting counts only if no earlier round read a forged post. -/
def moved (cert : Dig → Slice U8 → Prop) (c : CCall G) : Ghost G :=
  let signed := ((asked T Nm vk y g c).map fun r => (r.1, r.2.1)).toList ++ g.signed
  match c with
  | .game c => if Bare c then g else { g with σ := (serveD (kem G) y.1 y.2.1 y.2.2 c g.σ).2, known := noted g.known c }
  | .round j b => let b := Rust.nats b.val
    let u : Ghost G := { g with
      met := g.met ∨ (¬ g.forged ∧ Meets T Nm vk j b y g)
      forged := g.forged ∨ ∃ o ∈ passed T Nm vk g.known (g.σ.mem j) (g.trail j) j b y,
        o.1.1 ∉ g.σ.exposed ∧ (o.1, o.2.1) ∉ g.signed }
    match outcome T Nm vk j b y g with
    | .closed => g
    | .broken => u
    | .stays => u
    | .moves m' o => { u with
        signed := signed, known := (o.map made).getD [] ++ g.known
        trail := Function.update g.trail j (trailTo T Nm vk g.known (g.σ.mem j) (g.trail j) j b y m')
        σ := { (host y).step (unfiltered g.σ) (.round j (inboxOf T Nm vk j b y g)) with
          exposed := g.σ.exposed
          secret := if m'.went ∧ g.σ.secret = none then some (if st.f.val < (m'.out ∪ g.σ.exposed).card then none
            else some ((host y).family g.σ m' 0)) else g.σ.secret } }
  | .fix k b =>
    let δ := rootOf G k
    { g with
      met := g.met ∨ (¬ g.forged ∧
        ∃ l ∈ committee st, ¬ Host.Signed g.σ l δ ∧ ((l, true), rootMsg st T δ l.val) ∈ g.signed)
      σ := if cert k b then { g.σ with fixed :=
        (δ, ∀ l, ((g.σ.mem l).out ∪ {i ∈ committee st | i ∈ g.σ.corrupt}).card ≤ st.f.val) :: g.σ.fixed } else g.σ }
  | _ => { g with signed := signed }
/-- The machine's answer, with the seeds sd and the signature s that the call asked for. -/
def answer (sd : Holder → Key) (s : Option (List ℕ)) : (c : CCall G) → c.Reply
  | .game c => if Bare c then none else some (serveD (kem G) y.1 y.2.1 y.2.2 c g.σ).1
  | .round j b => let b := Rust.nats b.val; let m := g.σ.mem j
    match outcome T Nm vk j b y g with
    | .closed => none | .broken => some (.inr (.inl .Malformed)) | .stays => stays m
    | .moves m' none => some (silent m (host y).plan (inboxOf T Nm vk j b y g) m')
    | .moves m' (some o) => some (sealed y.2.2.1 T g.known m j m' o s)
  | .fix .. => ()
  | .post c l head => tabled T c l head
  | .name n => Nm n
  | .verifyKey a => vk a
  | .signSeed a => if Read g.σ a then some (sd a) else none
  | .sign .. => s
  | .signPost .. => s

variable (G) in
/-- The draws: those of Seed.Statement.PhaseDigests, the seeds of signature keys, and the tables of H(post; ·) and
H(batch; ·). -/
abbrev CDraws := Y G × (Holder → Key) × Posts × Names st
instance : Fintype (CDraws G) := .ofFinite _
variable (G) in
def keysOf (sd : Holder → Key) (a : Holder) : Vk := ((sig G a.2).keygen (sd a)).1
variable (G) in
def signWith (sd : Holder → Key) (r : Holder × Msg × Key) : Option (List ℕ) :=
  (sig G r.1.2).sign ((sig G r.1.2).keygen (sd r.1)).2 r.2.1 r.2.2

variable (z : CDraws G)
/-- The setup with the drawn lasting keys, and a party's identity. -/
def setupOf : setup.Setup := { st with keys := lastingRing st (keysOf G z.2.1) }
def identity : setup.Identity := ⟨(G.lasting (z.2.1 (j, true))).1, Rust.arr _ 0, keyArr 0⟩
/-- The machine's state beside the code's members and carries. -/
structure WorldOf (τ : _root_.Seed.Phase.Types) where
  ghost : GhostOf τ
  code : F → Option varve_keys.batch.Member
  carry : F → session.Carry
variable (G) in
abbrev World := WorldOf (τ G)
variable (W : World G)
/-- The member that Member::new gives, if any. -/
def begun : core.result.Result varve_keys.batch.Member session.Carry → Option varve_keys.batch.Member
  | .Ok r => some r
  | .Err _ => none
/-- The code's round on the delivery b, from a new member at the first call of a batch. After the member has shown its
seed the call is blame, and a void end hands on the carry. None if there is no member or the call does not return. -/
def run (b : Slice U8) : Option (Answer × Option varve_keys.batch.Member × session.Carry) :=
  let X := G.ext (callsAt z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 W.ghost (z.2.1 (j, false)))
  (W.code j <|> (ran (@varve_keys.batch.Member.new X (setupOf z) (word j) G.table (W.carry j))).bind begun).bind fun r =>
    if r.last = some .Reveal then (ran (@varve_keys.batch.Member.blame X r (setupOf z) b)).bind fun o => match o.1 with
      | .Ok (.Void named silent c) => some (.inr (.inr (pts named.val, pts silent.val)), none, c)
      | .Ok (.Keys ..) => none
      | .Err e => some (.inr (.inl e), some o.2, W.carry j)
    else (ran (@varve_keys.batch.Member.step X r (setupOf z) (identity j z) b)).map fun o =>
      ((Log.outcome octets o.1).map id .inl, some o.2, W.carry j)
def step (c : CCall G) : World G :=
  let g := moved z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 W.ghost (fun k b => ran (@varve_keys.batch.certified
    (G.ext (testing G z.2.2.1)) (setupOf z) (digArr G.root) (digArr k) b) = some true) c
  match c with
  | .round j b => match if Closed (keysOf G z.2.1) j W.ghost.σ then none else run j z W b with
    | some o => ⟨g, Function.update W.code j o.2.1, Function.update W.carry j o.2.2⟩
    | none => { W with ghost := g }
  | _ => { W with ghost := g }
def machine (c : CCall G) : c.Reply := answer z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 W.ghost z.2.1
  ((asked z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 W.ghost c).map (signWith G z.2.1)).join c
/-- A round is answered by the code. -/
def reply : (c : CCall G) → c.Reply
  | .round j b => if Closed (keysOf G z.2.1) j W.ghost.σ then none else (run j z W b).map (·.1)
  | .game c => machine z W (.game c) | .fix k b => machine z W (.fix k b) | .post c l h => machine z W (.post c l h)
  | .name n => machine z W (.name n) | .verifyKey a => machine z W (.verifyKey a) | .signSeed a => machine z W (.signSeed a)
  | .sign a m c => machine z W (.sign a m c) | .signPost a c l h r => machine z W (.signPost a c l h r)
def worldOf (cs : List (CCall G)) : World G := cs.foldr (fun c W => step z W c)
  ⟨{ σ := .start G.first }, fun _ => none, carryOf G (keysOf G z.2.1)⟩
/-- The code's game. -/
def cPlay (𝒜 : Adversary G α) (E : α → CDraws G → World G → Prop) : ℝ :=
  chance (fun z c cs => (reply z (worldOf z cs) c, c :: cs)) [] 𝒜 fun a z cs => E a z (worldOf z cs)
/-- An event of Seed.Statement.PhaseDigests, read on the machine's state. -/
def onGhost (E : α → Host F (τ G) → Scene F (τ G) → Prop) (a : α) (z : CDraws G) (W : World G) : Prop :=
  E a (host z.1) W.ghost.σ
def Met (_ : α) (_ : CDraws G) (W : World G) : Prop := W.ghost.met

/-! ## The wrapper -/

section Wrapper
open _root_.Seed.Phase (capsule keyPair parts trueDeal round)
variable (G) in
abbrev DProg (α : Type) := Prog (DCall (frame G).toCore Dig) (DCall.Reply Wide Key) α
def ask (c : DCall (frame G).toCore Dig) : DProg G (c.Reply Wide Key) := call c
/-- The draws y with the answer of an oracle at its place. -/
def learned : (c : DCall (frame G).toCore Dig) → c.Reply Wide Key → Y G
  | .hash a, d => (y.1, y.2.1, Function.update y.2.2.1 a d, y.2.2.2)
  | .hashStream r κ i l c, d => (y.1, y.2.1, y.2.2.1,
      fun r' κ' i' l' c' => if (r', κ', i', l', c') = (r, κ, i, l, c) then d else y.2.2.2.1 r' κ' i' l' c', y.2.2.2.2)
  | .hashWeigh r κ i x, d => (y.1, y.2.1, y.2.2.1, y.2.2.2.1,
      fun r' κ' i' x' => if (r', κ', i', x') = (r, κ, i, x) then d else y.2.2.2.2 r' κ' i' x')
  | .peek (.dealt r i s), d => (y.1,
      (fun r' i' s' => if (r', i', s') = (r, i, s) then d.1 else y.2.1.1 r' i' s',
        fun r' i' s' => if (r', i', s') = (r, i, s) then d.2 else y.2.1.2 r' i' s'), y.2.2)
  | .peek (.keySeed a), d => ((y.1.1, Function.update y.1.2.1 a d, y.1.2.2), y.2)
  | .peek (.coins a), d => ((y.1.1, y.1.2.1, Function.update y.1.2.2 a d), y.2)
  | _, _ => y
/-- Asks each call in turn and notes the answers, and does so k times over, each time on the calls that the answers so
far give. -/
def learn : List (DCall (frame G).toCore Dig) → Y G → DProg G (Y G)
  | [], y => pure y
  | c :: l, y => do let d ← ask c; learn l (learned y c d)
def settle (wants : Y G → List (DCall (frame G).toCore Dig)) : ℕ → Y G → DProg G (Y G)
  | 0, y => pure y
  | k + 1, y => do let y ← learn (wants y) y; settle wants k y
/-- The calls whose answers a round reads before the member's secrets: the marks, the digests of heads and parts in the
delivery, the contexts and, in a replay, all that the shown seeds give. -/
def wants (y : Y G) : List (DCall (frame G).toCore Dig) :=
  let h := y.2.2.1; let q := (host y).plan; let i := inbox T Nm vk known m t j b y; let x := (view q m i).1
  let n := if m.last = some .reveal then catchUp q m i else m
  let k := contextOf st (ctxDown Nm m (contexts T Nm vk known m t j b y .deal))
  let r := runOf q n; let H := (host y).tablesOf m i; let sd := seedsIn q m x; let fr := frameOf q n
  let named (l : F) : Option (In (frame G).toCore Dig) := match n.seen .deal l with
    | some (_, .deal d) => some (.id (r, l, d))
    | some (_, .malformed _ u) => some (.id (r, l, fun _ => h (.part none), mark (frame G).toCore l u)) | _ => none
  let shown := present (parties st) sd
  let fixed : List (In (frame G).toCore Dig) := [.part none, .part (some (failing G)), .slice none, .slice (some 0), .run (nameOf q m, (frameOf q m).joins),
      .run (nameOf q m, (host y).listed m i),
      .counted (runOf q m, fun l => (m.held l).map (q.id (runOf q m) l)),
      .counted (r, fun l => if l ∈ active q n then (named l).map h else none),
      .go (countedOf q m, m.squares.getD 0), .go (countedOf q m, (m.squares <|> _root_.Seed.Phase.decoded q m x).getD 0)]
  (fixed ++ ((Log.entriesFrom b 0).getD []).flatMap (fun e =>
      (postIn h m k (e.sender % 256) (Log.within b e.head)).toList ++ [partIn known m (Log.within b e.part)]) ++
    (present (parties st) m.held).map (fun d => In.id (runOf q m, d.1, d.2)) ++ (parties st).filterMap named).map .hash ++
  if m.last ≠ some .reveal then [] else
    [.hash (.read (recorded q n, fun l => if l ∈ active q n then
      some fun l' => q.slice (trueSlices q H n sd l l') else none))] ++
    shown.flatMap fun u => [.peek (.keySeed (nameOf q m, u.1, u.2)), .peek (.dealt (nameOf q m, fr.joins) u.1 u.2)] ++
      ((trueDeal q H n sd u.1).map fun d => [.hash (.id (r, u.1, d)),
        .hashWeigh r false u.1 (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) d.1),
        .hashWeigh r true u.1 (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) d.1)]).getD [] ++
      (parties st).flatMap fun l => [.peek (.coins ((nameOf q m, fr.joins), u.1, u.2, l)),
          .hash (.part (parts (τ := τ G) q H fr u.1 u.2 l)), .hash (.slice (trueSlices q H n sd u.1 l))] ++
        ((capsule q H fr u.1 u.2 l).map fun c => [false, true].flatMap fun κ => .hashStream r κ u.1 l c.2 ::
          ((sd l).map fun s => .hashStream r κ u.1 l (q.kem.decaps (keyPair q H (nameOf q m) l s).2 c.1)).toList).getD []
/-- The state that the member with the key ek reaches on the inbox i as it posts o. All but its points follows from
posts and from the answers so far, and of its points only which it holds matters. -/
def follow (ek : Block 1568) (i : Inbox F (τ G)) (o : Option (Post F (τ G))) : Member F (τ G) :=
  let g := host y
  let q : Plan F (τ G) := if m.last = some .reveal then g.plan else
    { g.plan with kem := ⟨fun a => (ek, a), g.plan.kem.encaps, g.plan.kem.decaps⟩ }
  let m' := ((round q (g.tablesOf m i) (g.env j) m i).map (·.1)).getD m
  match o with
  | some (_, .state x, _) => { m' with shares := fun l => if ∃ d, x l = some (true, d) then some 0 else none }
  | _ => m'
/-- The answers so far, the game's state but for points and logs, the trails, the known parts and each party's key in
its batch. -/
structure ShadowOf (Y : Type) (τ : _root_.Seed.Phase.Types) where
  y : Y
  σ : Scene F τ
  trail : F → Trail := fun _ => {}
  known : List (Part F τ) := []
  own : F → Block 1568 := fun _ => 0
/-- The wrapper reads a delivery, passes its posts on, and writes and signs the post that comes back. -/
def hosted (sd : Holder → Key) : (c : CCall G) → ShadowOf (Y G) (τ G) → DProg G (c.Reply × ShadowOf (Y G) (τ G))
  | .game c, s => if Bare c then pure (none, s) else (fun a => (some a, { s with
      known := noted s.known c, σ := match c with | .act u => (host s.y).step s.σ u | _ => s.σ })) <$> ask c
  | .round j b, s => do
    let vk := keysOf G sd; let b := Rust.nats b.val; let m := s.σ.mem j; let t := s.trail j
    if Closed vk j s.σ then pure (none, s) else
    if m.last ≠ none ∧ Log.entriesFrom b 0 = none then pure (some (.inr (.inl .Malformed)), s) else
    let y ← settle (wants T Nm vk s.known m t j b) 7 s.y
    let i := inbox T Nm vk s.known m t j b y
    let o : Option (Option (Post F (τ G))) ← ask (.act (.round j i))
    match o with
    | none => pure (stays m, { s with y := y })
    | some o =>
      let m' := follow m j y (s.own j) i o
      let s := { s with
        σ := { s.σ with mem := Function.update s.σ.mem j m' }
        trail := Function.update s.trail j (trailTo T Nm vk s.known m t j b y m') }
      match o with
      | none => pure (some (silent m (host y).plan i m'), { s with y := y })
      | some o =>
        let y ← learn ((partsOf m' o).map fun p => .hash (partIn (made o ++ s.known) m p)) y
        let y ← learn ((postIn y.2.2.1 m (contextOf st (ctxDown Nm m o.1)) j.val
          (headOf y.2.2.1 T s.known m j m' o)).toList.map .hash) y
        pure (some (sealed y.2.2.1 T s.known m j m' o (signWith G sd (toSign y.2.2.1 T Nm s.known m j m' o))), { s with
          y := y, known := made o ++ s.known
          own := match o.2.1 with | .join ek => Function.update s.own j ek | _ => s.own })
  | .fix k b, s => if Proof G T (keysOf G sd) (rootOf G k) b then (fun _ => ((), s)) <$> ask (.act (.fix (rootOf G k)))
      else pure ((), s)
  | .post c l head, s => pure (tabled T c l head, s)
  | .name n, s => pure (Nm n, s)
  | .verifyKey a, s => pure (keysOf G sd a, s)
  | .signSeed a, s => pure (if Read s.σ a then some (sd a) else none, s)
  | .sign a u r, s => pure (((outside T (.sign a u r : CCall G)).map (signWith G sd)).join, s)
  | .signPost a c l h r, s => pure (((outside T (.signPost a c l h r : CCall G)).map (signWith G sd)).join, s)
instance : Fintype ((Holder → Key) × Posts × Names st) := .ofFinite _
/-- The wrapper draws the signing keys and the two tables. -/
def wrap (𝒜 : Adversary G α) : DProg G α := do
  let d ← sample (unif ((Holder → Key) × Posts × Names st))
  let o ← 𝒜.serve (hosted d.2.1 d.2.2 d.1) { y := Classical.arbitrary _, σ := .start G.first }
  pure o.1
end Wrapper

/-! ## The reduction to ML-DSA -/

/-- The signatures under holders' keys that a call hands in. -/
def offered : CCall G → List (Holder × Msg × Option (List ℕ))
  | .round j b => passed T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y
  | .fix k b => (List.range st.t.val).map fun l => let i := (Rust.nats b.val).getD (3310 * l) 0
      ((i, true), rootMsg st T (rootOf G k) i, some (((Rust.nats b.val).drop (3310 * l + 1)).take 3309))
  | _ => []
/-- One answer of the reduction for the holder a, which plays the machine on bytes with the challenge's key as a's. It
notes the first signature under this key on a message that it did not send to the signer, and then asks no more. -/
def forger (a : Holder) (key : Vk) (c : CCall G) (s : Ghost G × List Msg × Option (Msg × Option (List ℕ))) :
    Forger (c.Reply × Ghost G × List Msg × Option (Msg × Option (List ℕ))) :=
  let vk := Function.update (keysOf G z.2.1) a key
  let found := s.2.2 <|> ((offered z.2.2.1 z.2.2.2 vk z.1 s.1 c).find? fun o =>
    o.1 = a ∧ (sig G a.2).verify key o.2.1 o.2.2 ∧ o.2.1 ∉ s.2.1).map (·.2)
  let reply (u : Option (List ℕ)) := answer z.2.2.1 z.2.2.2 vk z.1 s.1 z.2.1 u c
  let g := moved z.2.2.1 z.2.2.2 vk z.1 s.1 (fun k => Proof G z.2.2.1 vk (rootOf G k)) c
  match asked z.2.2.1 z.2.2.2 vk z.1 s.1 c with
  | none => pure (reply none, g, s.2.1, found)
  | some r => if r.1 ≠ a then pure (reply (signWith G z.2.1 r), g, s.2.1, found)
    else if found.isSome then pure (reply none, g, s.2.1, found)
    else (fun u : Option (List ℕ) => (reply u, g, r.2.1 :: s.2.1, found)) <$>
      call (R := Sig.Reply Vk (Option (List ℕ))) (some r.2)
def toEuf (a : Holder) (𝒜 : Adversary G α) : Forger (Option (Msg × Option (List ℕ))) := do
  let key : Vk ← call (R := Sig.Reply Vk (Option (List ℕ))) none
  let z ← sample (unif (CDraws G))
  let o ← 𝒜.serve (forger z a key) ({ σ := .start G.first }, [], none)
  pure o.2.2.2
/-- The term Forge, over both keys of each party. -/
def forge (𝒜 : Adversary G α) : ℝ := ∑ a ∈ committee st ×ˢ (Finset.univ : Finset Bool), (sig G a.2).euf (toEuf a 𝒜)

/-! ## The claims -/

/-- H has the KEM, the signatures, the matrices and the hashes of trees and roots of base, and gives as many values as a
call asks for. -/
def Like (base H : Calls) : Prop :=
  SessionTop.Like base.S H.S ∧ H.S.root = base.S.root ∧ H.S.node = base.S.node ∧ H.keyLeaf = base.keyLeaf ∧
    H.keysRoot = base.keysRoot ∧ H.shown = base.shown ∧ H.matrix = base.matrix
variable (st) in
/-- A slice of the squares is not as long as a part, for any number of active parties. The game gives slices a label of
their own, and a replay hashes both. -/
def Lengths : Prop := ∀ a, 2 * st.f.val < a → a ≤ st.n.val →
  let size κ := packedLen (len st κ a + 36)
  packedLen (width st) ∉ [1568, 1568 + size false, 1568 + size false + size true]
variable (G) in
/-- Words have 64 bits, the setup's sizes and plan are in range with a keyed view and meet Lengths, base meets Session.Laws, the outside calls give the values of
each such H, keys that pass ML-KEM's check have 1,568 bytes, lasting keys are expanded keys of ML-DSA, root is the
root of the table, which holds the setup's name, at most f parties are left out at the start and at most f others exposed, and the tails are shared at degree f. -/
def Ok : Prop := 2 ^ 63 ≤ Usize.max ∧ SetupOk st ∧ keys st ≠ 0 ∧ Lengths st ∧ Session.Laws G.base.S ∧
  (∀ k, G.base.S.kemValid k → k.length = 1568) ∧
  (∀ H, Like G.base H → @CallsAre (G.ext H) H ∧ @table.Table.root (G.ext H).toExt G.table ⦃ d => dig d = G.root ⦄ ∧
    G.table.head.sid = st.sid) ∧
  (∀ s, Log.SigningOk (G.lasting s).1 ∧ Log.PublicOk (G.lasting s).2) ∧ G.first ⊆ committee st ∧
  G.first.card ≤ st.f.val ∧ G.limit ≤ st.f.val ∧ _root_.Seed.Phase.Low st.f.val G.tail

/-- The premise on outside calls can be met: outside calls that give the values of base give, with other hashes, those
of H, and the same root of each table. -/
def ExtExists : Prop := ∀ (X : varve_keys.Ext) (base : Calls), @CallsAre X base →
  ∃ ext : Calls → varve_keys.Ext, ∀ H, Like base H → @CallsAre (ext H) H ∧
    ∀ x, @table.Table.root (ext H).toExt x = @table.Table.root X.toExt x

/-- The game meets the premise of its claim, and labels for its translation of digests exist. -/
def FrameFits : Prop := ∀ st (G : Given st), Ok G →
  (frame G).Ok st.n.val (sets st) (1 / 3329 ^ 36) ∧ Nonempty (Code (frame G).toCore Dig)

/-- The game, and each game on fixed secrets in which Bounds plays the simulator, read the code's layout of keys. So the
claims of Refine.Seed.KeyForms hold for them, under Ok with each KEM that the outside calls of a round meet. -/
def FrameCoded : Prop := ∀ st (G : Given st), KeyForms.Coded G.base (frame G) ∧
  (∀ x, KeyForms.Coded G.base (_root_.Seed.Phase.Real.fixedGame (kem G) x (frame G))) ∧
  (Ok G → ∀ H L m, Like G.base H → @LockTop.KemIs (G.ext H) L m → m.Ex = KeyForms.matrixOf G.base)

/-- On every draw and after any calls, unless two inputs of the digests have met, two different parts of a round have agreed
on their bytes or a signature was forged: the code answers each call as the machine does, each member holds the
machine's state, a party with no member holds the carry of the machine's batch, and the code's test of a proof passes exactly on T signatures. -/
def CodeIsMachine : Prop := ∀ st (G : Given st), Ok G → ∀ (z : CDraws G) cs,
  let W := worldOf z cs; let T := z.2.2.1; let Nm := z.2.2.2
  (∀ c, ¬ (worldOf z (c :: cs)).ghost.met → ¬ (worldOf z (c :: cs)).ghost.forged → reply z W c = machine z W c) ∧
  (¬ W.ghost.met → ¬ W.ghost.forged → ∀ j ∈ committee st \ G.first,
    let m := W.ghost.σ.mem j; let d := down z.1.2.2.1 T Nm W.ghost.known m (W.ghost.trail j) j
    (∀ r ∈ W.code j, Holds (callsOf T Nm [] m z.1 (frameOf (host z.1).plan m).joins 0 (fun _ => none) (z.2.1 (j, false)) j)
      st (ground G) (proc G j) d (W.carry j) (W.ghost.trail j) r) ∧
    (W.code j = none → start st (W.carry j) = { d with found := none } ∧ Fits st (proc G j) (W.carry j))) ∧
  ∀ k b, ran (@varve_keys.batch.certified (G.ext (testing G T)) (setupOf z) (digArr G.root) (digArr k) b) =
    some (decide (Proof G T (keysOf G z.2.1) (rootOf G k) b))

/-- Each event of the game with a real KEM and real digests keeps its chance in the code's game, up to Forge and the
chance that two inputs of the digests meet or two different parts of a round agree on their bytes. -/
def Carries : Prop := ∀ (α : Type) st (G : Given st), Ok G →
  ∀ (𝒜 : Adversary G α) (E : α → Host F (τ G) → Scene F (τ G) → Prop),
    |cPlay 𝒜 (onGhost E) - dPlay (kem G) (wrap 𝒜) E| ≤ forge 𝒜 + cPlay 𝒜 Met

/-- At most q calls, c rounds, and D entries in a delivery. -/
def Counted (𝒜 : Adversary G α) (q c D : ℕ) : Prop :=
  𝒜.Calls (fun _ => true) q ∧ 𝒜.Calls (· matches .round ..) c ∧ 𝒜.Calls (fun
    | .round _ b => decide (D < ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length) | _ => false) 0
/-- A call hashes N + 2 inputs at most, and a round 200 (N + 2)^2, and 50 for each entry of its delivery. The names of
batches are among these inputs. -/
def rare (N q c D : ℕ) : ℝ := ((N + 2) * q + (200 * (N + 2) ^ 2 + 50 * D) * c + 5) ^ 2 / 2 ^ 384
variable (G) in
/-- Under each key that passes ML-KEM's check, at most a share δ of the coins gives a named ciphertext. -/
def Scattered (δ : ℝ) : Prop :=
  ∀ ek x, G.base.S.kemValid (ofBlock ek) → _root_.Seed.share (fun u => ((kem G).encaps ek u).1 = x) ≤ δ
/-- Two parts of one dealing need equal ciphertexts: a call reads the coins of one at most, a round those of N^2, and each
has N siblings at most. Parts of two dealings agree on 36 sent values, which name each dealer's blinding values one to
one: a call reads those of one dealing at most, a round those of N, and two dealings make N^2 pairs of parts at most. -/
def twins (N q c : ℕ) (δ : ℝ) : ℝ := (q + N ^ 2 * c) * N * δ + (q + N * c) ^ 2 * N ^ 2 / 3329 ^ 36
def Rare : Prop := ∀ (α : Type) st (G : Given st) δ, Ok G → Scattered G δ →
  ∀ (𝒜 : Adversary G α) q c D, Counted 𝒜 q c D → cPlay 𝒜 Met ≤ rare st.n.val q c D + twins st.n.val q c δ
/-- The code's members leave the machine's state only after a meeting or a forged post, and the chance of either is at most
Forge and the terms rare and twins. -/
def Seldom : Prop := ∀ (α : Type) st (G : Given st) δ, Ok G → Scattered G δ →
  ∀ (𝒜 : Adversary G α) q c D, Counted 𝒜 q c D →
    cPlay 𝒜 (fun _ _ W => W.ghost.met ∨ W.ghost.forged) ≤ forge 𝒜 + rare st.n.val q c D + twins st.n.val q c δ
/-- So, with this chance at most, some member of the code fails to hold the machine's state, or a party between batches
holds a carry that does not start the machine's next batch. The events of Bounds read the machine's state, of which
members and carries hold a part; the parties that a void batch names reach the code through replies, which
CodeIsMachine ties, with Seldom. -/
def OnCode : Prop := ∀ (α : Type) st (G : Given st) δ, Ok G → Scattered G δ →
  ∀ (𝒜 : Adversary G α) q c D, Counted 𝒜 q c D →
    cPlay 𝒜 (fun _ z W => ∃ j ∈ committee st \ G.first,
      let m := W.ghost.σ.mem j; let T := z.2.2.1; let Nm := z.2.2.2
      let d := down z.1.2.2.1 T Nm W.ghost.known m (W.ghost.trail j) j
      (∃ r ∈ W.code j, ¬ Holds (callsOf T Nm [] m z.1 (frameOf (host z.1).plan m).joins 0 (fun _ => none) (z.2.1 (j, false)) j)
        st (ground G) (proc G j) d (W.carry j) (W.ghost.trail j) r) ∨
      (W.code j = none ∧ ¬ (start st (W.carry j) = { d with found := none } ∧ Fits st (proc G j) (W.carry j)))) ≤
      forge 𝒜 + rare st.n.val q c D + twins st.n.val q c δ
/-- The wrapper's calls, and the reduction's. -/
def calls (N q c D : ℕ) : ℕ := q + 7 * (2 * D + 8 * (N + 2) ^ 2) * c
def Costs : Prop := ∀ (α : Type) st (G : Given st), SetupOk st →
  ∀ (𝒜 : Adversary G α) q c D, Counted 𝒜 q c D → (wrap 𝒜).Calls (fun _ => true) (calls st.n.val q c D) ∧
    (wrap 𝒜).Calls (· matches .act (.round ..)) c ∧ ∀ a, (toEuf a 𝒜).Calls (fun _ => true) (q + 1)

open _root_.Seed.Phase.Real in
/-- The bounds of Seed.Phase.Real.DClaim hold for the code's game, with Forge, rare and twins added: one use of a
batch and fair blame, no jammed replay, true squares and roots, and a view that the simulator gives beside values with
fresh signs. The wrapper asks for 14 N weights in a round at most. -/
def Bounds : Prop := ∀ st (G : Given st) γ δ (code : Code (frame G).toCore Dig), Ok G → Spread (kem G) γ →
  Scattered G δ →
  ∀ (α : Type) (𝒜 : Adversary G α) (q c D l : ℕ), Counted 𝒜 q c D →
    𝒜.Calls (· matches .game (.hashWeigh ..)) l →
      let N := st.n.val
      let Q := calls N q c D
      let ℬ := toObjects code (wrap 𝒜)
      let d := forge 𝒜 + rare N q c D + twins N q c δ
      let t := collide Dig N Q c + added (kem G) N Q c γ ℬ + d
      let s := Game.split N (sets st) (1 / 3329 ^ 36) (l + 14 * N * c) c
      cPlay 𝒜 (onGhost fun _ g σ => g.Disorder σ) ≤ t ∧
      cPlay 𝒜 (onGhost fun _ _ σ => σ.jammed) ≤
        (Q + (N + 1) * c) * (Q + (N + 1) ^ 2 * c) * (kem G).fails + collide Dig N Q c + d ∧
      cPlay 𝒜 (onGhost fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ) ≤ s + t ∧
      ∀ E : α → Prop, |cPlay 𝒜 (fun a _ _ => E a) - ideal (kem G) true ℬ E| ≤ t ∧
        |cPlay 𝒜 (fun a _ _ => E a) - ideal (kem G) false ℬ E| ≤ s + t

/-- The added terms mean something: at 128 parties, 2^64 calls, 2^40 rounds and 2^10 entries in a delivery, the two terms
on digests add up to less than 2^-227, and twins at δ = 2^-255 is below 2^-183. At 2^128 calls and 2^64 rounds these
figures are 2^-99 and 2^-119. The bound on a jam is larger. With FIPS 203's failure rate it is near 2^-46 at 2^64 calls
and 2^40 rounds, near 2^-7 at 2^64 rounds, and void from about 2^87 calls or 2^67 rounds (computed, with no clause
here). A jam makes the log late, which silences the events Misblamed, RanOut and Apart of the first bound. -/
def Small : Prop := (_root_.Seed.Phase.Real.collide Dig 128 (calls 128 (2 ^ 64) (2 ^ 40) (2 ^ 10)) (2 ^ 40) +
  rare 128 (2 ^ 64) (2 ^ 40) (2 ^ 10) ≤ 1 / 2 ^ 227 ∧ twins 128 (2 ^ 64) (2 ^ 40) (1 / 2 ^ 255) ≤ 1 / 2 ^ 183) ∧
  _root_.Seed.Phase.Real.collide Dig 128 (calls 128 (2 ^ 128) (2 ^ 64) (2 ^ 10)) (2 ^ 64) +
    rare 128 (2 ^ 128) (2 ^ 64) (2 ^ 10) ≤ 1 / 2 ^ 99 ∧ twins 128 (2 ^ 128) (2 ^ 64) (1 / 2 ^ 255) ≤ 1 / 2 ^ 119

/-- All claims on the phase's games. -/
def Claim : Prop := ExtExists ∧ FrameFits ∧ FrameCoded ∧ CodeIsMachine ∧ Carries ∧ Rare ∧ Seldom ∧ OnCode ∧ Costs ∧ Bounds ∧ Small

end Refine.Seed.BatchTop
