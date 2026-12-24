import Nilas.Statement.Game
/-! # Flurry's steps

One function for each step of a party after the set-up in the plain form (the verifier's are in Model/Verifier.lean), and parts of the gated form, with one
oracle for each label of the protocol's hash G that these functions call, oracles for pair keys and gates, and the oracle H of FIPS 204. A step that draws takes
its draws as arguments, and the game draws them fresh. A value that a step consumes is an argument, and the step gives
back what takes its place.

**Names.** A list is a committee of N parties with a threshold T, its hash h and the matrix seed and matrix. A key is made
by a set D of T or more parties (its makers), and signed by a set S of T or more of its makers. Each party holds a key of
32 bytes with each other party and one of its own (its pair keys). Byte forms of inputs to G are those of
specs/flurry.md. -/
noncomputable section
namespace Flurry.Model
open Common ShortLived Classical Finset Function
open Nilas (Committee Terms le formatted)

abbrev Tag := Fin 32 → Fin 256
abbrev Salt := Fin 32 → Fin 256
/-- 128 rotations; a set of k parties reads the first k. -/
abbrev Words := Fin 128 → ZMod 512
/-- What a party may still spend at each of the 128 roots, scaled by 2^32. -/
abbrev Budget := Fin 128 → ℕ

/-! ## Lists, sets and terms -/

/-- The fixed values of a list: the committee of identity keys, its hash, and the matrix seed with its matrix. -/
structure Group where (L : Committee Bytes) (h : Dig) (a : Rho × Mat)
/-- T or more parties of the list, in rising order. -/
def Quorum (L : Committee Bytes) (S : List ℕ) : Prop :=
  L.t ≤ S.length ∧ S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j ∧ j ≤ L.n
/-- The dates are in order and end with the list at the latest, and the note has at most 255 bytes. -/
def Fit (L : Committee Bytes) (τ : Terms) : Prop := τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ L.last ∧ τ.free.length ≤ 255
/-- The terms fix the gated form: their first free byte is 1. -/
def Gated (τ : Terms) : Bool := τ.free.head? = some 1
/-- The bytes of a set: its size, then its numbers. -/
def setBytes (S : List ℕ) : Bytes := le 1 S.length ++ S.map (Fin.ofNat 256)
/-- The public description of a key: makers, key id, public key and terms. -/
structure Head where (D : List ℕ) (kid : Dig) (pk : Bytes) (terms : Terms)
def Head.bytes (x : Head) : Bytes := setBytes x.D ++ List.ofFn x.kid ++ x.pk ++ x.terms.bytes
/-- What a maker vouches for: the list's hash, then the head. -/
def Head.statement (h : Dig) (x : Head) : Bytes := List.ofFn h ++ x.bytes
/-- The context of a vouch. -/
def vouchContext : Bytes := "flurry/vouch".toList.map fun ch => Fin.ofNat 256 ch.toNat

/-! ## The oracles -/

/-- The points of G, one family for each label that the model's steps call and for the labels of pair keys and gates (rho, kem-keys, list, pair-coin, store,
draw-share, draw-nonce and invite have none),
and H. A value of a vector mod q enters as its 23-bit bytes, and a pad
of b bits as its b-bit bytes. -/
inductive Point
  | h (x : Bytes)
  | share (h : Dig) (i : ℕ) (op : Seed)
  | deal (K : Tag) (h : Dig) (dealer receiver : ℕ) (d : Dig)
  | key (h : Dig) (D : List ℕ) (ds : List Dig) (salt : Salt) (terms : Terms)
  | turn (kid : Dig)
  | agree (K : Tag) (kid : Dig) (sender receiver : ℕ) (sum : Vec 6 Fq)
  | keep (K : Tag) (i : ℕ) (v : Bytes) (ds : List Dig) (F : Vec 5 Fq)
  | gift (K : Tag) (kid : Dig) (giver taker : ℕ) (nu : Dig) (amount : ℕ)
  | nonce (b : ℕ) (kid : Dig) (i : ℕ) (label : Bytes) (op : Seed)
  | spin (kid : Dig) (mu : Bytes) (S : List ℕ) (ds : List Dig) (salt : Salt)
  | bind (b : ℕ) (kid : Dig) (mu label : Bytes) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Pad b) (ct : Bytes)
  | mask (K : Tag) (kid bd : Dig) (lower higher : ℕ)
  | label (kid : Dig) (S : List ℕ) (lives : List Dig) (numbers : List ℕ)
  | cover (K : Tag) (label : Dig) (lower higher : ℕ)
  | content (b : ℕ) (kid : Dig) (mu label : Bytes) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Pad b)
  | gate (K : Tag) (content : Dig) (lower higher n : ℕ)
  | confirm (K : Tag) (content : Dig) (sender receiver : ℕ)
  | pairKey (secret : Tag) (h : Dig) (sender receiver : ℕ)
instance (b : ℕ) : NeZero (2 ^ b) := ⟨pow_ne_zero _ two_ne_zero⟩
abbrev Point.Ans : Point → Type
  | .h _ => Out | .share .. => Dig × Vec 6 Fq | .deal .. => Vec 5 Fq | .key .. => Dig | .turn _ => Words
  | .agree .. => Tag | .keep .. => Tag | .gift .. => Tag | .nonce b .. => Dig × Pad b | .spin .. => Words
  | .bind .. => Dig | .mask .. => Vec 5 Fq | .label .. => Dig | .cover .. => Vec 6 Fq | .content .. => Dig
  | .gate _ _ _ _ n => Fin (48 * n) → Fin 256 | .confirm .. => Tag | .pairKey .. => Tag
/-- A program on these oracles. -/
abbrev Code := Prog Point Point.Ans
def G (x : Point) : Code x.Ans := call x
def hashH (x : Bytes) : Code Out := call (Point.h x)

/-! ## Rows and the budget -/

/-- What depends on the number of makers of a key: the bits b of a nonce's commitment, the budget B (in whole units at
each root; each maker starts with 2^32 B over the makers less T plus one), the radius R of steering, and the weights of
the two parts of a nonce. -/
structure Row where (bits budget : ℕ) (R : ℤ) (y1 y2 : List ℕ)
/-- The rows of params.rs, by the most makers that each serves. -/
def rows : List (ℕ × Row) := [
  (3, ⟨11, 1441100, 50205, [1, 7, 49, 346, 2446, 0], [1, 7, 49, 346, 449, 0]⟩),
  (5, ⟨11, 849300, 50212, [1, 7, 49, 346, 2446, 0], [1, 7, 49, 346, 262, 0]⟩),
  (10, ⟨11, 403500, 50189, [1, 7, 49, 346, 2446, 0], [1, 7, 49, 297, 0, 0]⟩),
  (16, ⟨12, 265100, 50174, [1, 7, 49, 346, 2119, 0], [1, 7, 49, 239, 0, 0]⟩),
  (25, ⟨12, 164900, 50142, [1, 7, 49, 346, 1682, 0], [1, 7, 49, 186, 0, 0]⟩),
  (40, ⟨12, 99400, 50202, [1, 7, 49, 346, 1312, 0], [1, 7, 49, 141, 0, 0]⟩),
  (64, ⟨13, 64700, 50190, [1, 7, 49, 346, 1014, 0], [1, 7, 49, 110, 0, 0]⟩),
  (100, ⟨13, 39300, 50102, [1, 7, 49, 346, 783, 0], [1, 7, 49, 80, 0, 0]⟩),
  (128, ⟨13, 29700, 50083, [1, 7, 49, 346, 672, 0], [1, 7, 49, 65, 0, 0]⟩)]
/-- The entry of a key with d makers: the first row that serves d, and the last row above 128, with the most makers that
it serves. -/
def rowEntry (d : ℕ) : ℕ × Row := (rows.find? fun r => decide (d ≤ r.1)).getD (rows.getLast? |>.getD (0, ⟨0, 0, 0, [], []⟩))
/-- The row of a key with d makers. -/
def rowOf (d : ℕ) : Row := (rowEntry d).2
/-- The weights of the two parts of a piece of a key (deviations 90.5 and 40.5). -/
def pieceWeights : List ℕ × List ℕ := ([1, 7, 0, 0, 0, 0], [1, 3, 0, 0, 0, 0])
/-- No challenge is answered whose charge passes 640 · 2^32 at some root. -/
def peak : ℕ := 640 * 2 ^ 32
/-- The greatest value of a word of 64 bits. -/
def top : ℕ := 2 ^ 64 - 1
/-- x / y rounded up. -/
def part (x y : ℕ) : ℕ := (x + y - 1) / y
/-- h² for a set of this size under threshold t: h = size - t + 1 honest parties at least, taken as 1 below t and at most
128. -/
def square (t size : ℕ) : ℕ := (if size < t then 1 else min (size - t + 1) 128) ^ 2
/-- What each signer reserves for a session of this many signers. -/
def reserve (t size : ℕ) : ℕ := part peak (square t size)
/-- The budget of each maker of a key with t to 128 makers, and none otherwise. -/
def firstBudget (t makers B : ℕ) : Budget :=
  fun _ => if makers < t ∨ 128 < makers then 0 else B * 2 ^ 32 / (makers - t + 1)
/-- Adds the amount at each root, up to the greatest word. -/
def gain (x : Budget) (amount : ℕ) : Budget := fun j => min (x j + amount) top
/-- Takes the amount off at each root, if every root holds it. -/
def spend (x : Budget) (amount : ℕ) : Option Budget :=
  if ∀ j, amount ≤ x j then some fun j => x j - amount else none
/-- A challenge may be answered if its charge stays within the peak at every root. -/
def Low (c : Fin 256 → ℤ) : Prop := ∀ j, charge c j ≤ peak
/-- Takes back what the reserve held above the charge over h², rounded up, or the whole reserve if the challenge passes the peak. -/
def settle (x : Budget) (t size : ℕ) (c : Fin 256 → ℤ) : Budget :=
  fun j => min (x j + (reserve t size - if Low c then part (charge c j) (square t size) else 0)) top
/-- The sum of the amounts without the t - 1 largest, which corrupt givers may have made up. -/
def counted (t : ℕ) (amounts : List ℕ) : ℕ := ((amounts.mergeSort fun a b => b ≤ a).drop (t - 1)).sum
/-- Gifts lie below this amount. -/
def giftLimit : ℕ := 2 ^ 56
/-- The number in a gated label lies less than this far above the least one that is still free. -/
def stride : ℕ := 2 ^ 20

/-! ## Shamir sharing of the first part of the key -/

/-- Whether j is one of the free places of the dealer: the dealer and the next T - 2, counted round 1 to N. -/
def IsFree (L : Committee Bytes) (dealer j : ℕ) : Prop := (j + L.n - dealer) % L.n < L.t - 1
/-- The parties that are, or are not, free places of the dealer, in rising order. -/
def places (L : Committee Bytes) (dealer : ℕ) (free : Bool) : List ℕ :=
  (List.range' 1 L.n).filter fun j => decide (IsFree L dealer j) = free
/-- The Lagrange weight at x of the point at place k, among the points. -/
def lagrange (pts : List ℕ) (k x : ℕ) : Fq :=
  (∏ m ∈ (Finset.range pts.length).erase k, ((x : Fq) - pts.getD m 0)) *
    (∏ m ∈ (Finset.range pts.length).erase k, ((pts.getD k 0 : Fq) - pts.getD m 0))⁻¹
/-- The sum of the values, each turned by the rotation of its place. -/
def turned {S : Type} [CommRing S] {n : ℕ} (g : Words) (l : List (Vec n S)) : Vec n S :=
  (l.zipIdx.map fun x => rot (g (Fin.ofNat 128 x.2)) x.1).sum

/-! ## A party's states -/

/-- The matrix seed, the list (by its hash) and the party to which a state belongs. -/
abbrev Owner := Rho × Dig × ℕ
/-- A piece that is dealt, with its public part committed and not yet opened. -/
structure Offer where (owner : Owner) (op : Seed) (cm : Dig)
/-- What keeps the nonces of one state apart: the key's form, the count of its nonces, a public value that no other
state has (the digest of the own offer, or the invitation of an entered process) and, in the gated form, the least
number that a new label may carry. -/
structure Counters where (gated : Bool) (made : ℕ) (life : Dig) (next : ℕ)
/-- The counters of a new state of a key under the terms. -/
def Counters.fresh (τ : Terms) (life : Dig) : Counters := ⟨Gated τ, 0, life, 0⟩
/-- What a maker fixed when it opened: makers, their digests, key id, terms, the sum of the bodies and its counters. -/
structure Opened where
  (owner : Owner) (D : List ℕ) (ds : List Dig) (kid : Dig) (terms : Terms) (sum : Vec 6 Fq) (counters : Counters)
/-- A share of a key, with the budget that this process holds for it, its invitation if it entered, and its counters.
tr is H(pk) cut to 64 bytes. -/
structure Key where
  (owner : Owner) (D : List ℕ) (kid : Dig) (tr : Bytes) (F : Vec 5 Fq) (budget : Budget) (invitation : Option Dig)
  (counters : Counters)
/-- A committed nonce: its party, its key, the life of the state that made it, the first part y, its opening and digest. -/
structure Nonce where (party : ℕ) (kid : Dig) (life : Dig) (y : Vec 5 ℤ) (op : Seed) (cm : Dig)
/-- A request to reveal: signers, their digests, a salt, and the sum of their commitments at b bits. -/
structure Request (b : ℕ) where (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Pad b)
/-- A nonce bound to one session of its key. -/
structure Bound (b : ℕ) where (life : Dig) (y : Vec 5 ℤ) (place : ℕ) (kid : Dig) (mu label : Bytes) (req : Request b)

/-- Why a step refused its input. -/
inductive Abort
  | malformed | set | terms | identity | pairing | ownCommitment | opening | agreement | vouch | share | key | budget
  | invitation | label | form
  deriving DecidableEq

section Steps
variable (g : Group) (K : ℕ → Tag) (i : ℕ)

/-- The owner of the party's states. -/
def me : Owner := (g.a.1, g.h, i)

/-- The padded points of dealer i for the piece with digest d and first part s₁: for each party r that is no free
place, in rising order, f(r) - u_r, where f has degree below T, f(0) = s₁ and f(p) = u_p at the free places p, and
u_p = G(deal; K_ip, h, i, p, d). -/
def dealPoints (d : Dig) (s1 : Vec 5 ℤ) : Code (List (Vec 5 Fq)) := do
  let free := places g.L i true
  let u ← free.mapM fun p => G (.deal (K p) g.h i p d)
  let known : List (Vec 5 Fq) := modq s1 :: u
  let pts := 0 :: free
  (places g.L i false).mapM fun r => do
    let ur ← G (.deal (K r) g.h i r d)
    pure (((List.range pts.length).map fun k => lagrange pts k r • known.getD k 0).sum - ur)

/-- **Offer.** Commit to the image of a drawn piece under the list's hash and the party, and deal its first part. The
reply is the digest, the body and the padded points by rising receiver. -/
def offer (s : Pair) (op : Seed) : Code (Offer × Dig × Vec 6 Fq × List (Vec 5 Fq)) := do
  let x ← G (.share g.h i op)
  let sent ← dealPoints g K i x.1 s.1
  pure (⟨me g i, op, x.1⟩, x.1, image g.a.2 s + x.2, sent)

/-- **Open.** The offer must be the party's, the request well formed (none if not), the party a maker of T or more
rising makers, which must be those that the application approved, its own digest at its place, and the terms (the
application's approval) must fit, and the request must end with the hash of the list and the terms. It shows its opening
and tags the key and the sum for each other maker. -/
def «open» (o : Offer) (req : Option (List ℕ × List Dig × Salt × Vec 6 Fq × Bytes)) (approved : List ℕ) (τ : Terms) :
    Code (Except Abort (Opened × Seed × List Tag)) :=
  if o.owner ≠ me g i then pure (.error .key)
  else match req with
  | none => pure (.error .malformed)
  | some (D, ds, salt, sum, tail) =>
  if ¬ (i ∈ D ∧ Quorum g.L D ∧ D = approved) then pure (.error .set)
  else if ds[D.idxOf i]? ≠ some o.cm then pure (.error .ownCommitment)
  else if ¬ (Fit g.L τ ∧ tail = List.ofFn g.h ++ τ.bytes) then pure (.error .terms)
  else do
    let kid ← G (.key g.h D ds salt τ)
    let tags ← (D.filter (· ≠ i)).mapM fun j => G (.agree (K j) kid i j sum)
    pure (.ok (⟨o.owner, D, ds, kid, τ, sum, .fresh τ o.cm⟩, o.op, tags))

/-- The share of party i from the sum of padded points that reached it: F = e + ∑ X^(r_j) u_ji. -/
def receive (D : List ℕ) (ds : List Dig) (r : Words) (e : Vec 5 Fq) : Code (Vec 5 Fq) := do
  let u ← (D.zip ds).mapM fun x => G (.deal (K x.1) g.h x.1 i x.2)
  pure (e + turned r u)

/-- The key that the openings give: each opening must give the digest of its maker, and then
t = sum - ∑ X^(r_j) pad_j, whose public key is encoded. None if an opening fails. -/
def pkOf (D : List ℕ) (ds : List Dig) (ops : List Seed) (r : Words) (sum : Vec 6 Fq) : Code (Option Bytes) := do
  let got ← (D.zip ops).mapM fun x => G (.share g.h x.1 x.2)
  pure (if got.map (·.1) ≠ ds then none else some (PK.of g.a (sum - turned r (got.map (·.2)))).encode)

/-- The tags that the other makers send to party i on the key and the sum, in the order of the makers. -/
def agreeTags (kid : Dig) (D : List ℕ) (sum : Vec 6 Fq) : Code (List Tag) :=
  (D.filter (· ≠ i)).mapM fun j => G (.agree (K j) kid j i sum)

/-- **Finish.** The opened offer must be the party's and the request well formed (none if not). Test all openings and
then the tags of the other makers, vouch for the head with the identity key (sign gives none if it fails), form the
share, and tag it under the own pair key. The key keeps the opened offer's counters. -/
def finish (sign : Bytes → Code (Option Bytes)) (o : Opened) (req : Option (List Seed × List Tag × Vec 5 Fq)) :
    Code (Except Abort (Key × Bytes × Tag)) :=
  if o.owner ≠ me g i then pure (.error .key) else
  match req with
  | none => pure (.error .malformed)
  | some (ops, tags, e) => do
  let r ← G (.turn o.kid)
  match ← pkOf g o.D o.ds ops r o.sum with
  | none => pure (.error .opening)
  | some pk => do
  if tags ≠ (← agreeTags K i o.kid o.D o.sum) then pure (.error .agreement) else do
  let head : Head := ⟨o.D, o.kid, pk, o.terms⟩
  let v := head.statement g.h
  match ← sign (formatted vouchContext v) with
  | none => pure (.error .identity)
  | some σ => do
    let F ← receive g K i o.D o.ds r e
    let tag ← G (.keep (K i) i v o.ds F)
    let tr := take 64 (← hashH head.pk)
    pure (.ok (⟨o.owner, o.D, o.kid, tr, F, firstBudget g.L.t o.D.length (rowOf o.D.length).budget, none, o.counters⟩,
      σ, tag))

/-- **Enter.** A new process of a maker forms its share again from the head, the digests and its padded sum (none if a
value is q or more), and tests its own tag. Its budget is empty, and its reply is its invitation nu, drawn, which is
also the life of the new key. -/
def enter (head : Head) (ds : List Dig) (e : Option (Vec 5 Fq)) (tag : Tag) (τ : Terms) (nu : Dig) :
    Code (Except Abort (Key × Dig)) :=
  if i ∉ head.D then pure (.error .set)
  else if head.terms ≠ τ then pure (.error .terms)
  else match e with
  | none => pure (.error .malformed)
  | some e => do
    let r ← G (.turn head.kid)
    let F ← receive g K i head.D ds r e
    if (← G (.keep (K i) i (head.statement g.h) ds F)) ≠ tag then pure (.error .share) else do
    let tr := take 64 (← hashH head.pk)
    pure (.ok (⟨me g i, head.D, head.kid, tr, F, 0, some nu, .fresh τ nu⟩, nu))

/-- **Give.** The key must be the party's, the request (taker, invitation, amount) well formed and the approved amount
below 2^56; the request's taker and amount must be the approved ones; the taker a maker; and the budget must hold the
amount, which it pays. The key is unchanged on a refusal. -/
def give (k : Key) (req : Option (ℕ × Dig × ℕ)) (taker amount : ℕ) : Code (Except Abort Tag × Key) :=
  if k.owner ≠ me g i then pure (.error .key, k)
  else match req with
  | none => pure (.error .malformed, k)
  | some (t', nu, a') =>
  if giftLimit ≤ amount then pure (.error .malformed, k)
  else if t' ≠ taker ∨ a' ≠ amount then pure (.error .terms, k)
  else if taker ∉ k.D then pure (.error .set, k)
  else match spend k.budget amount with
  | none => pure (.error .budget, k)
  | some b => do pure (.ok (← G (.gift (K taker) k.kid i taker nu amount)), { k with budget := b })

/-- The givers rise, are makers, and each amount lies below 2^56. -/
def GiversFit (D : List ℕ) (entries : List (ℕ × ℕ × Tag)) : Prop :=
  (entries.map (·.1)).Pairwise (· < ·) ∧ ∀ x ∈ entries, 1 ≤ x.1 ∧ x.1 ∈ D ∧ x.2.1 < giftLimit

/-- **Take.** Spend the invitation on all gifts at once: a gift whose tag is false counts 0, the own party's gift counts
whole, and the T - 1 largest of the others are dropped. -/
def takeGifts (k : Key) (req : Option (List (ℕ × ℕ × Tag))) : Code (Except Abort Unit × Key) :=
  if k.owner ≠ me g i then pure (.error .key, k)
  else match req with
  | none => pure (.error .malformed, k)
  | some entries =>
  if ¬ GiversFit k.D entries then pure (.error .malformed, k)
  else match k.invitation with
  | none => pure (.error .invitation, k)
  | some nu => do
    let amounts ← entries.mapM fun x => do
      pure (if (← G (.gift (K x.1) k.kid x.1 i nu x.2.1)) = x.2.2 then x.2.1 else 0)
    let own := ((entries.zip amounts).filter (·.1.1 = i)).map (·.2) |>.sum
    let others := ((entries.zip amounts).filter (·.1.1 ≠ i)).map (·.2)
    pure (.ok (), { k with invitation := none, budget := gain k.budget (own + counted g.L.t others) })

/-- The count of the next nonce of a state, if the state has this form; the count grows by one, modulo 2^64. -/
def Counters.step (c : Counters) (gated : Bool) : Except Abort (ℕ × Counters) :=
  if c.gated ≠ gated then .error .form else .ok (c.made, { c with made := (c.made + 1) % 2 ^ 64 })

/-- A nonce (y, y') drawn under a key with d makers, whose image plus the cover (zero but in the gated form) is committed
under the key id and the label (empty but in the gated form), rounded to the row's b bits a coefficient. -/
def nonce (kid : Dig) (d : ℕ) (life : Dig) (label : Bytes) (cover : Vec 6 Fq) (y : Pair) (op : Seed) :
    Code (Nonce × Dig × Pad (rowOf d).bits) := do
  let x ← G (.nonce (rowOf d).bits kid i label op)
  pure (⟨i, kid, life, y.1, op, x.1⟩, x.1, x.2 + enc (rowOf d).bits (image g.a.2 y + cover))

/-- **Commit.** The key must be the party's and of the plain form; the nonce of the current count is drawn and
committed, and the count grows by one. In specs/flurry.md the draw reads the count from before the step. -/
def commit (k : Key) (y : Pair) (op : Seed) : Code (Except Abort (Nonce × Dig × Pad (rowOf k.D.length).bits) × Key) :=
  if k.owner ≠ me g i then pure (.error .key, k)
  else match k.counters.step false with
  | .error a => pure (.error a, k)
  | .ok (_, c) => do pure (.ok (← nonce g i k.kid k.D.length k.counters.life [] 0 y op), { k with counters := c })

/-- **Commit early**, before the key is finished, so that Finish and the first Reveal can travel together. -/
def commitEarly (o : Opened) (y : Pair) (op : Seed) :
    Code (Except Abort (Nonce × Dig × Pad (rowOf o.D.length).bits) × Opened) :=
  if o.owner ≠ me g i then pure (.error .key, o)
  else match o.counters.step false with
  | .error a => pure (.error a, o)
  | .ok (_, c) => do pure (.ok (← nonce g i o.kid o.D.length o.counters.life [] 0 y op), { o with counters := c })

/-- μ = H(tr ‖ 0 ‖ |ctx| ‖ ctx ‖ M), cut to 64 bytes. -/
def muOf (tr ctx M : Bytes) : Code Bytes := do pure (take 64 (← hashH (tr ++ formatted ctx M)))

/-- Bind a nonce to a session under the label (empty but in the gated form). The nonce does not come back. The key
must be the party's, the nonce the party's, of this key and of this state's life, the context at most 255 bytes long,
the request well formed (none if not), its signers T or more rising makers that hold the party, its own digest at its
place, and the budget must cover the reserve, which it pays. -/
def bindNonce (k : Key) (n : Nonce) (label : Bytes) (req : Option (Request (rowOf k.D.length).bits)) (ctx M : Bytes) :
    Code (Except Abort (Bound (rowOf k.D.length).bits × Seed) × Key) :=
  if k.owner ≠ me g i then pure (.error .key, k)
  else if n.party ≠ i ∨ n.kid ≠ k.kid ∨ n.life ≠ k.counters.life then pure (.error .key, k)
  else if 255 < ctx.length then pure (.error .malformed, k)
  else do
    let mu ← muOf k.tr ctx M
    match req with
    | none => pure (.error .malformed, k)
    | some q =>
      if ¬ (Quorum g.L q.S ∧ ∀ j ∈ q.S, j ∈ k.D) then pure (.error .set, k)
      else if i ∉ q.S then pure (.error .set, k)
      else if q.ds[q.S.idxOf i]? ≠ some n.cm then pure (.error .ownCommitment, k)
      else match spend k.budget (reserve g.L.t q.S.length) with
      | none => pure (.error .budget, k)
      | some b => pure (.ok (⟨n.life, n.y, q.S.idxOf i, k.kid, mu, label, q⟩, n.op), { k with budget := b })

/-- **Reveal.** Bind the nonce with the empty label, and show its opening. The context and message are the
application's approval. -/
def reveal (k : Key) (n : Nonce) (req : Option (Request (rowOf k.D.length).bits)) (ctx M : Bytes) :
    Code (Except Abort (Bound (rowOf k.D.length).bits × Seed) × Key) :=
  bindNonce g i k n [] req ctx M

/-- What the openings of a session give: the rotations of the nonces (none in the gated form, whose label is not empty),
the sum W of the commitments without their pads, c~, the challenge and the digest that masks read. None if an opening
does not give its digest. -/
def openSession {b : ℕ} (R : ℤ) (kid : Dig) (mu label : Bytes) (q : Request b) (ops : List Seed) :
    Code (Option (Words × Vec 6 Fq × Bytes × (Fin 256 → ℤ) × Dig)) := do
  let sp ← if label = [] then G (.spin kid mu q.S q.ds q.salt) else pure 0
  let got ← (q.S.zip ops).mapM fun x => G (.nonce b kid x.1 label x.2)
  if got.map (·.1) ≠ q.ds then pure none else do
  let W := dec (q.sum - turned sp (got.map (·.2)))
  let (ct, c) ← challengeOf hashH mu (steered R g.a.2 W)
  let bd ← G (.bind b kid mu label q.S q.ds q.salt q.sum ct)
  pure (some (sp, W, ct, c, bd))

/-- The masks of signer i: plus the mask shared with each signer above, minus that with each signer below. -/
def masks (kid bd : Dig) (S : List ℕ) : Code (Vec 5 Fq) := do
  let m ← (S.filter (· ≠ i)).mapM fun j => do
    let x ← G (.mask (K j) kid bd (min i j) (max i j))
    pure (if i < j then x else -x)
  pure m.sum

/-- **Answer.** The bound nonce does not come back. The key must be the party's, and the bound nonce the party's,
of this key and of this state's life; the openings well formed (none if not) must give their digests. The reserve is
settled: the charge of the challenge over h², rounded up, is paid, or, if the whole charge passes the peak at some root, the whole reserve comes back and
the step refuses. The reply is z = X^(g_i) y + λ_(i,S)(0) c F + the masks. -/
def answer (k : Key) (bd : Bound (rowOf k.D.length).bits) (ops : Option (List Seed)) : Code (Except Abort (Vec 5 Fq) × Key) :=
  if k.owner ≠ me g i then pure (.error .key, k)
  else if bd.req.S.getD bd.place 0 ≠ i ∨ bd.kid ≠ k.kid ∨ bd.life ≠ k.counters.life then pure (.error .key, k)
  else match ops with
  | none => pure (.error .malformed, k)
  | some ops => do
    match ← openSession g (rowOf k.D.length).R bd.kid bd.mu bd.label bd.req ops with
    | none => pure (.error .opening, k)
    | some (sp, _, _, c, bound) =>
      let k' := { k with budget := settle k.budget g.L.t bd.req.S.length c }
      if ¬ Low c then pure (.error .budget, k') else do
      let m ← masks K i k.kid bound bd.req.S
      let w := lagrange bd.req.S bd.place 0
      pure (.ok (rot (sp (Fin.ofNat 128 bd.place)) (modq bd.y) + w • scale c k.F + m), k')

/-! ## Parts of the gated form: covers, the gated commit and Confirm -/

/-- A committed nonce of the gated form, made for one set of signers. -/
structure GatedNonce where (n : Nonce) (label : Dig) (S : List ℕ)
/-- A bound nonce of the gated form, with its owner and opening. -/
structure GatedBound (b : ℕ) where (owner : Owner) (bd : Bound b) (op : Seed)

/-- The covers of signer i on the label: plus the cover shared with each signer above, minus that with each signer
below. -/
def covers (label : Dig) (S : List ℕ) : Code (Vec 6 Fq) := do
  let m ← (S.filter (· ≠ i)).mapM fun j => do
    let x ← G (.cover (K j) label (min i j) (max i j))
    pure (if i < j then x else -x)
  pure m.sum

/-- The gated commit of a state with key id kid, makers D and counters c: the request (none if malformed) names T or
more rising makers that hold the party, the public values of their states and a number for each; the party's own value
must be this state's life, and its own number must lie from the least free number up to less than 2^20 above it, below
2^64 - 1.
The key must be of the gated form. The nonce's image is covered under masks that cancel in the sum, and committed
under the label. -/
def covered (kid : Dig) (D : List ℕ) (c : Counters) (req : Option (List ℕ × List Dig × List ℕ)) (y : Pair) (op : Seed) :
    Code (Except Abort (GatedNonce × Dig × Pad (rowOf D.length).bits) × Counters) :=
  match req with
  | none => pure (.error .malformed, c)
  | some (S, vs, ns) =>
    if ¬ (i ∈ S ∧ Quorum g.L S ∧ ∀ j ∈ S, j ∈ D) then pure (.error .set, c)
    else let number := ns.getD (S.idxOf i) 0
    if ¬ (vs[S.idxOf i]? = some c.life ∧ c.next ≤ number ∧ number - c.next < stride ∧ number ≠ 2 ^ 64 - 1) then
      pure (.error .label, c)
    else match c.step true with
    | .error a => pure (.error a, c)
    | .ok (_, c') => do
      let label ← G (.label kid S vs ns)
      let cv ← covers K i label S
      let x ← nonce g i kid D.length c.life (List.ofFn label) cv y op
      pure (.ok (⟨x.1, label, S⟩, x.2.1, x.2.2), { c' with next := number + 1 })

/-- The digest of a session's content: key, μ, label and request. -/
def contentOf {b : ℕ} (bd : Bound b) : Code Dig :=
  G (.content b bd.kid bd.mu bd.label bd.req.S bd.req.ds bd.req.salt bd.req.sum)

/-- The tags on the content between signer i and each other signer, in the order of the signers: sent by i, or due to i. -/
def confirmations {b : ℕ} (bd : Bound b) (sent : Bool) : Code (List Tag) := do
  let c ← contentOf bd
  (bd.req.S.filter (· ≠ i)).mapM fun j => G (.confirm (K j) c (if sent then i else j) (if sent then j else i))

/-- **Confirm.** The bound nonce must be the party's; the reply tells each other signer which request this one holds. -/
def confirm {b : ℕ} (gb : GatedBound b) : Code (Except Abort (List Tag)) :=
  if gb.owner ≠ me g i then pure (.error .key) else do pure (.ok (← confirmations K i gb.bd true))

end Steps
end Flurry.Model
