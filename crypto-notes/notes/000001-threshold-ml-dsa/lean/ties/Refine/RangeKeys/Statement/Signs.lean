import Refine.RangeKeys.Statement.Bodies
import Refine.Nilas.Statement.Signs
import RangeKeys.Statement.Progress
import Fips204.Witness.Vectors
/-!
# An honest run of the translated calls signs

The parties of a set S and the coordinator are the crate's own functions, and each call takes the bytes that the calls
before it returned. In the last two rounds the caller puts the index and a flag in front, as the crate asks. The other parties
are silent. The run goes from Hello through the nine rounds of key generation to a card, then through any calls of the
signers, and then through the three rounds of signing at an unused index to Combine. All parties of S reply in each round,
no other call falls between these three rounds, and parcels pass through the coordinator. False messages in key generation or
at this index are not covered. No claim gives the rate at which an attempt is quiet, which is computed outside Lean. No claim
chains two signings, and each witness signs once, at index 0.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Classical
open Refine.Nilas (One terms setNo label RealH FullBall)

abbrev Text := alloc.vec.Vec U8
/-- The parties that take part, their identities and lasting secrets, the fresh seeds and coins of each party by round (party 0
is the coordinator), the shape, the terms, the salt, the index, the context, the message, and the state of each signer when the
index is requested, from its state after Vouch. The coordinator bars no dealer. -/
structure Inputs where
  (S : List ℕ) (id : ℕ → nilas.certificate.Identity) (lasting : ℕ → A32) (seed : ℕ → ℕ → A64) (rnd : ℕ → ℕ → A32)
  (sh : shape.Shape) (τ : nilas.certificate.Terms) (salt : A32) (v : Usize) (ctx M : Slice U8)
  (later : ℕ → signer.Signer → signer.Signer)
/-- What a run leaves: the coordinator's key and attempt, the card as the verifier reads it, the signers before Answer with their
answers, the sums of the short vectors in the key lots and in the lots of the nonce, with the sum of the rounded images, and the
parties that the plan named. -/
structure Ended (g : Group) where
  (key : coordinator.Key) (attempt : coordinator.Attempt) (carded : card.Carded) (held : ℕ → signer.Signer) (z : ℕ → Text)
  (s y : Pair) (w : Pad g.b) (named : Text)

section
variable (O : Oracles) (g : Group) [Ext] (grp : shape.Group) (u : Inputs)
/-- The call returns a value that meets k. -/
def Val {α : Type} (r : Result α) (k : α → Prop) : Prop := ∃ x, r = ok x ∧ k x
/-- The call of each party of S returns Ok, and the values meet k. -/
def All {α : Type} (r : ℕ → Result (core.result.Result α range_keys.Abort)) (k : (ℕ → α) → Prop) : Prop :=
  ∃ x, (∀ l ∈ u.S, r l = ok (.Ok (x l))) ∧ k x
/-- The same for the calls of a signer. -/
def Each (r : ℕ → Result (core.result.Result Text range_keys.Abort × signer.Signer))
    (k : (ℕ → Text) → (ℕ → signer.Signer) → Prop) : Prop := ∃ x y, (∀ l ∈ u.S, r l = ok (.Ok (x l), y l)) ∧ k x y
/-- Requests that begin with the index and go on with the bytes rest. -/
def Indexed (rest : ℕ → Bytes) (k : (ℕ → Slice U8) → Prop) : Prop :=
  ∃ q, (∀ l ∈ u.S, bytes (q l).val = le 4 u.v.val ++ rest l) ∧ k q
/-- One string for each party, empty for those outside T. -/
def among (T : List ℕ) (x : ℕ → Text) : alloc.vec.Vec Text :=
  .from ((List.range' 1 grp.n.val).map fun l => if l ∈ T then x l else alloc.vec.Vec.new U8) (by simp; scalar_tac)
/-- The replies of the parties of S. -/
def replies {α : Type} (x : ℕ → α × Text) : Strings := (among grp u.S fun l => (x l).2).deref
/-- The request to party l. -/
def sentTo (qs : alloc.vec.Vec Text) (l : ℕ) : Slice U8 := qs.val[l - 1]!.deref

/-- One call of a signer, on any bytes, takes x to y. -/
def Serves (x y : signer.Signer) : Prop := ∃ (q ctx M : Slice U8) (v : Usize) (r : core.result.Result Text range_keys.Abort),
  M.val.length < 2 ^ 61 ∧ (x.echo grp q v ctx M = ok (r, y) ∨ x.open grp q = ok (r, y) ∨ x.answer grp q = ok (r, y) ∨ x.forget v = ok y)
/-- Any calls take x to y, which has not used the index, and whose ledger has room for it beside the lower indexes that are not
charged. -/
def Ready (x y : signer.Signer) : Prop := Relation.ReflTransGen (Serves grp) x y ∧ let z := signerOf y
  z.nonces[u.v.val]!.stage = .Fresh ∧ ∀ j, z.ledger j + 2402 * 2 ^ 32 * (z.unknown u.v.val + 1) ≤ g.row.budget.val * 2 ^ 32

/-- The run. Given joins a condition to the rest of the run. The specification's steps do not refuse as Identity, which for a
listed identity, and states as Refines gives them, says that KeyGen and Sign end within their bounds. ML-KEM's Decaps gives each receiver the secret of its
dealer. The signers are ready. -/
def Played (given : Prop → Prop → Prop) (last : Ended g → Prop) : Prop :=
  let signed {α β : Type} (s : ℕ → Except range_keys.Abort β) (r : ℕ → Result (core.result.Result α range_keys.Abort))
    (k : (ℕ → α) → Prop) := given (∀ l ∈ u.S, s l ≠ .error .Identity) (All u r k)
  let seed l k := bytes (u.seed l k).val; let rnd l k := bytes (u.rnd l k).val; let lasting l := bytes (u.lasting l).val
  signed (fun l => hello O g l (seed l 1) (lasting l))
    (fun l => keygen.hello grp ⟨BitVec.ofNat _ l⟩ (u.seed l 1) (u.lasting l)) fun x₁ =>
  Val (coordinator.lives grp (replies grp u x₁)) fun ls =>
  signed (fun l => (greetedOf (x₁ l).1).join O g (identityOf (u.id l)) (shapeOf u.sh) (terms u.τ) (bytes ls.val) (seed l 2)
    (lasting l) (rnd l 2)) (fun l => (x₁ l).1.join grp (u.id l) u.sh u.τ ls.deref (u.seed l 2) (u.lasting l) (u.rnd l 2)) fun x₂ =>
  One (coordinator.Opened.new grp u.sh u.τ ls.deref (replies grp u x₂)) fun c₂ =>
  signed (fun l => (joinedOf (x₂ l).1).deal O g (bytes (sentTo c₂.2 l).val) (seed l 3) (lasting l) (rnd l 3))
    (fun l => (x₂ l).1.deal grp (sentTo c₂.2 l) (u.seed l 3) (u.lasting l) (u.rnd l 3)) fun x₃ =>
  let dealt i := Bridge.dealingOf O g (joinedOf (x₂ i).1) (bytes (sentTo c₂.2 i).val) (seed i 3) (lasting i)
  given (∀ i ∈ u.S, ∀ l ∈ u.S, l ≠ i → ∀ d ∈ dealt i,
    O.decaps (joinedOf (x₂ l).1).seeds[i - 1]! d.keys[l - 1]!.1 = d.keys[l - 1]!.2) <|
  One (c₂.1.check grp (among grp u.S fun l => (x₃ l).2)) fun c₃ =>
  All u (fun l => (x₃ l).1.check grp (sentTo c₃.2 l)) fun x₄ =>
  One (c₃.1.count grp (replies grp u x₄) (alloc.vec.Vec.new U8).deref u.salt) fun c₄ =>
  All u (fun l => (x₄ l).1.echo grp c₄.2.deref) fun x₅ =>
  Val (coordinator.relay grp (replies grp u x₅)) fun t₅ =>
  All u (fun l => (x₅ l).1.spares grp (sentTo t₅ l)) fun x₆ =>
  One (c₄.1.plan grp (replies grp u x₆) (u.seed 0 6)) fun c₆ =>
  All u (fun l => keygen.Spared.echo (x₆ l).1 grp c₆.2.deref) fun x₇ =>
  Val (coordinator.relay grp (replies grp u x₇)) fun t₇ =>
  All u (fun l => (x₇ l).1.open grp (sentTo t₇ l)) fun x₈ =>
  One (c₆.1.open grp (replies grp u x₈) (u.seed 0 8)) fun k =>
  signed (fun l => (openedOf (x₈ l).1).vouch O g (identityOf (u.id l)) (bytes k.2.val) (rnd l 9))
    (fun l => (x₈ l).1.vouch grp (u.id l) k.2.deref (u.rnd l 9)) fun x₉ =>
  One (k.1.card grp (replies grp u x₉)) fun c => One (card.check grp c.deref) fun carded =>
  given (∀ l ∈ u.S, Ready g grp u (x₉ l).1 (u.later l (x₉ l).1)) <|
  One (k.1.request grp u.v u.ctx u.M) fun a =>
  Each u (fun l => (u.later l (x₉ l).1).echo grp a.2.deref u.v u.ctx u.M) fun e y₁ =>
  Val (coordinator.relay grp (among grp u.S e).deref) fun t =>
  Indexed u (fun l => bytes (sentTo t l).val) fun q => Each u (fun l => (y₁ l).open grp (q l)) fun o y₂ =>
  Val (k.1.open grp a.1 (among grp u.S o).deref (u.seed 0 11)) fun b => ∃ ops, b.1 = .Ok ops ∧
  Indexed u (fun _ => 1 :: bytes ops.val) fun q => Each u (fun l => (y₂ l).answer grp (q l)) fun z _ =>
  let short (e : ℕ × ℕ) : Pair := (((dealt e.1).bind (·.lots[e.2]?)).map (·.x)).getD 0
  let keys := (planOf c₆.1.plan).makers.map fun i => short (i, (sort O g (shapeOf u.sh) (bytes c₄.1.deal.val) i).key)
  let nonce := ((keyOf k.1).layout.lots g u.v.val).map short
  last ⟨k.1, b.2, carded, y₂, z, keys.sum, nonce.sum, (nonce.map fun y => ShortLived.enc g.b (image g.a.2 y)).sum, c₆.1.named⟩

variable {g} (e : Ended g)
/-- The card shows the terms, and the key of the summed key lots. Count, plan and the two calls of open have named nobody. -/
def Ended.Certified : Prop := bytes e.carded.pk.val = (PK.of g.a (image g.a.2 e.s)).encode ∧ terms e.carded.terms = terms u.τ ∧
  ∀ v ∈ [e.key.counted.named, e.named, e.key.named, e.attempt.named], v.val = []
/-- The three conditions of RangeKeys.Progress.Signs hold, and 256 bytes of H(c~) fill the challenge. -/
def Ended.Quiet : Prop :=
  let A := g.a.2; let R : ℤ := g.row.radius.val; let W := ShortLived.dec e.w
  let c := challenge O g (take 64 (O.h (take 64 (O.h (bytes e.carded.pk.val)) ++
    Nilas.formatted (bytes u.ctx.val) (bytes u.M.val)))) e.w
  let z := modq (e.y.1 + scale c.2 e.s.1) + modq (Nilas.unit (ShortLived.pick R A W))
  size (centred (_root_.RangeKeys.Progress.noise A c.2 e.s e.y W)) < 261888 ∧ size (centred z) < 524288 - 196 ∧
    weight (Nilas.hintsFor (A.app z - scale c.2 (scaleUp (high (image A e.s)))) (ShortLived.steered R A W)) ≤ 55 ∧ FullBall c.1
/-- Combine on the answers z of the parties T. -/
def Ended.combine (T : List ℕ) (z : ℕ → Text) := e.key.combine grp e.attempt (among grp T z).deref (u.seed 0 12)
/-- On the answers of any f + 1 or more parties, Combine names nobody and gives a signature, which FIPS 204's Verify takes under
the card's key, and the crate's verifier at each time inside the terms. -/
def Ended.Signs : Prop := ∀ T : List ℕ, T.Sublist u.S → g.f + 1 ≤ T.length → ∃ σ,
  e.combine grp u T e.z = ok (.Ok (.Signed σ (alloc.vec.Vec.new U8))) ∧
  Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used (bytes e.carded.pk.val) (bytes u.M.val) (bytes σ.val)
    (bytes u.ctx.val) = some (some true) ∧
  ∀ now : U64, u.τ.not_before.val ≤ now.val → now.val ≤ u.τ.not_after.val → e.carded.verify now u.ctx u.M σ.deref = ok true
end

/-- H is SHAKE256, and ExpandA ends on the group's seed within the crate's bound and gives the matrix. The other calls have the standards' lengths, ML-KEM takes the keys that
it makes (none is blank), and Verify takes each signature under a one-time key and refuses an empty signature. -/
structure Standard (O : Oracles) (g : Group) : Prop where
  (h : RealH O.toOracles) (lengths : Code.Lengths O)
  a : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn g.a.1), g.a.2 = Fips204.toMat A
  kem : ∀ s r, O.kemValid (O.kemKey s) = true ∧ (O.encaps (O.kemKey s) r).isSome
  once : ∀ s, ∀ k ∈ O.keygen 87 s, ∀ m r, ∀ σ ∈ O.sign 87 k.2 m r, O.verify 87 k.1 m σ = true
  empty : ∀ k m, O.verify g.set k m [] = false
/-- N - f parties or more take part with their listed identities, whose signatures verify. The shape and the terms fit, and the
index has a nonce. -/
structure Honest (O : Oracles) (g : Group) (u : Inputs) : Prop where
  (rising : g.Rising u.S) (quorum : g.quorum ≤ u.S.length) (shape : (shapeOf u.sh).Fits g) (allows : g.Allows (terms u.τ))
  ids : ∀ l ∈ u.S, setNo (u.id l).set = g.set ∧ bytes (u.id l).public.val = g.key l ∧ Refine.Nilas.Sound O.toOracles (u.id l)
  (index : u.v.val < (shapeOf u.sh).usable g u.S.length)
  (ctx : u.ctx.val.length ≤ 255) (M : u.M.val.length < 2 ^ 61)

/-- **An honest run signs.** For each group, on all seeds and for each hash G, under the conditions of the run no call refuses, the
card passes, and a quiet attempt gives a signature that Verify takes. -/
def HonestSigns : Prop := ∀ X O grp g u, Under X O grp g → Standard O g → Honest O g u →
  @Played O g X grp u (· → ·) fun e => e.Certified u ∧ (e.Quiet O u → @Ended.Signs g X grp u e)
/-- **The crate's own bodies meet these premises**, with any ML-KEM that returns, keeps its lengths and takes the keys that it makes, in each group
on whose seed ExpandA ends. The identities that the crate makes from seeds are sound. The premise on cSHAKE256 is that of Joins. -/
def BodiesMeet : Prop := (∀ l x head, {j | candidate (Fips204.Keccak.cshake256 l x) head j < q}.Infinite) → Wide → ∀ K : Kem, K.Returns →
  (∀ s r k, K.key s = ok k → K.valid k.deref = ok true ∧ ∃ y, K.encaps k.deref r = ok (some y)) →
  ∃ O : Oracles, Refine.Nilas.IsReal O.toOracles ∧
    (∀ domain list grp, @shape.Group.new (made K) domain list = ok (.Ok grp) →
      (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (bytes grp.basis.rho.val)).isSome →
      ∃ g, Under (made K) O grp g ∧ Standard O g) ∧
    ∀ s seed id, s ≠ .MlDsa44 → @keygen.Identity.from_seed (made K) s seed = ok (some id) →
      id.set = s ∧ Refine.Nilas.Sound O.toOracles id

/-- G is cSHAKE256, read as the crate reads it, but for its bytes under the labels off. -/
def Hashed (off : List String) (O : Oracles) : Prop := let G := Fips204.Keccak.cshake256
  (∀ l ∉ off.map label, O.g l = G l) ∧ (∀ l x, O.gq l x = Refine.Nilas.padOfStream (G l x)) ∧
    ∀ l x head k, O.values l x head k = candidate (G l x) head (Nat.nth (candidate (G l x) head · < q) k)
/-- Some run of three parties of four, for one nonce in the shape sh, meets all premises and conditions, and ends in last. In the proofs ML-KEM, the identity
keys and the one-time keys are stand-ins with the standards' lengths, which hide and bind nothing. -/
def Live (off : List String) (sh : Shape) (last : ∀ (_ : Oracles) g [Ext] (_ : shape.Group) (_ : Inputs), Ended g → Prop) : Prop :=
  Wide → ∃ X O domain list grp g u, @shape.Group.new X domain list = ok (.Ok grp) ∧ Under X O grp g ∧ Standard O g ∧ Hashed off O ∧
    Honest O g u ∧ g.n = 4 ∧ u.S.length = 3 ∧ shapeOf u.sh = sh ∧ @Played O g X grp u (· ∧ ·) (@last O g X grp u)
/-- **A run on the real hashes signs.** H, G, ExpandA, the sampler and Verify are the standards' and the crate's, so the key and the
nonce are drawn at the widths of the row from the seeds of the run. There are no spare lots. -/
def SignsLive : Prop := Live [] ⟨1, 0, 0⟩ fun O _ _ grp u e => e.Certified u ∧ e.Quiet O u ∧ e.Signs grp u
/-- **A run under a published key signs**, in the crate's shape. The seed of the matrix and the bytes that the lots sample are chosen:
one dealer draws the key that KeyGen gives on the seed of a published case and the nonce -X^0, and all other lots are 0.
**Controls.** Answers that leave out the key, where a party sends its share of the nonce alone, give no signature, and neither
do f true answers beside the one such answer of some party. -/
def KeyNeeded : Prop := Live ["range-keys/rho", "range-keys/draw"] ⟨1, 48, 15⟩ fun _ g _ grp u e => e.Certified u ∧ e.Signs grp u ∧
  (∃ sk, Fips204.keyGen Fips204.ml65 Fips204.real .least Fips204.Witness.key65.seed = some (bytes e.carded.pk.val, sk)) ∧
  ∃ y : ℕ → Text, (∀ l ∈ u.S, bytes (y l).val = pack (signerOf (e.held l)).nonces[u.v.val]!.share) ∧
    e.combine grp u u.S y = ok (.Ok .Missed) ∧ let T := u.S.take (g.f + 1)
    ∃ l ∈ T, e.combine grp u T (Function.update e.z l (y l)) = ok (.Err .TooFew)

end Refine.RangeKeys
