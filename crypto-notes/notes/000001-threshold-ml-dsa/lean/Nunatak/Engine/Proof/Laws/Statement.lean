import Nunatak.Engine.Statement.Sim
/-! # What a corrupt signer learns of the hidden seed of one batch

Take one batch whose second or first signer is corrupt and whose dealer is honest. The corrupt signer holds two of the
three seeds of the batch: the one that it shares with the dealer and seed `C`. The third seed, which the dealer shares with
the honest signer, is *hidden* from it. This file states what the corrupt signer learns of that hidden seed from the
dealer's tags, the dealt halves (when the corrupt signer is the second signer, which receives them) and the honest signer's
bits of the adder, and what the hidden values are once the batch is delivered.

**The hidden values.** Signing reads five fields of the hidden seed: the pieces of the fresh nonces and of the attempts, the
values `η`, and the keys of the tags on the corrupt signer's values (`Fields`). The adder also reads the hidden seed's halves:
those of the first signer when the hidden seed is `A`, and those of the second signer when it is `B` (`Hidden`). Every
other field of the hidden seed is fixed here. Its pieces of the *old* nonces, which earlier batches made, are fixed too.

**The view.** The corrupt signer sees the dealer's tags on its own values under the hidden keys (`Setting.tags`), the dealt
halves if it is the second signer (`Setting.viewDealt`), and the halves that the honest signer sent, each computed against
the halves that the corrupt signer sent before it (`Setting.sent`). The set of hidden values that give one view is
`Setting.Cons`.

**The claims.** `Next`: the tags and dealt halves are uniform, and after any view the honest signer's next half is uniform
on the coordinates of the plan's items, whatever the corrupt signer sent, even after a false bit. `Delivery`: once the
honest signer has sent all its halves and the corrupt signer's relations hold, the hidden values give the roundings and the
masked high bits that the honest signer opened, and given the view the signing fields have the law of `Setting.kernel`:
each fresh nonce uniform among the pieces with the opened rounding, each attempt's piece uniform, its `η` fitted to the
opened masked high bits, and the keys fitted to the tags.

**Modelling choices.** The honest signer's part of the dealer's message is given by its dealt halves alone, since the
honest signer's bits read nothing else of it. The plan's old nonces belong to other batches (on a run with no slip, a name
is never read as an old name before its request has it).

**What is not covered.** A corrupt dealer, and the case with no corruption. The proofs, the coins and the pads of the
batch, whose fields of the hidden seed are fixed here. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)

/-- The fields of a hidden seed that signing reads: the pieces of the fresh nonces, the pieces of the attempts, the values
`η`, the key of the tags for signing of the batch, and the one-time keys of each attempt. -/
structure Fields (M : EtaMac) where
  nonce : Fin cap → NoncePiece
  attempt : Fin cap → AttemptPiece
  eta : Fin cap → Eta
  batchKey : BatchKey
  attemptKey : Fin cap → AttemptKey M

/-- The hidden values: the signing fields and the halves of the adder that the hidden seed gives the honest signer. -/
abbrev Hidden (M : EtaMac) := Fields M × ((s : Side) → Halves s)

/-- The dealer's tags for signing on a signer's values: the key tags and the tags of each attempt. -/
abbrev Tags (M : EtaMac) := (Fin 256 → Tag) × (Fin cap → AttemptTags M)

section Instances
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable (M : EtaMac)
/-- The signing fields as a tuple, for counting. -/
abbrev FieldsTuple := (Fin cap → NoncePiece) × (Fin cap → AttemptPiece) × (Fin cap → Eta) × BatchKey × (Fin cap → AttemptKey M)
/-- The signing fields are the tuple of their values. -/
def Fields.equiv : FieldsTuple M ≃ Fields M where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  invFun f := (f.nonce, f.attempt, f.eta, f.batchKey, f.attemptKey)
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (FieldsTuple M) := inferInstance
instance : Fintype (Fields M) := Fintype.ofEquiv _ (Fields.equiv M)
instance : Nonempty (Fields M) := ⟨Fields.equiv M (Classical.arbitrary _)⟩
instance : Fintype (Hidden M) := inferInstance
instance : Nonempty (Hidden M) := inferInstance
instance : Fintype (Tags M) := inferInstance
instance : Nonempty (Tags M) := inferInstance
end Instances

variable {F : Field₂} {M : EtaMac}

/-- One batch seen by its corrupt signer `i`: the matrix, the request and its name, the seed that `i` shares with the dealer
and seed `C` (both at every name), the hidden seed at the other names, the fields of the hidden seed at this name that are
not hidden values, `i`'s piece of the key (which the dealer's key tags read), and the roundings of the plan's old nonces
that the honest signer kept. -/
structure Setting (F : Field₂) (M : EtaMac) where
  A : Mat
  rq : Request
  sid : Sid
  i : Signer
  own : Sid → Seed F M
  seedC : Sid → Seed F M
  old : Sid → Seed F M
  rest : Seed F M
  key : ModPair
  gOld : ℕ → Vec 5 (ZMod 8)

/-- Hidden values with the given pieces of nonces and attempts, and every other value zero. -/
def shell (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece) : Hidden M := (⟨x, p, 0, 0, 0⟩, 0)

/-- A state of an honest signer's exchange in which it sent the halves `mine` and received the halves `theirs`. -/
def runState (mine theirs : List (Opening .commit)) : RunState F M :=
  ⟨none, [⟨none, mine, none, none, none⟩], [⟨none, theirs, none, none, none⟩], false⟩

namespace Setting
variable (S : Setting F M)

/-- The setting is one that a live run meets: the plan is well formed, and no old nonce of the plan names this batch. -/
def Ok : Prop := S.rq.plan.Ok ∧ ∀ x ∈ S.rq.plan.old, x.1 ≠ S.sid

/-- The honest signer. -/
def honest : Signer := 1 - S.i

/-- The hidden seed at each name: at this name, the fixed fields with the hidden values put in (the halves in the field
that the honest signer reads: `halves` for the first signer, `halvesB` for the second); at any other name, the fixed seed. -/
def hiddenSeed (ω : Hidden M) : Sid → Seed F M := fun s' =>
  if s' = S.sid then
    { S.rest with
        nonce := ω.1.nonce
        attempt := ω.1.attempt
        eta := ω.1.eta
        batchKey := ω.1.batchKey
        attemptKey := ω.1.attemptKey
        halves := if S.i = 1 then ω.2 else S.rest.halves
        halvesB := if S.i = 0 then ω.2 else S.rest.halvesB }
  else S.old s'

/-- The seed of each piece: the corrupt signer's own piece, seed `C`, and the hidden piece. -/
def seeds (ω : Hidden M) : Piece → Sid → Seed F M := fun K =>
  if K = pieceOf S.i then S.own else if K = 2 then S.seedC else S.hiddenSeed ω

/-- The dealer's tags for signing on the corrupt signer's values, under the keys of the hidden seed, as the corrupt signer
reads them in its part: the tags of attempts past the plan's are zero, since the part travels restricted to the plan. -/
def tags (ω : Hidden M) : Tags M :=
  let T := signingTags S.A S.rq S.sid S.own (S.hiddenSeed ω) (pieceOf S.i) S.key
  (T.1, fun a => if a.val < S.rq.plan.attempts.length then T.2 a else 0)

/-- The halves that the honest dealer deals to the second signer. -/
def dealt (ω : Hidden M) : (s : Side) → Halves s := dealtHalves S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1)

/-- The dealt halves that the corrupt signer sees: all of them if it is the second signer, and none (zero) if it is the
first. -/
def viewDealt (ω : Hidden M) : (s : Side) → Halves s := if S.i = 1 then S.dealt ω else 0

/-- The honest signer's inputs. -/
def inputs (ω : Hidden M) : Inputs F M := ⟨S.A, S.rq, S.sid, S.honest, S.hiddenSeed ω, S.seedC, S.gOld⟩

/-- The honest signer's part of the dealer's message, by what its bits read of it: nothing for the first signer, and the
dealt halves for the second. -/
def part (ω : Hidden M) : Part F M := if S.i = 1 then .inl 0 else .inr ((S.dealt ω .nonce, S.dealt ω .commit), 0)

/-- The honest signer's first `o` halves, when the corrupt signer sent the halves `t`: each is the signer's half against
its own earlier halves and the halves `t`. -/
def sent (ω : Hidden M) (t : List (Opening .commit)) : ℕ → List (Opening .commit)
  | 0 => []
  | o + 1 => sent ω t o ++ [(S.inputs ω).myHalf (S.part ω) (runState (sent ω t o) t) o]

/-- The honest signer's half `o`, after its first `o` halves, when the corrupt signer sent the halves `t`. -/
def half (ω : Hidden M) (t : List (Opening .commit)) (o : ℕ) : Opening .commit :=
  (S.inputs ω).myHalf (S.part ω) (runState (S.sent ω t o) t) o

/-- The count of openings of the nonce side: 16 if the plan has fresh nonces, else none. -/
def nonceOpenings : ℕ := if 0 < S.rq.plan.fresh then 16 else 0

/-- The count of openings of the batch. -/
def total : ℕ := S.nonceOpenings + 15

/-- **The view and the hidden values that give it.** The corrupt signer saw the tags `U`, the dealt halves `h` (zero if it
is the first signer) and the honest signer's first `o` halves `m`, after it sent the halves `t`. -/
def Cons (t : List (Opening .commit)) (o : ℕ) (U : Tags M) (h : (s : Side) → Halves s) (m : List (Opening .commit))
    (ω : Hidden M) : Prop :=
  S.tags ω = U ∧ S.viewDealt ω = h ∧ S.sent ω t o = m

/-- A half `o` with every coordinate outside the plan's items set to zero: the items of the nonce side (the plan's fresh
nonces, on the first 1280 coordinates) for its first openings, and the plan's attempts for the others. -/
def shapeOpening (o : ℕ) (x : Opening .commit) : Opening .commit := fun k c =>
  if k.val < S.rq.plan.items (if o < S.nonceOpenings then .nonce else .commit) ∧
    (o < S.nonceOpenings → c.val < Side.coords .nonce) then x k c else 0

/-- Tags with the tags of attempts past the plan's set to zero. -/
def shapeTags (U : Tags M) : Tags M := (U.1, fun a => if a.val < S.rq.plan.attempts.length then U.2 a else 0)

/-- Dealt halves with every bit outside the dealt slots of the plan's items set to zero, and all bits set to zero if the
corrupt signer is the first signer, which receives none. -/
def shapeDealt (d : (s : Side) → Halves s) : (s : Side) → Halves s := fun s k c l =>
  if S.i = 1 ∧ k.val < S.rq.plan.items s ∧ Adder.Dealt s.shape l then d s k c l else 0

/-- The honest signer's halves, all `total` of them, each against its own earlier halves and the halves `t`. -/
def halves (ω : Hidden M) (t : List (Opening .commit)) : Fin S.total → Opening .commit := fun o => S.half ω t o

/-- **The view is uniform** (the core of `Next`). In a setting that a live run meets, for every list of halves `t` that the
corrupt signer sent, the tags, the dealt halves that the corrupt signer sees and all of the honest signer's halves are
uniform on their shapes, when the hidden values are uniform: the tags of the plan's attempts and the key tags, the dealt
halves at the dealt slots of the plan's items, and each half on the coordinates of the plan's items; all else is zero. The
old nonces, the other seeds and the honest signer's kept roundings are fixed in the setting. -/
def Psi (F : Field₂) (M : EtaMac) : Prop := ∀ S : Setting F M, S.Ok → ∀ t : List (Opening .commit),
  (unif (Hidden M)).map (fun ω => (S.tags ω, S.viewDealt ω, S.halves ω t)) =
    (unif (Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit))).map
      fun x => (S.shapeTags x.1, S.shapeDealt x.2.1, fun o => S.shapeOpening o.val (x.2.2 o))

/-- **The next value is uniform.** In a setting that a live run meets: the tags and the dealt halves that the
corrupt signer sees are uniform (the tags of the plan's attempts, the key tags, and the dealt halves on the dealt slots of the plan's items; zero elsewhere); and for every
list of halves `t` that the corrupt signer sent, and every view after the honest signer's first `o` halves that some hidden
values give, the honest signer's half `o` is uniform on the coordinates of the plan's items given the view, and zero
elsewhere. It holds whatever `t` is, and so after a false bit too. It says nothing of the hidden values themselves after a
false bit, and it leaves out the honest signer's proof, which reads other fields. -/
def Next (F : Field₂) (M : EtaMac) : Prop := ∀ S : Setting F M, S.Ok →
  ((unif (Hidden M)).map (fun ω => (S.tags ω, S.viewDealt ω)) =
    (unif (Tags M × ((s : Side) → Halves s))).map (fun x => (S.shapeTags x.1, S.shapeDealt x.2))) ∧
  ∀ (t : List (Opening .commit)) (o : ℕ) (U : Tags M) (h : (s : Side) → Halves s) (m : List (Opening .commit)),
    o < S.total → (∃ ω, S.Cons t o U h m ω) →
    (given (unif (Hidden M)) (S.Cons t o U h m)).map (fun ω => S.half ω t o) =
      (unif (Opening .commit)).map (S.shapeOpening o)

/-- The roundings of the fresh nonces that the honest signer computes from the halves sent `m` and received `t`. It reads
no hidden value. -/
def gView (m t : List (Opening .commit)) : Fin cap → Vec 5 (ZMod 8) :=
  fun k => (S.inputs (Classical.arbitrary _)).gFresh (runState m t) k

/-- The masked high bits of each attempt that the honest signer computes from the halves sent `m` and received `t`. -/
def wView (m t : List (Opening .commit)) : Fin cap → Eta :=
  fun a => (S.inputs (Classical.arbitrary _)).w1Hat (runState m t) a

/-- The tables of the corrupt signer's proof that its first verifier, the honest dealer, holds. -/
def firstP (ω : Hidden M) : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  batchTables S.rq fun s k c => Engine.Adder.signerRel₁ s.shape S.i
    (localAtDealer S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) S.i s k c)

/-- The tables of the corrupt signer's proof that its second verifier, the honest signer, holds after the halves sent `m`
and received `t`. -/
def secondP (ω : Hidden M) (m t : List (Opening .commit)) : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  (S.inputs ω).secondTables (runState m t) S.i

/-- The high bits `w₁` of attempt `a` on the pieces of the three seeds, the nonce's pieces read at its place in the plan. -/
def w1At (ω : Hidden M) (a : Fin cap) : Eta :=
  let j := S.rq.plan.placeOf a.val
  w1Of (x's S.A (fun L => noncePiece (S.seeds ω L) S.sid S.rq.plan j)
    (fun L => maskImage S.A ((S.seeds ω L S.sid).attempt a)) fun L => dither'Of ((S.seeds ω L S.sid).attempt a))

/-- The corrupt signer's values that its tags of attempt `a` cover: `ξ` and `ξ'` of its own pieces. -/
def tagValue (a : Fin cap) : ModPair :=
  let x := noncePiece S.own S.sid S.rq.plan (S.rq.plan.placeOf a.val)
  (xi x, xi' S.A 0 (pieceOf S.i) x ((S.own S.sid).attempt a))

/-- The corrupt signer's `η` of attempt `a`. -/
def ownEta (a : Fin cap) : Eta := (S.own S.sid).eta a

/-- **The kernel of the hidden signing fields given a delivered view**, for the roundings `g`, the tags `U` and the masked
high bits `w` that the view shows. The matrix `χ` of the batch key is uniform. Each fresh nonce's hidden piece is uniform
among the pieces that give its rounding `g`, and the other nonce pieces are uniform. Each attempt's hidden piece is uniform.
Each attempt of the plan has its hidden `η` fitted so that the masked high bits are `w`, and the others are uniform. The
keys are fitted to the tags: the masks of the key tags by `keyMasks`, and the key of each attempt of the plan by `keyFor`
with a uniform `Δ`; the keys of the other attempts, whose tags the corrupt signer does not see, are uniform. -/
def kernel (g : Fin cap → Vec 5 (ZMod 8)) (U : Tags M) (w : Fin cap → Eta) : PMF (Fields M) := do
  let χ ← unif Chi
  let x ← given (unif (Fin cap → NoncePiece)) fun x => ∀ k : Fin cap, k.val < S.rq.plan.fresh →
    gOf (fun L => (S.seeds (shell x 0) L S.sid).nonce k) = g k
  let p ← unif (Fin cap → AttemptPiece)
  let Δ ← unif (Fin cap → M.F)
  let e ← unif (Fin cap → Eta)
  let κ ← unif (Fin cap → AttemptKey M)
  pure ⟨x, p, fun a => if a.val < S.rq.plan.attempts.length then w a - S.w1At (shell x p) a - S.ownEta a else e a,
    (χ, keyMasks χ S.key U.1), fun a => if a.val < S.rq.plan.attempts.length then
      keyFor χ (S.tagValue a) (S.ownEta a) (U.2 a) (Δ a) else κ a⟩

/-- **The opened values are true** (the first part of `Delivery`). In a setting that a live run meets, take a view in which the
honest signer has sent all its halves, given by some hidden values `ω₀`, on which the corrupt signer's relations hold, and
in which the honest signer's kept roundings of the old nonces are the roundings of their pieces. Then every hidden values that
give the view give the honest signer's opened roundings of the fresh nonces and its opened masked high bits of the plan's
attempts. -/
def Opened (F : Field₂) (M : EtaMac) : Prop := ∀ S : Setting F M, S.Ok →
  ∀ (t : List (Opening .commit)) (U : Tags M) (h : (s : Side) → Halves s) (m : List (Opening .commit)) (ω₀ : Hidden M),
    S.Cons t S.total U h m ω₀ → ¬ FalseRel (S.firstP ω₀) (S.secondP ω₀ m t) →
    (∀ j, S.rq.plan.fresh ≤ j → j < S.rq.plan.nonces →
      S.gOld j = gOf fun L => noncePiece (S.seeds ω₀ L) S.sid S.rq.plan j) →
    ∀ ω, S.Cons t S.total U h m ω →
      (∀ k : Fin cap, k.val < S.rq.plan.fresh → gOf (fun L => (S.seeds ω L S.sid).nonce k) = S.gView m t k) ∧
      ∀ a : Fin cap, a.val < S.rq.plan.attempts.length →
        S.w1At ω a + (S.seeds ω 0 S.sid).eta a + (S.seeds ω 1 S.sid).eta a = S.wView m t a

/-- **The law at delivery.** In a setting that a live run meets, take a view in which the honest signer has sent
all its halves, given by some hidden values `ω₀`, on which the corrupt signer's relations hold, and in which the honest
signer's kept roundings of the old nonces are the roundings of their pieces. Then every hidden values that give the view
give the honest signer's opened roundings of the fresh nonces and its opened masked high bits of the attempts; and given the
view, the signing fields have the law of `kernel` at these opened values. It says nothing of the adder's halves, and
nothing of a view in which a relation of the corrupt signer fails. -/
def Delivery (F : Field₂) (M : EtaMac) : Prop := ∀ S : Setting F M, S.Ok →
  ∀ (t : List (Opening .commit)) (U : Tags M) (h : (s : Side) → Halves s) (m : List (Opening .commit)) (ω₀ : Hidden M),
    S.Cons t S.total U h m ω₀ → ¬ FalseRel (S.firstP ω₀) (S.secondP ω₀ m t) →
    (∀ j, S.rq.plan.fresh ≤ j → j < S.rq.plan.nonces →
      S.gOld j = gOf fun L => noncePiece (S.seeds ω₀ L) S.sid S.rq.plan j) →
    (∀ ω, S.Cons t S.total U h m ω →
      (∀ k : Fin cap, k.val < S.rq.plan.fresh → gOf (fun L => (S.seeds ω L S.sid).nonce k) = S.gView m t k) ∧
      ∀ a : Fin cap, a.val < S.rq.plan.attempts.length →
        S.w1At ω a + (S.seeds ω 0 S.sid).eta a + (S.seeds ω 1 S.sid).eta a = S.wView m t a) ∧
    (given (unif (Hidden M)) (S.Cons t S.total U h m)).map Prod.fst = S.kernel (S.gView m t) U (S.wView m t)
end Setting
end Nunatak.Engine.Laws
