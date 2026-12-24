import Nunatak.Engine.Proof.Laws.Statement
import Common.Tools.Law
/-! # The hidden values of all batches, behind four questions

Fix the corrupt party, or a fixed party if none is corrupt. The seeds of the key that it lacks hold, at each name, the values
that signing reads and the halves of the adder (`Omega`). Late in the proof that the engine realizes the ideal
preprocessing, the engine reads these values in four ways alone, and this file puts them behind four questions (`Question`):

* `first`: the tags and dealt halves that a corrupt signer sees in the honest dealer's first answer to a request;
* `half`: the honest signer's next half of the adder, toward a corrupt signer;
* `join`: the signing fields with which a batch with a corrupt signer joins signing;
* `free`: the signing fields with which any other batch joins signing.

A fifth question, `peek`, shows the whole table and is never in order.

The *box* holds a table of hidden values, one for each name, and answers from it (`answer`). It comes in two forms. The
form that *keeps* answers `join` and `free` with the table's own signing fields. The form that *redraws* draws them afresh:
uniformly at `free`, and at `join` by the kernel of the law at delivery, given the true roundings, tags and masked high bits.

The box also keeps a *book* of what it showed (`Book`), and marks it spoiled at a question that comes out of order (`InOrder`). The
test reads the book and the question alone, and no hidden value. The claim `BoxAgree` says that over a uniform table the two forms
agree on runs whose book is not spoiled.

**Modelling choices.** A question carries all that the answer reads besides the table, and the book checks it against earlier
questions. The answers do not read the book. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open Nunatak.Adder (Bit)
open scoped ENNReal

/-- The hidden values at one name: the signing fields, the halves of the adder as the first signer reads them, and those
that the second signer reads. -/
abbrev Omega (M : EtaMac) := Fields M × ((s : Side) → Halves s) × ((s : Side) → Halves s)

section Instances
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
instance (M : EtaMac) : Fintype (Omega M) := inferInstance
instance (M : EtaMac) : Nonempty (Omega M) := inferInstance
instance (M : EtaMac) : Fintype (Sid → Omega M) := inferInstance
end Instances

variable {F : Field₂} {M : EtaMac}

/-- Equality of names, decided by choice, so that no proof unfolds a test of 512 bits. -/
@[reducible] def sidEq : DecidableEq Sid := Classical.decEq Sid
attribute [local instance] sidEq

/-- The hidden values that a batch with the corrupt signer `i` reads: the signing fields and the honest signer's halves. -/
def Omega.toward (ω : Omega M) (i : Signer) : Hidden M := (ω.1, if i = 1 then ω.2.1 else ω.2.2)

/-- What a corrupt signer knows of its batch: the request and its name, its role, its two seeds and its piece of the key. -/
structure Known (F : Field₂) (M : EtaMac) where
  rq : Request
  sid : Sid
  i : Signer
  own : Sid → Seed F M
  seedC : Sid → Seed F M
  key : ModPair

/-- A fixed seed, in place of the fields of the hidden seed that no answer reads. -/
def blank (F : Field₂) (M : EtaMac) : Seed F M := Classical.arbitrary _

/-- The setting of a batch, with the hidden pieces `X` of the plan's old nonces and the kept roundings `gOld`. -/
def Known.setting (A : Mat) (D : Known F M) (X : Sid → Fin cap → NoncePiece) (gOld : ℕ → Vec 5 (ZMod 8)) : Setting F M :=
  ⟨A, D.rq, D.sid, D.i, D.own, D.seedC,
    fun s => { blank F M with nonce := fun n => if (s, n) ∈ D.rq.plan.old then X s n else 0 }, blank F M, D.key, gOld⟩

/-- The three pieces of the nonce at slot `n` of the name `s`, with the hidden piece `x`. -/
def Known.pieces (D : Known F M) (s : Sid) (n : Fin cap) (x : NoncePiece) : Piece → NoncePiece := fun K =>
  if K = pieceOf D.i then (D.own s).nonce n else if K = 2 then (D.seedC s).nonce n else x

/-- The count of openings of the batch. -/
def Known.total (D : Known F M) : ℕ := (if 0 < D.rq.plan.fresh then 16 else 0) + 15

/-- The tables of the corrupt signer's proof that the honest dealer holds, from the signer's seed with the dealer and the
dealt halves `h` that it saw. -/
def Known.firstTables (A : Mat) (D : Known F M) (h : (s : Side) → Halves s) : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  batchTables D.rq fun s k c =>
    let d := dealerCoord A D.rq D.sid D.own D.own s k c
    Engine.Adder.signerRel₁ s.shape D.i
      (localOf s.n D.i (if D.i = 0 then d.1 else d.2.1) (if D.i = 0 then d.2.2.1 else d.2.2.2) (h s k c))

/-- The tables of the corrupt signer's proof that the honest signer holds, after the halves `m` sent and `t` received. -/
def Known.secondTables (A : Mat) (D : Known F M) (gOld : ℕ → Vec 5 (ZMod 8)) (m t : List (Opening .commit)) :
    List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  (D.setting A 0 gOld).secondP (Classical.arbitrary _) m t

/-- The pieces of nonces that a table holds. -/
def nonces (T : Sid → Omega M) : Sid → Fin cap → NoncePiece := fun s => (T s).1.nonce

/-- The questions to the box. -/
inductive Question (F : Field₂) (M : EtaMac)
  /-- The tags and the dealt halves that the corrupt signer sees. -/
  | first (D : Known F M)
  /-- The honest signer's half `o`, with its kept roundings, after the halves `m` sent and `t` received. -/
  | half (D : Known F M) (gOld : ℕ → Vec 5 (ZMod 8)) (m t : List (Opening .commit)) (o : ℕ)
  /-- The signing fields of a batch with a corrupt signer, with the honest signer's kept roundings and halves, and the hidden
  pieces of nonces that signing holds. -/
  | join (D : Known F M) (gOld : ℕ → Vec 5 (ZMod 8)) (m t : List (Opening .commit))
      (held : Sid → Fin cap → Option NoncePiece)
  /-- The signing fields of a batch with no corrupt signer. -/
  | free (s : Sid)
  /-- The whole table. This question is never in order; it stands for a read that no run in order makes. -/
  | peek

/-- The answers. -/
abbrev Question.Reply : Question F M → Type
  | .first .. => Tags M × ((s : Side) → Halves s)
  | .half .. => Opening .commit
  | .join .. => Fields M
  | .free .. => Fields M
  | .peek => Sid → Omega M

/-- The law of the signing fields drawn afresh for a batch with a corrupt signer: the kernel of the law at delivery, at the
true roundings, tags and masked high bits of the table, with the hidden pieces of old nonces that signing holds (the
table's own, where it holds none). -/
def afresh (A : Mat) (T : Sid → Omega M) (D : Known F M) (held : Sid → Fin cap → Option NoncePiece) : PMF (Fields M) :=
  let S := D.setting A (nonces T) 0
  let ω := (T D.sid).toward D.i
  (D.setting A (fun s n => (held s n).getD (nonces T s n)) 0).kernel
    (fun k => Nunatak.gOf fun L => (S.seeds ω L D.sid).nonce k) (S.tags ω)
    (fun a => S.w1At ω a + (S.seeds ω 0 D.sid).eta a + (S.seeds ω 1 D.sid).eta a)

/-- **The answer of the box** from the table `T`, in the form that keeps (`true`) or redraws (`false`). -/
def answer (A : Mat) (keeps : Bool) (T : Sid → Omega M) : (x : Question F M) → PMF x.Reply
  | .first D =>
    let S := D.setting A (nonces T) 0
    let ω := (T D.sid).toward D.i
    .pure (S.tags ω, S.viewDealt ω)
  | .half D gOld m t o =>
    let S := D.setting A (nonces T) gOld
    let ω := (T D.sid).toward D.i
    .pure ((S.inputs ω).myHalf (S.part ω) (runState m t) o)
  | .join D _ _ _ held => if keeps then .pure (T D.sid).1 else afresh A T D held
  | .free s => if keeps then .pure (T s).1 else unif (Fields M)
  | .peek => .pure T

/-- What the box showed of a batch with a corrupt signer: what the signer knows, the tags and dealt halves that it saw, and the
honest signer's kept roundings, halves sent and halves received at the last question. -/
structure View (F : Field₂) (M : EtaMac) where
  D : Known F M
  U : Tags M
  h : (s : Side) → Halves s
  gOld : ℕ → Vec 5 (ZMod 8)
  m : List (Opening .commit)
  t : List (Opening .commit)

/-- The roundings of the fresh nonces that the honest signer opened. -/
def View.opened (A : Mat) (V : View F M) : Fin cap → Vec 5 (ZMod 8) := (V.D.setting A 0 V.gOld).gView V.m V.t

/-- The book of the box: the view of each name, the signing fields given for each name, and whether a question came out of
order. -/
structure Book (F : Field₂) (M : EtaMac) where
  view : Sid → Option (View F M)
  out : Sid → Option (Fields M)
  spoiled : Prop

/-- The empty book. -/
def Book.init : Book F M := ⟨fun _ => none, fun _ => none, False⟩

/-- The old names of each view have a lower rank than its own name. -/
def Ranked (view : Sid → Option (View F M)) (rank : Sid → ℕ) : Prop :=
  ∀ s V, view s = some V → ∀ x ∈ V.D.rq.plan.old, rank x.1 < rank s

/-- **A question in order.**

* `first` comes once for a name, before its signing fields are given, for a well-formed plan, and the names can be ranked
  so that each batch with a view, this one included, has its old names below it.
* `half` comes after `first` with the same knowledge, for the next half, which the count of openings and the halves received
  allow; after the first half, the kept roundings stay and the halves received only grow.
* `join` comes once, after all halves, when the corrupt signer's relations hold; each old nonce is a fresh nonce of a batch
  with a view that joined, with the same known pieces, the kept rounding is the one opened there, and signing holds the
  piece that was given there.
* `free` comes once, for a name with no view.
* `peek` is never in order. -/
def InOrder (A : Mat) (b : Book F M) : Question F M → Prop
  | .first D => b.view D.sid = none ∧ b.out D.sid = none ∧ D.rq.plan.Ok ∧
      ∃ rank, Ranked b.view rank ∧ ∀ x ∈ D.rq.plan.old, rank x.1 < rank D.sid
  | .half D gOld m t o => ∃ V, b.view D.sid = some V ∧ V.D = D ∧ V.m = m ∧ o = m.length ∧ o < D.total ∧ o ≤ t.length ∧
      (m = [] ∨ (V.gOld = gOld ∧ V.t <+: t))
  | .join D gOld m t held => ∃ V, b.view D.sid = some V ∧ V.D = D ∧ V.m = m ∧ V.gOld = gOld ∧ V.t <+: t ∧
      m.length = D.total ∧ b.out D.sid = none ∧ ¬ FalseRel (D.firstTables A V.h) (D.secondTables A gOld m t) ∧
      (∀ x ∈ D.rq.plan.old, ∃ V' ω, b.view x.1 = some V' ∧ b.out x.1 = some ω ∧ x.2.val < V'.D.rq.plan.fresh ∧
        D.pieces x.1 x.2 = V'.D.pieces x.1 x.2 ∧ held x.1 x.2 = some (ω.nonce x.2) ∧
        ∀ j, D.rq.plan.oldAt j = some x → gOld j = V'.opened A x.2)
  | .free s => b.view s = none ∧ b.out s = none
  | .peek => False

/-- The book after a question and its answer. -/
def Book.note (A : Mat) (b : Book F M) : (x : Question F M) → x.Reply → Book F M
  | .first D, y => ⟨update b.view D.sid (some ⟨D, y.1, y.2, 0, [], []⟩), b.out, b.spoiled ∨ ¬ InOrder A b (.first D)⟩
  | .half D gOld m t o, y => ⟨update b.view D.sid ((b.view D.sid).map fun V => { V with gOld := gOld, m := m ++ [y], t := t }),
      b.out, b.spoiled ∨ ¬ InOrder A b (.half D gOld m t o)⟩
  | .join D gOld m t held, y => ⟨update b.view D.sid ((b.view D.sid).map fun V => { V with t := t }),
      update b.out D.sid (some y), b.spoiled ∨ ¬ InOrder A b (.join D gOld m t held)⟩
  | .free s, y => ⟨b.view, update b.out s (some y), b.spoiled ∨ ¬ InOrder A b (.free s)⟩
  | .peek, _ => ⟨b.view, b.out, b.spoiled ∨ ¬ InOrder A b .peek⟩

/-- **The box** over the table `T`, as a host on its book. -/
def box (A : Mat) (keeps : Bool) (T : Sid → Omega M) (x : Question F M) (b : Book F M) : PMF (x.Reply × Book F M) :=
  (answer A keeps T x).map fun y => (y, b.note A x y)

/-- **The two forms of the box agree on runs in order.** For every program that asks the box, and every test of its result and
of the book that is zero on a spoiled book, the mean of the test over a uniform table is the same whether the box keeps or
redraws the signing fields. The test does not read the table. The claim says nothing of runs with a question out of order. -/
def BoxAgree (F : Field₂) (M : EtaMac) : Prop :=
  ∀ (A : Mat) (α : Type) (p : Prog (Question F M) Question.Reply α) (f : α × Book F M → ℝ≥0∞),
    (∀ r, r.2.spoiled → f r = 0) →
    mean (unif (Sid → Omega M)) (fun T => mean (lawWith (box A true T) p Book.init) f) =
      mean (unif (Sid → Omega M)) (fun T => mean (lawWith (box A false T) p Book.init) f)
end Nunatak.Engine.Posterior
