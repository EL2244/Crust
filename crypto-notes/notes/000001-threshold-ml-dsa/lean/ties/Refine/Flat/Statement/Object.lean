import Aggregate.Flat.Statement.DigestGames

/-! # The bytes of an object, and the verdicts of a check

An object opens with a bitmap of whole words, one bit for each held key. The parts that the form shows come next, and
the proof is the rest. -/

noncomputable section
namespace Refine.Flat
open Classical Common Finset Aggregate.Iop Aggregate.Reader
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Fips204 (real expandA ml65 pkDecode)

/-- The words of the bitmap for nk keys, and bit i of an object. -/
def mapWords (nk : ℕ) : ℕ := (nk + 63) / 64
@[inherit_doc mapWords]
def IsSet (o : Bytes) (i : ℕ) : Prop := ((wordsOf o).getD (i / 64) 0).val.testBit (i % 64)
/-- The object has whole words and a whole bitmap, with no bit set past the keys. -/
def Laid (nk : ℕ) (o : Bytes) : Prop :=
  8 ∣ o.length ∧ 8 * mapWords nk ≤ o.length ∧ ∀ i, nk ≤ i → i < 64 * mapWords nk → ¬ IsSet o i
/-- The set indices, and the words after the bitmap. -/
def signersOf (nk : ℕ) (o : Bytes) : Finset ℕ := {i ∈ range nk | IsSet o i}
@[inherit_doc signersOf]
def bodyOf (nk : ℕ) (o : Bytes) : List Word := (wordsOf o).drop (mapWords nk)

/-- ExpandA ends on the key within 1,024 draws for each entry. -/
def Expands (pk : Bytes) : Prop := (expandA ml65 real ⟨0, 0, 1024, 0⟩ (pkDecode ml65 pk).1).isSome
/-- The lists of keys that can be held. -/
def Holdable (keys : List Bytes) : Prop := 1 ≤ keys.length ∧ keys.length ≤ 1024 ∧ ∀ pk ∈ keys, pk.length = 1952 ∧ Expands pk
/-- The signers have distinct addresses, and the stream at each of them gives a pair. -/
def Placed (T : Addr → Stream) (keys : List Bytes) (s : Finset ℕ) : Prop :=
  Set.InjOn (fun i => addr (keys.getD i [])) s ∧ ∀ i ∈ s, (Aggregate.Flat.Ring.read (T (addr (keys.getD i [])))).isSome

/-- The kinds of results. -/
inductive Verdict | length | unsupported | address | proof | accepted
/-- The first test that fails gives the verdict. count is the count of messages if they come by index, placed the test on
addresses, and accepts the verdict of the model's check. -/
def verdict (nk : ℕ) (o : Bytes) (count : Option ℕ) (placed accepts : Prop) : Verdict :=
  if ¬ Laid nk o then .length else if signersOf nk o = ∅ ∨ ∃ c ∈ count, c ≠ nk then .unsupported
  else if ¬ placed then .address else if accepts then .accepted else .proof
/-- A verifier of the model accepts if its hash is G. -/
def Accepts {C V : Type} (G : C → V) (check : Prog C (fun _ => V) Prop) : Prop :=
  Leaves id (check.via fun c => (pure (G c) : Aggregate.Closed V))

end Refine.Flat
