import Refine.Frazil.Statement.Profile
import Refine.SeedEngine.Statement.Pieces
/-! # Pieces, their positions and forms

Sections 1 and 4 of specs/frazil.md, and section 3 of specs/moulin-on-coverings.md. A holder names its sets by their place a in
the rising list. A form is the sum of x_U φ_U(j) over the held sets U that avoid the owner. The owner is a set with one member, or the
empty set. This is the wide form. On a family for signers, the signers' form takes φ of the set of signers that the family gives for U
in place of φ_U. It is a point of a sharing at signers alone. Off such a family both forms agree. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust Refine.SeedEngine Classical
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.SeedEngine.Large (P Six room sixFrom pointP inSix)

/-! ## Positions, in blocks -/
def attemptAt (y : ℕ) : ℕ := 4352 * y
def kitAt (y : ℕ) : ℕ := 4352 * (2 ^ 20 + y)
def coinAt (y : ℕ) : ℕ := 4352 * (2 * 2 ^ 20 + y)
/-- Δ_i; σ_i, which δ_i follows; ξ'_i; λ'_i; and ξ_i, which λ_{i,0} and λ_{i,1} follow. -/
def stepAt (i : ℕ) : ℕ := 4352 * (3 * 2 ^ 20) + 26 * i
def seedAt (y i : ℕ) : ℕ := kitAt y + 1 + 4 * i
def keeperKeyAt (y i : ℕ) : ℕ := kitAt y + 128 + 3 * i
def keeperBlindAt (y i : ℕ) : ℕ := kitAt y + 224 + 3 * i
def coinKeyAt (y i : ℕ) : ℕ := coinAt y + 4 + 6 * i
/-- The masks of the verdict bits of a kit. -/
def verdictsAt (y : ℕ) : ℕ := kitAt y + 320

/-- What draws read of keys: a seed for each held set, and on a family for signers a set of signers for each. -/
structure Seeded (k : seed_engine.keys.Keys) : Prop where
  valid : Valid k.terms
  me : k.me.val < k.terms.n.val
  seeds : k.seeds.val.length = k.sets.val.length ∧ k.sets.val.length ≤ 2 ^ 22
  sets : ∀ U ∈ nats k.sets.val, U < 2 ^ k.terms.n.val ∧ U &&& 2 ^ k.me.val = 0
  signed : k.tag.signed.val = [] ∨ k.tag.signed.val.length = k.sets.val.length ∧ ∀ V ∈ nats k.tag.signed.val, V < 2 ^ k.terms.n.val

/-- The streams of a holder under one name. -/
structure Source where
  aes : Cipher
  keys : seed_engine.keys.Keys
  title : Bytes
/-- The streams of the batch rid. -/
def ofBatch (aes : Cipher) (k : seed_engine.keys.Keys) (rid : Bytes) : Source := ⟨aes, k, digest "frazil/pieces" rid⟩

namespace Source
variable (σ : Source)
def me : ℕ := σ.keys.me.val
def deg : ℕ := degreeOf σ.keys.terms
/-- Set number a, and its stream. -/
def set (a : ℕ) : ℕ := (nats σ.keys.sets.val)[a]!
/-- The set that weighs piece number a for a signer. -/
def signed (a : ℕ) : ℕ := if σ.keys.tag.signed.val = [] then σ.set a else (nats σ.keys.tag.signed.val)[a]!
def tape (a : ℕ) : Tape := pieceTape σ.aes σ.keys σ.title a

/-! ## Pieces of set number a. Strings are numbered by their offset in bytes over four. -/
/-- The number in the four bytes of string s, and the residue modulo q that it gives. -/
def four (a s : ℕ) : ℕ := number (read (σ.tape a) (4 * s) 4)
def residue (a s : ℕ) : ℕ := residueAt σ.aes σ.keys.terms.long (pieceKey σ.keys σ.title a) s
/-- The eight bytes from string s on if they lie under the bound for m, and else their spare. The value is this number modulo m. -/
def eight (m a s : ℕ) : ℕ :=
  let x := number (read (σ.tape a) (4 * s) 8)
  if x < room m then x else spareUnder σ.aes σ.keys.terms.long (pieceKey σ.keys σ.title a) s (room m)
def value (m a s : ℕ) : ℕ := σ.eight m a s % m
/-- An element of K in two blocks, and one of the field of P^6 elements in three. -/
def pieceK (block a : ℕ) : K := kOf (read (σ.tape a) (16 * block) 32)
def pieceSix (block a : ℕ) : Six := sixFrom ((List.range 6).map fun c => σ.value P a (4 * block + 2 * c))

/-! ## Forms -/
/-- The held sets that avoid the owner. -/
def giving (owner : ℕ) : Finset ℕ := (Finset.range σ.keys.sets.val.length).filter fun a => σ.set a &&& owner = 0
/-- The form of the pieces x at the point z, for the points π of holders, and the sum of the pieces, which is the value at its owner. -/
def form {R : Type} [CommRing R] (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → R) : R := ∑ a ∈ σ.giving owner, x a * phi π z (σ.set a) σ.me
def total {R : Type} [CommRing R] (owner : ℕ) (x : ℕ → R) : R := ∑ a ∈ σ.giving owner, x a
/-- The signers' form. -/
def signersForm {R : Type} [CommRing R] (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → R) : R :=
  ∑ a ∈ σ.giving owner, x a * phi π z (σ.signed a) σ.me
/-- Forms over K in a slot, modulo q at the point -s, modulo P, modulo M at 0, and in the Galois ring modulo 2^n in a slot. Those over K
and over the field of P^6 elements are signers' forms, and the others are wide. -/
def overK (slot owner : ℕ) (x : ℕ → K) : K := σ.signersForm (pointE σ.deg) (slotE σ.keys.terms slot) owner x
def overQ (s : ℕ) (x : ℕ → ℕ) : Fq := σ.form pointQ (-(s : Fq)) 0 fun a => x a
def overM (M owner : ℕ) (x : ℕ → ℕ) : ZMod M := σ.form (fun j => ((j + 1 : ℕ) : ZMod M)) 0 owner fun a => x a
def overG (n slot : ℕ) (x : ℕ → ℕ) : GR σ.deg n := σ.form (pointG σ.deg n) (slotG σ.keys.terms n slot) 0 fun a => x a
def overSix (owner : ℕ) (x : ℕ → Six) : Six := σ.signersForm (fun j => inSix (pointP j)) 0 owner x
/-- The signers' forms modulo q and modulo M. -/
def signersQ (s : ℕ) (x : ℕ → ℕ) : Fq := σ.signersForm pointQ (-(s : Fq)) 0 fun a => x a
def signersM (M owner : ℕ) (x : ℕ → ℕ) : ZMod M := σ.signersForm (fun j => ((j + 1 : ℕ) : ZMod M)) 0 owner fun a => x a
/-- The point and the sum of a whole value. -/
def pointK (block slot owner : ℕ) : K := σ.overK slot owner (σ.pieceK block)
def ownK (block owner : ℕ) : K := σ.total owner (σ.pieceK block)
def pointSix (block owner : ℕ) : Six := σ.overSix owner (σ.pieceSix block)
def ownSix (block owner : ℕ) : Six := σ.total owner (σ.pieceSix block)
end Source

end Refine.Frazil
