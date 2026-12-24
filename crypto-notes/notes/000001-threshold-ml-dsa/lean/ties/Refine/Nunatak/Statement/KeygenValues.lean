import Refine.Nunatak.Statement.Values
import Nunatak.Engine.Keygen.Statement.Basic
import Rust.Nunatak.Funs.Keygen
import Refine.Nunatak.FqField
import Refine.Nunatak.Statement.Check
import Refine.Nunatak.Statement.Bodies
/-!
# Values of key generation, read as values of the model

The field of key generation's proofs is ZMod q[x]/(x^11 - 2), which the crate holds as Fq11, 11 coefficients below q, lowest
first, three little-endian bytes each. Its nodes are the constants 0 to 2^16 - 1. Values modulo q travel packed at 23 bits,
256 to a block of 736 bytes, as FIPS 204's SimpleBitPack. This file gives the bytes of each body of the model, as keygen.rs
lays it out, and reads bytes back as the crate does, refusing a value of q or more.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Polynomial Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

/-! ## The field of the proofs -/

/-- The field of the proofs, as the model takes it: ZMod q maps in as the constants, and node i is the constant i. -/
def field : FieldQ := ⟨FqE, AdjoinRoot.of fqMod, fun i => AdjoinRoot.of fqMod (i.val : Fq), nodes_inj⟩
/-- The element that the crate's Fq11 holds, whose coefficients may be q or more only outside the crate's invariant. -/
def fq (x : nunatak.field.Fq11) : FqE := fqOf fun i => ((x.val[i.val]!).val : Fq)
/-- The crate's Fq11 holds canonical coefficients. -/
def Canonical (x : nunatak.field.Fq11) : Prop := ∀ i < 11, (x.val[i]!).val < q
/-- The 33 bytes of an element. -/
def fqBytes (e : FqE) : Bytes := (List.ofFn fun i : Fin 11 => le 3 (fqCoeffs e i).val).flatten
/-- The element of 33 bytes, or none if a coefficient is q or more. -/
def fqRead (x : Bytes) : Option FqE :=
  if x.length = 33 ∧ ∀ i < 11, number ((x.drop (3 * i)).take 3) < q then
    some (fqOf fun i => (number ((x.drop (3 * i.val)).take 3) : Fq)) else none

/-- Fq11 with the values modulo q as scalars: node i is the constant i, an element's bytes are its coefficients, and a draw
takes 11 values below q from a stream, each the first three bytes (23 bits) that name one, as draw::below_q does. -/
def fqReading : Check.Reading nunatak.field.Fq11 U32 where
  E := FqE
  K := Fq
  wf := Canonical
  swf := fun b => b.val < q
  val := fq
  small := fun b => (b.val : Fq)
  φ := AdjoinRoot.of fqMod
  nd := field.nodes
  size := 33
  enc := fqBytes
  dec := fqRead
  drawOf := fun f i => (fqOf fun c => (Rule.modq.kept f i c.val : Fq), Rule.modq.place f i 11)
  ends := fun f i => Rule.modq.Serves f i 11
/-- hash.rs's below_q takes the first value below q of a stream, where there is one. -/
def SamplesModQ [nunatak.Ext] : Prop := ∀ s f i, Mldsa.Gives s f i →
  Rule.modq.Finds f i →
    nunatak.hash.below_q s ⦃ z s' => z.val = Rule.modq.kept f i 0 ∧ Mldsa.Gives s' f (Rule.modq.place f i 1) ⦄
/-- **The field of key generation.** Fq11 meets the laws of the trait in ZMod q[x]/(x^11 - 2) when below_q samples. -/
def FqLaws [nunatak.Ext] : Prop := SamplesModQ → Check.Laws nunatak.field.Fq11.Insts.NunatakFieldFieldU32 fqReading

/-! ## Packed values -/

/-- Values modulo q at 23 bits. -/
def packQ {n : ℕ} (v : Fin n → Fq) : Bytes := bitPack 23 fun i => (v i).val
/-- n values at 23 bits from place a, or none if one is q or more. -/
def unpackQ (n : ℕ) (x : Bytes) (a : ℕ) : Option (Fin n → Fq) :=
  if ∀ i < n, bitsAt 23 x a i < q then some fun i => (bitsAt 23 x a i : Fq) else none
/-- A pair modulo q as its 2,816 values, s₁ first. -/
def pairVals (s : Protocol.ModPair) : Fin 2816 → Fq := fun c => coeff s c.val
def valsPair (v : Fin 2816 → Fq) : Protocol.ModPair := ofCoeffs fun c => if h : c < 2816 then v ⟨c, h⟩ else 0

/-! ## Bodies -/

/-- The counts of values of the five levels of proof p. -/
def levelCount (p : Fin 3) (k : ℕ) : ℕ := Nunatak.Engine.Check.count (shape p).sum k
/-- The bytes of level k of proof p: its values in order, 33 bytes each. -/
def levelBytes (p : Fin 3) (k : ℕ) (v : Vals field) : Bytes := (List.range (levelCount p k)).flatMap fun i => fqBytes (seq v i)
def levelsBytes (p : Fin 3) (lv : Levels field) : Bytes := (List.finRange 5).flatMap fun k => levelBytes p k.val (lv k)
/-- The place of level k in the levels of proof p, and their length. -/
def levelPlace (p : Fin 3) (k : ℕ) : ℕ := 33 * ∑ j ∈ Finset.range k, levelCount p j
def levelsLength (p : Fin 3) : ℕ := levelPlace p 5
/-- The five levels of proof p, or none if a value is out of range. -/
def readLevels (p : Fin 3) (x : Bytes) : Option (Levels field) :=
  let value (k i : ℕ) := fqRead ((x.drop (levelPlace p k + 33 * i)).take 33)
  if ∀ k < 5, ∀ i < levelCount p k, value k i ≠ none then
    some fun k i => if i.val < levelCount p k.val then (value k.val i.val).getD 0 else 0 else none
/-- The final of a verifier: its pair and the last point, 33 bytes each. -/
def finalBytes (f : Final field) : Bytes := fqBytes f.1.1 ++ fqBytes f.1.2 ++ fqBytes f.2
/-- A string of bits as bytes, eight bits a byte, low bit first. -/
def bitBytes {n : ℕ} (x : Fin (8 * n) → ZMod 2) : Bytes :=
  List.ofFn fun j : Fin n => Fin.ofNat 256 (∑ b : Fin 8, (x ⟨8 * j.val + b.val, by omega⟩).val * 2 ^ b.val)
def str32 (x : Str32) : Bytes := bitBytes (n := 32) x
def str64 (x : Str64) : Bytes := bitBytes (n := 64) x
/-- The bits of the first bytes of x. -/
def bitsOf (n : ℕ) (x : Bytes) : Fin n → ZMod 2 := fun i => ((x.getD (i.val / 8) 0).val / 2 ^ (i.val % 8) : ℕ)
def read32 (x : Bytes) : Str32 := bitsOf 256 x
def read64 (x : Bytes) : Str64 := bitsOf 512 x
/-- Six digests, and a final. -/
def chainBytes (g : Fin 6 → Str64) : Bytes := (List.finRange 6).flatMap fun i => str64 (g i)
def readChain (x : Bytes) : Fin 6 → Str64 := fun i => read64 (x.drop (64 * i.val))
def readFinal (x : Bytes) : Option (Final field) := do
  pure ((← fqRead (x.take 33), ← fqRead ((x.drop 33).take 33)), ← fqRead (x.drop 66))
/-- An opening of t: the values, or the keyed hash. Values out of range read as a keyed hash. -/
def readT (value : Bool) (x : Bytes) : Vec 6 Fq ⊕ Str32 :=
  if value then (unpackQ (6 * 256) x 0).elim (.inr 0) .inl else .inr (read32 x)
def rhoBytes (x : Rho) : Bytes := List.ofFn x
/-- A piece of t, or its keyed hash. -/
def tBytes : Vec 6 Fq ⊕ Str32 → Bytes
  | .inl t => packQ t
  | .inr h => str32 h
/-- The bytes of a body, as keygen.rs lays out each message: the dealt values o⁽²⁾ packed, a signer's digest of the dealing
and its d packed, the levels of its proof, the chain of six digests, a final, the openings of ρ and t, and the echo with the
seal. -/
def bodyBytes : Body field → Bytes
  | .dealt o lv => packQ o ++ levelsBytes 0 lv
  | .digests g => chainBytes g
  | .signer δ d lv => str64 δ ++ packQ (pairVals d) ++ levelsBytes 1 lv
  | .final f => finalBytes f
  | .digestsFinal g f => chainBytes g ++ finalBytes f
  | .signerFinal δ d lv f => str64 δ ++ packQ (pairVals d) ++ levelsBytes 1 lv ++ finalBytes f
  | .rho x => rhoBytes x
  | .rhoT x y => rhoBytes x ++ tBytes y
  | .t y => tBytes y
  | .echo e s => str64 e ++ str64 s

end Refine.Nunatak.Keygen
