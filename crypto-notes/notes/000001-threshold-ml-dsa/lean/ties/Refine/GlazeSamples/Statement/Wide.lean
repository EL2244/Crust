import Rust.GlazeSamples.Funs
import Refine.GlazeLasting.Statement.Streams
/-! # Residues modulo Q2 = P Q, the two moduli of places and the field K (section 2 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 firstKept draws)
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Ring (big)
open GlazeLasting (Q IsZ)
open moulin_mpc.ring.int192 (I192)

def Q2 : ℕ := Moulin.P * Q
/-- The list holds these integers. -/
def Bigs (x : List I192) (v : List ℤ) : Prop := x.map big = v
/-- Residues modulo Q2 in 22 bytes each, and n of them from bytes of just that length, if each lies below Q2. -/
def packWide (v : List ℤ) : Bytes := v.flatMap fun x => le 22 x.toNat
def unpackWide (n : ℕ) (b : Bytes) : Option (List ℤ) := let v := (GlazeJoined.cut 22 n b).map number
  if b.length = 22 * n ∧ ∀ x ∈ v, x < Q2 then some (v.map Nat.cast) else none
/-- A draw modulo Q2 from place i of a stream, and the place after it. -/
def drawWide (f : Flow) : ℕ → Option (ℤ × ℕ) := firstKept 22 (fun b => if number b < Q2 then some (number b : ℤ) else none) f

/-- The modulus p of a place, the bits that a sample drops, and the bits of a packed residue. -/
structure Kind where (p cut word : ℕ)
abbrev onP : Kind := ⟨Moulin.P, 117, 44⟩
abbrev onQ : Kind := ⟨Q, 28, 132⟩
namespace Kind
variable (k : Kind)
def cell : ℕ := Q2 / k.p
def bits : ℕ := 176 - k.cut
/-- Residues packed as one list, lowest bit first, with no gap. -/
def packed (v : List (ZMod k.p)) : Bytes := le ((k.word * v.length + 7) / 8) (Nat.ofDigits (2 ^ k.word) (v.map ZMod.val))
end Kind

/-- **An instance of Modulus computes modulo p**, where Is reads its values. -/
class Modulus.Laws {M : Type} (I : wide.Modulus M) (k : Kind) (Is : M → ZMod k.p → Prop) : Prop where
  kind : k = onP ∨ k = onQ
  cut : I.CUT ⦃ r => r.val = k.cut ⦄
  bits : I.BITS ⦃ r => r.val = k.bits ⦄
  cell : I.CELL ⦃ r => big r = k.cell ⦄
  clone : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = .ok x
  zero : I.coredefaultDefaultInst.default ⦃ r => Is r 0 ⦄
  add : ∀ {x y u v}, Is x u → Is y v → I.coreopsarithAddInst.add x y ⦃ r => Is r (u + v) ⦄
  sub : ∀ {x y u v}, Is x u → Is y v → I.coreopsarithSubInst.sub x y ⦃ r => Is r (u - v) ⦄
  mul : ∀ {x y u v}, Is x u → Is y v → I.coreopsarithMulInst.mul x y ⦃ r => Is r (u * v) ⦄
  lifted : ∀ {x u}, Is x u → I.lifted x ⦃ r => big r = k.cell * u.val ⦄
  split : ∀ x, 0 ≤ big x → big x < Q2 → I.split x ⦃ a r => Is a (big x / k.cell : ℤ) ∧ big r = big x % k.cell ⦄
  small : ∀ x : I64, |x.val| < 2 ^ 43 → I.small x ⦃ r => Is r (x.val : ℤ) ⦄
  dot : ∀ {u v} (a b : Slice M), List.Forall₂ Is a.val u → List.Forall₂ Is b.val v → a.length = b.length → a.length ≤ 2 ^ 22 →
    I.dot a b ⦃ r => Is r (∑ i ∈ range a.length, u.getD i 0 * v.getD i 0) ⦄
  pack : ∀ {v} (x : Slice M) (out : alloc.vec.Vec U8), List.Forall₂ Is x.val v → out.length + 132 * x.length ≤ Usize.max →
    I.pack x out ⦃ r => bytes r.val = bytes out.val ++ k.packed v ⦄
abbrev modP := glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
abbrev modQ := glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
abbrev IsP (x : moulin_core.field.Fp) (u : ZMod onP.p) : Prop := Word x u

/-- **The calls of wide compute modulo Q2.** -/
class Wide.Laws : Prop where
  modulus : wide.Q2 ⦃ r => big r = Q2 ⦄
  reduce : ∀ x, |big x| < 2 ^ 190 → wide.reduce x ⦃ r => big r = big x % Q2 ⦄
  reduce_long : ∀ (n : ℕ) low (top : U64), n < 2 ^ 208 → big low % 2 ^ 192 = n % 2 ^ 192 → top.val = n / 2 ^ 144 →
    wide.reduce_long low top ⦃ r => big r = n % Q2 ⦄
  times : ∀ a b, wide.times a b ⦃ r => big r = big a * big b % Q2 ⦄
  number : ∀ b : Slice U8, 22 ≤ b.length → wide.number b ⦃ r => big r = number ((bytes b.val).take 22) ⦄
  fill : ∀ {f i} (s : mldsa.keccak.Stream) (out : Slice I192), Gives s f i →
    Runs (wide.fill s out) (draws (drawWide f) out.length i) fun r y => Bigs r.2.val y.1 ∧ Gives r.1 f y.2
  pack : ∀ {v} (x : Slice I192) (out : alloc.vec.Vec U8), Bigs x.val v → (∀ y ∈ v, 0 ≤ y ∧ y < 2 ^ 176) → out.length + 22 * x.length ≤ Usize.max →
    wide.pack x out ⦃ r => bytes r.val = bytes out.val ++ packWide v ⦄
  unpack : ∀ (b : Slice U8) (n : Usize), 22 * n.val ≤ Usize.max → wide.unpack b n ⦃ r =>
    Option.Rel (fun (x : alloc.vec.Vec I192) v => Bigs x.val v) r (unpackWide n.val (bytes b.val)) ⦄
  onP : Modulus.Laws modP onP IsP
  onQ : Modulus.Laws modQ onQ IsZ
/-- In the text, unpackWide undoes packWide on residues. -/
def Wide.Returns : Prop := ∀ v : List ℤ, (∀ y ∈ v, 0 ≤ y ∧ y < Q2) → unpackWide v.length (packWide v) = some v
def Wide.Claim : Prop := (∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws], Wide.Laws) ∧ Wide.Returns

/-- Five words hold the coefficients of an element of K, lowest first. -/
def IsK (x : field.K) (v : Fin 5 → F) : Prop := ∀ i : Fin 5, Word x.val[i.val]! (v i)
/-- **K adds and scales by coefficients.** Its product stands in Statement/Weigh. -/
class Quintic.Laws : Prop where
  zero : IsK field.K.ZERO 0
  default : field.K.Insts.CoreDefaultDefault.default ⦃ r => IsK r 0 ⦄
  of : ∀ {x u}, Word x u → field.K.of x ⦃ r => IsK r (Pi.single 0 u) ⦄
  scale : ∀ {a v x u}, IsK a v → Word x u → a.scale x ⦃ r => IsK r fun i => v i * u ⦄
  add : ∀ {a b v w}, IsK a v → IsK b w → field.K.Insts.CoreOpsArithAddKK.add a b ⦃ r => IsK r (v + w) ⦄
  sub : ∀ {a b v w}, IsK a v → IsK b w → field.K.Insts.CoreOpsArithSubKK.sub a b ⦃ r => IsK r (v - w) ⦄
  neg : ∀ {a v}, IsK a v → field.K.Insts.CoreOpsArithNegK.neg a ⦃ r => IsK r (-v) ⦄
  eq : ∀ {a b v w}, IsK a v → IsK b w → field.K.Insts.CoreCmpPartialEqK.eq a b ⦃ r => r = true ↔ v = w ⦄
def Quintic.Claim : Prop := Quintic.Laws

end Refine.GlazeSamples
