import Refine.MoulinCore.Statement.Readings.Codes
import Refine.MoulinCore.Statement.Readings.Streams
open Moulin.Proof.Nonce MoulinMajority
/-! # Claims on further calls: the field of degree 3, words as bits, single Gaussian draws and Sylvester's matrix -/
noncomputable section
namespace Refine.MoulinCore
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_core Refine.Moulin Refine.Moulin.Bits Finset
open _root_.Moulin (Fp)

/-- The element x holds the values a, b and c, of 1, Z and Z^2. -/
def Three (x : field.F3) (a b c : Fp) : Prop := ∃ u v w, x.val = [u, v, w] ∧ Fp1 u a ∧ Fp1 v b ∧ Fp1 w c
/-- F3 computes in F_P[Z]/(Z^3 - 7). -/
structure Cubic : Prop where
  constants : Three field.F3.ZERO 0 0 0 ∧ field.F3.ONE ⦃ r => Three r 1 0 0 ⦄ ∧ ∀ s t, Fp1 s t → field.F3.of s ⦃ r => Three r t 0 0 ⦄
  one : ∀ x a b c s t, Three x a b c → Fp1 s t → field.F3.Insts.CoreOpsArithNegF3.neg x ⦃ r => Three r (-a) (-b) (-c) ⦄ ∧
    field.F3.scale x s ⦃ r => Three r (a * t) (b * t) (c * t) ⦄
  two : ∀ x a b c y d e f, Three x a b c → Three y d e f →
    field.F3.Insts.CoreOpsArithAddF3F3.add x y ⦃ r => Three r (a + d) (b + e) (c + f) ⦄ ∧
    field.F3.Insts.CoreOpsArithSubF3F3.sub x y ⦃ r => Three r (a - d) (b - e) (c - f) ⦄ ∧
    field.F3.Insts.CoreOpsArithMulF3F3.mul x y ⦃ r => Three r (a * d + 7 * (b * f + c * e)) (a * e + b * d + 7 * (c * f)) (a * f + b * e + c * d) ⦄

/-- Words of up to 64 bits, and of 65 to 128 bits, are written and read as values are. -/
structure Words : Prop where
  write : ∀ (v : pack.Vector) out (x : Slice U64), v.bits.val ≤ 64 → x.val.length = v.count.val → (∀ y ∈ nats x.val, y < 2 ^ v.bits.val) →
    v.count.val * v.bits.val ≤ Usize.max → out.val.length + lenOf v ≤ Usize.max →
    v.write_words out x ⦃ r => bytes r.val = bytes out.val ++ wrote v.bits.val (nats x.val) ⦄
  read : ∀ (v : pack.Vector) y, v.bits.val ≤ 64 → lenOf v ≤ y.val.length → v.count.val * v.bits.val + 64 ≤ Usize.max →
    v.read_words y ⦃ r => nats r.val = taken v.bits.val v.count.val (bytes y.val) ⦄
  writeWide : ∀ (v : pack.Vector) out (x : Slice U128), 64 < v.bits.val → v.bits.val ≤ 128 → x.val.length = v.count.val →
    (∀ y ∈ nats x.val, y < 2 ^ v.bits.val) → v.count.val * v.bits.val ≤ Usize.max → out.val.length + lenOf v ≤ Usize.max →
    v.write_wide out x ⦃ r => bytes r.val = bytes out.val ++ wrote v.bits.val (nats x.val) ⦄
  readWide : ∀ (v : pack.Vector) y, 64 < v.bits.val → v.bits.val ≤ 128 → lenOf v ≤ y.val.length →
    v.count.val * v.bits.val + 64 ≤ Usize.max → v.read_wide y ⦃ r => nats r.val = taken v.bits.val v.count.val (bytes y.val) ⦄
  integers : ∀ n b, pack.Vector.integers n b = ok ⟨n, b, 0#u64⟩

/-- 256 plus or minus the count of entries of the table above x / 2, by the last bit of x. -/
def drawFrom (table : ℕ → ℕ) (x : ℕ) : ℕ := let size := #{k ∈ Icc 1 155 | x / 2 < table k}; if x % 2 = 1 then 256 - size else 256 + size
/-- Call number n of next, from 0, gives draw n of each of the four lanes. At reads the state between two calls. -/
def Scans {S : Type} (new : hash.Four → Result S) (next : S → Result (Array U64 4#usize × S)) (table : ℕ → ℕ) : Prop :=
  ∃ At : S → (ℕ → Xof) → ℕ → Prop, (∀ f, new f ⦃ s => At s f.lanes 0 ⦄) ∧ ∀ s t n, At s t n →
    next s ⦃ r => At r.2 t (n + 1) ∧ ∀ j < 4, (r.1.val[j]!).val = drawFrom table (Scan.drawAt t j n) ⦄
/-- The scans of the base Gaussian and of the small one, whose table is the crate's, and the two factors of the Hadamard
matrix on integers of at most 43 bits. -/
structure Singles (X : moulin_core.Ext) : Prop where
  wide : Scans gauss.scan.Scan.new gauss.scan.Scan.next Run.gaTab
  small : Scans gauss.scan.SmallScan.new gauss.scan.SmallScan.next fun k => (nats gauss.tables.SMALL.val).getD (k - 1) 0
  paley : hadamard.PAL ⦃ r => ∀ a < 44, ints r.val[a]!.val = (List.range 44).map (Pal a) ⦄
  sylvester : ∀ (x : Slice I64) n (f : ℕ → ℤ), 0 < n → ints x.val = (List.range (256 * n)).map f → (∀ i < 256 * n, |f i| ≤ 2 ^ 43) →
    hadamard.sylvester x ⦃ r => ints r.val = (List.range (256 * n)).map fun k =>
      ∑ j ∈ range 256, (if pop (k % 256 &&& j) 8 % 2 = 0 then 1 else -1) * f (256 * (k / 256) + j) ⦄
/-- A draw key is the next 64 bytes of a stream, and it is empty if a half is zero. The sponge of stream j of vector number n gives G on the key,
the word and 4 n + j, and wide draws from these four outputs. The claim fixes neither the bytes that a stream holds nor its place among them. -/
structure Keys (X : moulin_core.Ext) : Prop where
  fresh : ∀ s t, StreamIs s t → gauss.key.DrawKey.fresh s ⦃ key => bytes (show alloc.vec.Vec U8 from key).val = t.first 64 ⦄
  empty : ∀ key, (show alloc.vec.Vec U8 from key).val.length = 64 → gauss.key.DrawKey.empty key ⦃ b =>
    let x := bytes (show alloc.vec.Vec U8 from key).val; (b = true ↔ x.take 32 = List.replicate 32 0 ∨ x.drop 32 = List.replicate 32 0) ⦄
  wide : ∀ key word (n : Usize), n.val < 2 ^ 14 → ∀ t : ℕ → Xof, t = (fun j => X.g (text "moulin-core/draw")
      (encoded [bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, _root_.Rust.le 2 (4 * n.val + j)])) →
    (∀ j : Usize, j.val < 4 → gauss.stream key word n j ⦃ s => s.sponge.place = 136 ∧ s.sponge.out = t j.val ⦄) ∧
    ∀ law (count : Usize), law.draws.val ≤ 20 → (Draw.weightsOf law).sum * 155 < 2 ^ 62 → count.val ≤ 2 ^ 27 →
      gauss.wide key word n law count ⦃ v => ints (show alloc.vec.Vec I128 from v).val =
        (List.range count.val).map (Draw.gaOf t (Draw.weightsOf law)) ⦄
end Refine.MoulinCore
