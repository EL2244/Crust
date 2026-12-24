import Refine.MoulinUnaided.Statement.Forms
import Refine.MoulinUnaided.Proof.CoreBytes
import Refine.MoulinUnaided.Proof.Bytes
import Rust.Std.Spec
/-! # The four lemmas of Proof/CoreBytes that residues use

They are those of CoreBytes, under this namespace. -/
noncomputable section
namespace Refine.MoulinUnaided.Ring.Pack
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Wire
variable [X : moulin_unaided.Ext]
def Fine (f : Form) : Prop :=
  f.count * f.bits + 64 ≤ Usize.max ∧ f.bits ≤ 128 ∧ (f.modulus ≠ 0 → f.bits ≤ 62 ∧ f.modulus ≤ 2 ^ f.bits)
theorem vector_len {v : pack.Vector} (h : v.count.val * v.bits.val ≤ Usize.max) :
    pack.Vector.len v ⦃ r => r.val = (formOf v).len ⦄ := Wire.vector_len h
theorem len_spec {l : Slice pack.Vector} (h : ∀ f ∈ formsOf l.val, f.count * f.bits ≤ Usize.max)
    (h' : len (formsOf l.val) ≤ Usize.max) : pack.len l ⦃ r => r.val = len (formsOf l.val) ⦄ := Wire.len_spec h h'
theorem read_words {v : pack.Vector} (h : Fine (formOf v)) (hb : v.bits.val ≤ 64) {y : Slice U8}
    (hy : y.val.length = (formOf v).len) : pack.Vector.read_words v y ⦃ r => nats r.val = (formOf v).read (bytes y.val) ⦄ :=
  Wire.read_words h hb hy
theorem write_words {v : pack.Vector} (h : Fine (formOf v)) (hb : v.bits.val ≤ 64) (out : alloc.vec.Vec U8) {x : Slice U64}
    (hn : x.val.length = v.count.val) (hx : ∀ a ∈ nats x.val, a < 2 ^ v.bits.val)
    (room : out.val.length + (formOf v).len ≤ Usize.max) :
    pack.Vector.write_words v out x ⦃ r => bytes r.val = bytes out.val ++ Wire.pack v.bits.val (nats x.val) ⦄ :=
  Wire.write_words h hb out hn hx room
end Refine.MoulinUnaided.Ring.Pack
