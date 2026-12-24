import Refine.MoulinUnaided.Statement.Wire
import Rust.Std.Bytes
/-! # The forms of M', and the mark of a share -/
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Common Rust

/-- The identifier of SHA-384, SHA-512, SHA3-384, SHA3-512 or SHAKE256 in DER, then a digest of its length. -/
def Strong (r : Bytes) : Prop := ∃ i d, r = [6, 9, 96, 134, 72, 1, 101, 3, 4, 2, i] ++ d ∧
  (i.val, d.length) ∈ [(2, 48), (3, 64), (9, 48), (10, 64), (12, 64)]
/-- M' as FIPS 204 forms it: the byte 0, a context and any bytes, or the byte 1, a context and a strong digest. -/
def Framed (m : Bytes) : Prop := ∃ (t : Fin 256) (c r : Bytes), c.length ≤ 255 ∧ m = t :: .ofNat 256 c.length :: c ++ r ∧
  (t = 0 ∨ t = 1 ∧ Strong r)
/-- The mark of C12 for the share at index i of the sharing with this key file. -/
def markOf (file : Bytes) (i : ℕ) : Bytes := 254 :: file ++ le 1 i
/-- The M' of a key file, which has 65 bytes where a session forms it. -/
def FileIs (v : alloc.vec.Vec U8) (file : Bytes) : Prop := bytes v.val = file ∧ file.length ≤ 65
end Refine.MoulinUnaided.Wire
