import Rust.Pingo.Funs
/-! # Models by hand for the key generation of the crate pingo

The class Keys holds the calls into ML-KEM and ML-DSA-87. -/
open Aeneas Aeneas.Std Result

/-- zeroize on a pair clears both parts. -/
def Pair.Insts.ZeroizeZeroize.zeroize {A B : Type} (a : zeroize.Zeroize A) (b : zeroize.Zeroize B) (p : A × B) : Result (A × B) := do
  let x ← a.zeroize p.1
  let y ← b.zeroize p.2
  ok (x, y)

namespace pingo
class Keys extends Ext where
  kem_public : Std.Array U8 64#usize → Result (alloc.vec.Vec U8)
  kem_valid : Slice U8 → Result Bool
  encaps : Slice U8 → Std.Array U8 32#usize → Result (Option (alloc.vec.Vec U8 × zeroize.Zeroizing (Std.Array U8 32#usize)))
  decaps : Std.Array U8 64#usize → Slice U8 → Result (Option (zeroize.Zeroizing (Std.Array U8 32#usize)))
  identity : Std.Array U8 32#usize → Result (alloc.vec.Vec U8)
  sign : Std.Array U8 32#usize → Slice U8 → Slice U8 → Std.Array U8 32#usize → Result (Option (alloc.vec.Vec U8))
  verify : Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result Bool
variable [X : Keys]
def ext.kem_public := X.kem_public
def ext.kem_valid := X.kem_valid
def ext.encaps := X.encaps
def ext.decaps := X.decaps
def ext.identity := X.identity
def ext.sign := X.sign
def ext.verify := X.verify
end pingo
