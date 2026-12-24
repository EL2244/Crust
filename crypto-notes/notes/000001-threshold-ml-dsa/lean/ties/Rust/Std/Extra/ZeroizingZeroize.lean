import Rust.Std.Funs
/-! # zeroize on zeroize::Zeroizing -/
open Aeneas Aeneas.Std Result
/-- zeroize on Zeroizing clears the content. -/
def zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize {Z : Type} (inst : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    Result (zeroize.Zeroizing Z) := do
  let y ← inst.zeroize x.val
  ok ⟨y⟩
