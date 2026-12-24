import Rust.Std.Types
/-! # Default and Clone of zeroize::Zeroizing -/
open Aeneas Aeneas.Std Result
/-- The default holds the default of its content. -/
def zeroize.Zeroizing.Insts.CoreDefaultDefault.default {Z : Type} (inst : core.default.Default Z) (_ : zeroize.Zeroize Z) :
    Result (zeroize.Zeroizing Z) := do
  let x ← inst.default
  ok ⟨x⟩
/-- A clone holds a clone of the content. -/
def zeroize.Zeroizing.Insts.CoreCloneClone.clone {Z : Type} (_ : zeroize.Zeroize Z) (inst : core.clone.Clone Z)
    (z : zeroize.Zeroizing Z) : Result (zeroize.Zeroizing Z) := do
  let x ← inst.clone z.val
  ok ⟨x⟩
