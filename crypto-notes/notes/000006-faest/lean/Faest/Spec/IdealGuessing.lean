import Faest.Spec.IdealCipher
import Faest.Spec.QGames
/-! # A5 in the ideal-cipher model (`thm:gs-icm` of the proof paper) -/
namespace Faest

/-- `c₁` without the leaves in the subtree of node `α`. -/
def Ctx.corrOutside (C : Ctx) (α : Nat) (r : C.Key) (iv : BitVec 128) : BitVec C.P.ell :=
  let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)
  ([0, 1].flatMap fun i => ((List.range (C.P.N i)).filter fun j => !Ctx.isAnc α (C.P.pos i j)).map fun j =>
    (C.stream iv i (C.leafCommit 0 iv i (keys.getD (C.P.pos i j) 0)).1).setWidth _).foldl (· ^^^ ·) 0

/-- For all but a fraction `2^-λ` of the ciphers, every value of `c₁` has few roots, under every IV, also when a subtree is
left out. -/
def IdealUnguessable : Prop := ForSets fun s C =>
  let K : Rat := if !C.P.em then 2 ^ 20 - 1 else if s = .em128f then 2 ^ 12 - 1 else 2 ^ 14 - 1
  ∃ bad : C.Ciph → Bool, icm (fun E => if bad E then 1 else 0) ≤ 1 / 2 ^ C.P.lam ∧ ∀ E, bad E = false →
    (C.withE E).Unguessable (K / 2 ^ C.P.lam) ∧ ∀ α > 0, ∀ iv c,
      ((Prog.bits C.P.lam).bind fun r => .pure ((C.withE E).corrOutside α r iv == c)).prob ≤ K / 2 ^ C.P.lam

end Faest
