import Potluck.Spec.Levels
/-! # What the numerical hypotheses ask. The proofs are in `Potluck/LevelsValues.lean`. -/
namespace Faest

/-- The hypotheses restrict a reduction only through the value at the resources that it keeps to: they hold once that value
is 1. -/
def OnlyValues : Prop := ∀ (C : Ctx) (V : Values) (t n : Nat),
  (∀ B : Prog C.TreeSig Bool, (∀ j, B.AtMost C.isTree j → 1 ≤ V.tree t j) → C.HidingLe V .tree t B) ∧
  (∀ B : Prog C.TreeSig Bool, let Within (f : Nat → Rat) := ∀ l j, C.MuBounded (C.muAdv B l) j C.muBlocks → 1 ≤ f (C.work t j)
    (Within V.mu → C.HidingLe V .mu t B) ∧ (Within V.prp → C.HidingLe V .prp t B)) ∧
  (∀ S (tested : PK C.P → Prog S (List C.Key)) I p,
    (∀ k, (∀ pk, (tested pk).Always (·.length ≤ k)) → 1 ≤ V.ow (p + k)) → C.OwLe V p tested I) ∧
  (∀ strong B D, (C.P.em = true → 1 ≤ V.inj (C.work t n)) →
    (strong = true → ∀ j, D.AtMost C.isSprNew j → 1 ≤ V.spr (C.work t j) j) → C.BindingLe V strong t n B D) ∧
  let one : Values := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ _ => 1⟩
  ∀ m strong, (∀ A, C.Generic one m strong A t n) ∧ ∀ A, C.PreGeneric one m strong A t n

/-- The values of `app:generic` are at least the ideal-cipher bounds. For A0 this holds up to a factor `1 + 2^-10` and, for
FAEST-EM, only for `p ≤ 2^(λ-12)`. -/
def GenericAbove : Prop := ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (t n p : Nat),
  let C := faest s T skWithX
  C.ideal.tree t n ≤ C.generic.tree t n ∧ C.ideal.spr (C.work t n) n ≤ C.generic.spr (C.work t n) n ∧
  C.ideal.prp p ≤ C.generic.prp p ∧ (C.W ≤ p → 4 * p ≤ 2 ^ C.P.lam → C.ideal.inj p ≤ C.generic.inj p) ∧
  ((C.P.em = true → 2 ^ 12 * p ≤ 2 ^ C.P.lam) → C.ideal.ow p ≤ (1 + 1 / 2 ^ 10) * C.generic.ow p)

end Faest
