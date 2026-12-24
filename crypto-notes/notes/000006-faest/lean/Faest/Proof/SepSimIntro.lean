import Faest.Proof.SepDefs
/-! Statements of the form `ForBrk` from facts about an arbitrary good context. -/
namespace Faest.Sep

theorem forBrk_two {P Q R : ParamSet → Ctx → Nat → Prop} (hP : ForBrk P) (hQ : ForBrk Q)
    (h : ∀ s C a, Good C → 1 ≤ a → a < C.P.lam → P s C a → Q s C a → R s C a) : ForBrk R :=
  fun s T b o e c a h1 h2 => h _ _ a ((good s T b).withF o e c) h1 h2 (hP s T b o e c a h1 h2) (hQ s T b o e c a h1 h2)

theorem forBrk_of {P : ParamSet → Ctx → Nat → Prop} (h : ∀ s C a, Good C → 1 ≤ a → a < C.P.lam → P s C a) : ForBrk P :=
  fun s T b o e c a => h _ _ a ((good s T b).withF o e c)

end Faest.Sep
