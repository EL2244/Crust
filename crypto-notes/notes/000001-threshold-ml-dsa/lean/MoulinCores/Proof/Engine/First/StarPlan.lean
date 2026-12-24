import MoulinCores.Proof.Engine.First.Tau

/-! # Fixed values at loose places: the step on the left -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The functionality with fixed values at loose places, as code on its hash. -/
def starCode [Draws] (X : F.Rules C C') :
    (x : (F.setting C C').Both) → (F.setting C C').Func → Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × (F.setting C C').Func)
  | .inl c => user X.profile c | .inr c => adv X c

/-- **Loose places show uniform values.** For each caller the functionality is the mean of those with fixed values. -/
def StarLeft : Prop := ∀ (D : Draws) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C'), Given X →
  ∀ (α : Type) (A : Prog (F.setting C C').Both (Both.Ans _) α) (φ : α → ℝ≥0∞),
    mean ((func X.profile X.matching).law A) φ = mean (unif (F.Dg → F.Values)) fun τ => mean (unif (F.Dg → F.Sources × F.Values)) fun t =>
      mean (lawWith (under (ro (Setting.Hash.law _)) (@starCode _ _ _ _ (D.withTau F τ) X)) A (first t, fun _ => none)) fun r => φ r.1

end MoulinCores.Run
