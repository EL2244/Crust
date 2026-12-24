import MoulinCores.Proof.Late.Sound

/-! # The three simulations, and how they join -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly

/-- The flat vault is the code on cells, with each secret drawn where the vault draws it. -/
def Links : Prop := ∀ (p : Profile) (N : Counts) (key : Key), KeyTest key.2.1 →
  Under (flat (p := p) N key) ({}, {}) (onCells N key false atBirth atLastEntry) ({}, fun _ => none)
/-- The arc and the masked number take the place of the dither and of the hidden piece. -/
def Swaps : Prop := ∀ (p : Profile) (N : Counts) (key : Key),
  Under (onCells (p := p) N key false (atMessage .dit) never) ({}, fun _ => none)
    (onCells N key true (atMessage .arc) never) ({}, fun _ => none)
/-- Openings are uniform, and only the verdict reads secrets. -/
def Blinds : Prop := ∀ (p : Profile) (N : Counts) (key : Key), p.Ok → size key.2.2 ≤ 4 →
  Under (onCells (p := p) N key true atRounding never) ({}, fun _ => none) (blindWith N key.pub (lateTest key)) ({}, 0)

theorem joined (a : Links) (b : Swaps) (c : Blinds) : StepLate := fun p N key ok good =>
  ((a p N key good.2.2.2).trans ((onCells_under N key _ _ _ _ _ _ _).trans ((b p N key).trans
    ((onCells_under N key _ _ _ _ _ _ _).trans (c p N key ok good.2.2.1))))).bounded

end MoulinCores.Late
