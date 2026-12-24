import SeedEngine.Statement.Rules

/-! # Sides of ties in other slots -/
noncomputable section
namespace SeedEngine.Witness
open Setting

variable {G : Setting} [G.Chosen]

/-- The program with the side of each tie `ι` in the slot `f ι`. -/
def reslot (P : G.Program) (f : G.Ties → G.σ) : G.Program := { P with side := fun ι => { P.side ι with slot := f ι } }

theorem reslot_run (P : G.Program) (f : G.Ties → G.σ) (h x named) : ∀ r, (reslot P f).run h x named r = P.run h x named r
  | 0 => rfl
  | r + 1 => by
    funext p
    simp only [Program.run, reslot_run P f h x named r]
    rfl

/-- **Sides may stand in any slots.** Let each dealer run all sums, and let no side read a carried wire. Then a program that meets all
rules still meets them with the side of each tie in any slot. -/
theorem good_reslot {P : G.Program} {M : G.Matching} {X : G.Profile} (g : P.Good M X) (all : P.under = fun _ _ => True)
    (plain : ∀ ι s c e, (P.side ι).carried s c e = none) (f : G.Ties → G.σ) :
    (reslot P f).Good M X ∧ ∀ ι, ((reslot P f).side ι).slot = f ι := by
  refine ⟨{ g with
    shape := { g.shape with
      sides := fun ι => ⟨fun s c e h => ?_, fun s l e h => ((g.shape.sides ι).2 s l e h).1.elim⟩
      unused := fun l _ b => absurd b (Program.dealing_all (P := reslot P f) all l _) }
    cancels := fun h h' x named r => ?_ }, fun _ => rfl⟩
  · have : ((P.side ι).carried s c e).isSome := h
    simp [plain] at this
  · simp only [reslot_run]
    exact g.cancels h h' x named r

end SeedEngine.Witness
