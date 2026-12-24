import Refine.Frazil.Statement.Commit
import MoulinTables.Statement.Sampled
/-! # The rows of the crate as profiles of the model

The bounds of MoulinTables hold for profiles in bounds (Profile.Ok). This file reads a row of the crate as such a profile, with the holders, panels, seeds and chains that the code uses. It joins
parameters, and no bound is carried to the code. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)

/-- The chains of the noise. -/
def chainsOf (p : Profile) : MoulinTables.Chains := ⟨noiseChain p 0, noiseChain p 1⟩
/-- The holders in a set. -/
def holdersIn (p : Profile) (U : ℕ) : Finset (Fin p.n.val) := {j | U.testBit j.val}
/-- The profile of the model. All holders prepare. The attempt a has the number `index a` in its batch, and the place i of part b lies in the piece `piece b i`. -/
def modelOf (p : Profile) (index : ℕ → ℕ) (piece : ℕ → ℕ → ℕ) : MoulinTables.Profile where
  N := p.n.val
  f := p.f.val
  T := p.t.val
  T₁ := panelSize p 0
  T₂ := panelSize p 1
  seeds := known p
  preparers := Finset.univ
  wide a i := holdersIn p (panel p 0 (index a) (piece 0 i.val))
  narrow a i := holdersIn p (panel p 1 (index a) (piece 1 i.val))
  dev := MoulinTables.devs (rowOf p).n (chainsOf p)
  rank := Moulin.ranked

/-- **Each row on all sets is a profile in bounds,** off the robust form and the lever (H): the eleven rows of specs/frazil.md and the four further rows on all sets, in both forms. The
chains fit, 2f + 1 ≤ T, and there is one seed for each set of f holders, as the games on messages and on the engine ask. -/
def Profiled : Prop := ∀ p, Tabled p → p.firm = false → p.seeds = .All → ¬ Pulls p 1 → ∀ index piece, let m := modelOf p index piece
  MoulinTables.ChainsFit (chainsOf p) ∧ 2 * m.f + 1 ≤ m.T ∧ m.seeds + 1 = m.N.choose m.f ∧
  if Three p then m.Ok ∧ m.dev = MoulinTables.devs 17 (chainsOf p) else MoulinTables.Two.Profile.Ok ⟨m, rowOf p, p.last.val⟩

end Refine.Frazil
