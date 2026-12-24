import MoulinCores.Statement.Engine.Frame
import MoulinCores.Proof.Lift.Block

/-! # The rule that reads bits at the rounding stays in range -/
namespace MoulinCores.Run
open Common

theorem residues_amend {e : Engine} (v : e.Dealt) (ω : e.Words) : e.residues (amend v ω) = e.residues ω := by
  have t (g d) : tie (amend v ω g d) = tie (ω g d) := by
    unfold amend; split_ifs with h
    exacts [h.2, rfl]
  funext i
  simp only [Engine.residues, Engine.residue, t]
theorem lateFits : LateFits := fun _ _ ok h =>
  have g := Lift.onto_ok ok h
  { g with range := fun v v' J ξ' ω i hJ => g.range v v' J ξ' (amend v' ω) i hJ }
theorem ontoLate_inside {e : Engine} {p : Profile} {i v} : (ontoLate e p).Inside i v ↔ (e.onto p).Inside i v := Iff.rfl
theorem ontoLate_lift (e : Engine) (p : Profile) (v v' J ω i) : (ontoLate e p).lift v v' J (e.residues ω) ω i =
    e.liftOf p.r p.r₂ (amend v' ω (e.seat i).1) (e.seat i).2 (J i) (e.residues ω i + 16 * p.moved J i) :=
  if_pos (congrFun (residues_amend v' ω).symm i)

end MoulinCores.Run
