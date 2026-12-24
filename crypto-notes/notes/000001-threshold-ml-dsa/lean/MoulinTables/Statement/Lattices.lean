import MoulinTables.Statement.Two.Claims
import Common.Ladder.Statement.Forgery

/-! # Frazil: from key-only forgery to the lattice problems

The end term of both theorems is key-only forgery with all of `t` given. Here it is bounded by ML-DSA-65's own MLWE and by SelfTargetMSIS in the form with two
calls of the hash, at written solvers that run the forger once. Running time and the calls of the solvers are not counted. The step to the published
form of SelfTargetMSIS is in `Published`. It adds under `1.001 · 2^-128` at `2^128` calls and `2^100` signing moves, far above the floor of rows 2 and 2f. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Common.Ladder Finset
open MoulinCores (bits)

/-- The advantages of the two solvers around a forger, with the term for collisions. -/
def latticeTerm (B : Public → P (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.mlwe65 (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The bounds in numbers end in the lattice problems,** in three rounds and in two. -/
def ToLattices : Prop :=
  (∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
    p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
    Pr (game C C' Q A) ≤ floor Q h m + 2 ^ (0.19 + a / 256) * max (latticeTerm (forger C C' Q A) h m) (bits a)) ∧
  ∀ (p : Two.Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Two.Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
    p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
    Pr (Two.game C C' Q A) ≤ p.row.floor Q h m + 2 ^ (0.21 + a / 256) * max (latticeTerm (Two.forger C C' Q A) h m) (bits a)

end MoulinTables
