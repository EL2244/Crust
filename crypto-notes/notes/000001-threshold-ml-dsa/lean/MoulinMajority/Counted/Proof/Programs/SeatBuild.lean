import MoulinMajority.Counted.Proof.Programs.SeatTask
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val}
variable {t : Task G}

variable (G)
variable {G}

theorem evOwn {o : PartyState G} {c0 c1 c2 : Code} {m0 m1 m2 : ℕ}
    (h0 : Ev E v o.streams (atSeats t arcs) c0 m0) (h1 : Ev E v o.received (sides (fits (2 ^ 39) (atSeats t vals))) c1 m1) (h2 : Ev E v o.dither diths c2 m2) :
    Ev E v o (own t) (.pair c0 (.pair c1 (.pair c2 (.num 0))))
      (m0 + m1 + m2 + 4) :=
  ((h0.two (h1.two (h2.two evEnd))).as (by
    rintro _ ⟨_, _, rfl, g0, _, _, rfl, g1, _, _, rfl, g2, rfl⟩
    exact ⟨_, _, _, rfl, g0, g1, g2⟩)).le (by omega)

end MoulinMajority.Counted.Programs
