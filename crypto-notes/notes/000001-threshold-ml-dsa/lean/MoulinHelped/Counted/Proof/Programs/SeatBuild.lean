import MoulinHelped.Counted.Proof.Programs.SeatRead
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {a b m m' m'' n s β β' π : ℕ}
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
theorem evCommonAt {r : Broadcast G} {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Code} {m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 : ℕ}
    (h0 : Ev E v r.sum vals c0 m0) (h1 : Ev E v r.word vals c1 m1) (h2 : Ev E v r.list (sparse 0 vals) c2 m2) (h3 : Ev E v r.nonces (sparse (.inr 0) nonce) c3 m3) (h4 : Ev E v r.sid (sized a) c4 m4) (h5 : Ev E v r.audited audits c5 m5) (h6 : Ev E v r.rows rows c6 m6) (h7 : Ev E v r.request (opening β) c7 m7) (h8 : Ev E v r.aux (octets β) c8 m8) (h9 : Ev E v r.fast (sized b) c9 m9) :
    Ev E v r (common β) (.pair c0 (.pair c1 (.pair c2 (.pair c3 (.pair c4 (.pair c5 (.pair c6 (.pair c7 (.pair c8 (.pair c9 (.num 0)))))))))))
      (m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9 + 11) :=
  ((h0.two (h1.two (h2.two (h3.two (h4.two (h5.two (h6.two (h7.two (h8.two (h9.two evEnd)))))))))).as (by
    rintro _ ⟨_, _, rfl, g0, _, _, rfl, g1, _, _, rfl, g2, _, _, rfl, g3, _, _, rfl, g4, _, _, rfl, g5, _, _, rfl, g6, _, _, rfl, g7, _, _, rfl, g8, _, _, rfl, ⟨rfl, -⟩, rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, g0, g1, g2, g3, g4.1, g5, g6, g7, g8⟩)).le (by omega)

end MoulinHelped.Counted.Programs
