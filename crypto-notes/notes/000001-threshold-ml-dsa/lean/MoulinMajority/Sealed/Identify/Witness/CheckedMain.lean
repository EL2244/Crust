import MoulinMajority.Sealed.Identify.Witness.CheckedStatement
import MoulinMajority.Sealed.Identify.Witness.SeatRun
/-! # The witnesses for checked batches -/
namespace MoulinMajority.Sealed.Identify.Witness
open Classical Function MoulinMajority.Witness
theorem seated_run_checked : ChecksOut := by
  obtain ⟨F, rd, a, z, o, -, quiet, reads, told, y, play, bud, t, c, p, part, got, lg, fm, -, -, -, -, -, -, ck⟩ := seat_run (fun _ => rfl) phased_fine
  exact ⟨trio 1, F, rd, a, z, o, trio_ok 1, rfl, rfl, quiet, reads, told, y, play, bud, t, c, p, part, [], _, lg, ck, fm.1.2.1 0 (List.mem_singleton.2 rfl)⟩
theorem output_can_fail : FalseOutput := fun G d h x τ u v => by
  have no {a : Moulin.Fp} (e : (x (.cross τ) 0).1 = a) (e' : (update x (.cross τ) (x (.cross τ) + 1) (.cross τ) 0).1 = a) : False := by
    rw [update_self, ← e] at e'
    exact one_ne_zero (add_eq_left.1 e')
  unfold CheckedOn at u v
  dsimp only at u v
  split_ifs at u v
  · obtain ⟨-, y, hy, -, g⟩ := u
    obtain ⟨-, y', hy', -, g'⟩ := v
    cases hy.symm.trans hy'
    exact no (g (.cross τ) nofun nofun nofun 0) (g' (.cross τ) nofun nofun nofun 0)
  · exact no (u.2 (.cross τ) nofun nofun nofun 0) (v.2 (.cross τ) nofun nofun nofun 0)
end MoulinMajority.Sealed.Identify.Witness
