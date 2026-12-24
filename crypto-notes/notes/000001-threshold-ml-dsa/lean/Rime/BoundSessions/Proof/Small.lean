import Rime.BoundSessions.Proof.Bound.SmallIdle
import Rime.BoundSessions.Proof.Bound.SmallKey
import Rime.BoundSessions.Proof.Sessions.Small
import Rime.BoundSessions.Statement.QuantumNumber
import Rime.Proof.Bound.Small
namespace Rime.BoundSessions.Bound
export Rime.Bound (chosen chosen_ok entryMasked exists_scale low_quantum row_sizes search_le)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.BoundSessions.Bound
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound
theorem sized_of (Q : Quantum) : Sized := fun _ hδ => by
  obtain ⟨κ, hκ, rfl⟩ := exists_scale hδ
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring]
  intro ρ hl W C' ld A q d h N f cap ⟨w, a, s⟩ hP c H
  obtain ⟨k, n5, -⟩ := entryMasked ρ hl
  have hN := w.2.2.2.2
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; have := (row_sizes ρ hl).1; change #C'.1 < ρ.t; omega)
  have u := Q ρ hl W C' ld chosen f chosen_ok A q d h N a s
  have b : termsMasked solvers C' chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (172 / 2 ^ 76) := whole_small hκ (low_quantum w) n5 cap
    ((Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by omega) (show ρ.K + 1 ≤ 251 by omega)).trans (by norm_num)) hN H.1 fun r hr v' L =>
    loose_small hκ L hl cap few hP (by omega) (H.2 r hr)
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 12 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by linarith only [hκ])), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by linarith only [hκ]))⟩
end Rime.BoundSessions.Bound
