import Rime.BoundSessions.Proof.Game.Sessions.MassMarkBase
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting}
def rareAt (G : Setting) (L : ℕ) (y : Bytes) : Set (B L) :=
  if y.length = 202 then {o | ∃ k : Fin (pieceSets G).length, (Whole.stream o).wide (64 + 4416 * k) = 0}
  else {o | ∀ k, k.val < 32 → o k = 0}
theorem rareAt_mass {L : ℕ} (h : (pieceSets G).length ≤ 256) (l : 64 + 4416 * (pieceSets G).length ≤ L) (y : Bytes) :
    (unif (B L)).toOuterMeasure (rareAt G L y) ≤ .ofReal (1 / 2 ^ 256) := by
  unfold rareAt; split_ifs
  exacts [wide_mass h l, head_mass (by omega)]
theorem head_of {L m : ℕ} {o : B L} (h : ∀ i : Fin m, i.val < 32 → (Whole.stream o).cut 0 m i = 0) (l : 32 ≤ m) (k : Fin L)
    (hk : k.val < 32) : o k = 0 := by
  simpa [Encoding.Stream.cut, Whole.stream] using h ⟨k, by omega⟩ hk
theorem rows_parties : ∀ ρ ∈ allowed, ρ.n ≤ 8 := by decide +kernel
end Rime.BoundSessions.Model
