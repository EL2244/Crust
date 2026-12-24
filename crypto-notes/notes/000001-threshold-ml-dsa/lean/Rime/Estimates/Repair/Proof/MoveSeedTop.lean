import Rime.Estimates.Repair.Proof.MoveSeedLate
import Rime.Estimates.Repair.Proof.MoveSeedOpenTop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable [M : Caps]
theorem seeds_of (tl : Tools) (ho : Opens) : Seeds := by
  intro G T c C' ld w A v N fit hv hN
  have : ∀ x, Countable (Use.Ans G x) := fun x => by rcases x with (_ | _ | _ | _) | ⟨_, _ | _⟩ <;> infer_instance
  have : Nonempty (toKeyed T c).σ := ⟨start₀ fun _ => none⟩
  have cardH : Fintype.card (Hand G) = G.n + M.devices := by simp [Hand]
  have h := tl.keyed Key (Hand G) (Use G) (Use.Ans G) (may G) Use.law (G.n + M.devices) ((toKeyed T c).run A)
    (v.under (fun k => max k 1) (Keygen.work G w * (N + 2))) (fun _ => by simp [cardH]) (by
      convert (tl.passes _ _ _ _ _ _ _ _ (toKeyed T c) _ _ _ (keyed_profile c)).1 ‹_› A v _
        ((tl.owns _ _ _ _ _ _ _ _ (toKeyed T c) _ _ A N hN).1 _ _ (keyed_steps fit c _)) hv using 1
      funext x; cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [early_eq tl, late_eq tl, ho G T c A fit.count, flat_chance] at h
  simp only [card, cardH, Gains.under, max_self, one_mul, zero_add, Nat.cast_add] at h
  simpa [Keygen.Hop, Keygen.calls, Nat.cast_add] using h
end Rime.Estimates.Repair.Moves.Seed
namespace Rime.Estimates.Repair.Moves
variable [M : Caps]
theorem seeds (tl : Tools) : Seeds := Seed.seeds_of tl fun _ _ c A hc => Seed.Open.opens_eq hc c A
end Rime.Estimates.Repair.Moves
