import Rime.Estimates.Repair.Model.Game
import Rime.Estimates.Repair.Witness.Live.Spec
/-! # Suites 7 and 11: runs of the game with the specification's checks, and a control

The runs and their limits are those of Witness.Live.Spec. They end at a response and at a win by luck. They stand at 5 of 7 and at the rows with stock pieces alone. -/
noncomputable section
namespace Rime.Estimates.Repair.Plain
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Live
/-- Key generation with a session, a repair with a session of the repaired party, and a win with a chance above 0. -/
def RunsAt (ρ : Row) (f : ℕ) : Prop := ∃ W, Fair W ρ.t f ∧ Sound W ∧ ∀ (M : Caps) c,
  (∃ l, Plays (game (M := M) (Masked.signer ρ W) c) l ∧ Keyed l ∧ Session l) ∧
  (Roomy M ρ.t → ∃ l s r k q ps m n, Ends (game (M := M) (Masked.signer ρ W) c) l s ∧ KeyedAt l r ∧
    Honest q ∧ k < M.devices ∧ Helpers ρ.t q ps ∧ (∃ x ∈ ps, Honest x.1) ∧ Live.Moved l s r k q ps m n ∧
    ∃ S sig, q ∈ S.1 ∧ sig q = n ∧ SessionOf l S sig) ∧
  ∃ A, 0 < (game (M := M) (Masked.signer ρ W) c).chance A
/-- Under pads that are zero, a helper with the check refuses and a helper without it sends. -/
def Differs : Prop := ∀ (G : Setting) (T : Signer G) (g : (z : Ora T) → z.Ans) seed gid q a ek, (∀ p, g (.h (.pad p)) = (0 : Fin G.width → Key)) →
  G.W.kem.valid ek → fixed g (Repair.give seed gid q a ek).run = .pure none ∧ ∃ x, fixed g (give seed gid q a ek).run = .pure (some x)
/-- The runs at 5 of 7 and at the rows with stock pieces, and the control. -/
def Witnessed : Prop := (∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ Hinted ρ ∧ RunsAt ρ z.2.2) ∧
  (∀ ρ ∈ rows, ρ.dist = .uniform → ∀ f < ρ.t, RunsAt ρ f) ∧ Differs
end Rime.Estimates.Repair.Plain
