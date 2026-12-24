import Graupel.Flat.Proof.Agree.HostQuiet
import Graupel.Flat.Proof.Agree.HostSend
import Graupel.Flat.Proof.Agree.Run
/-! # Flat Graupel, from pads to sums: the hop from the invariant -/
noncomputable section
namespace Graupel.Flat.Agree
open Ground

theorem Ground.sim {E : Evaluator} {G : Ground E} {w : World E} : ∀ x, G.Ready w x → G.Sim w x
  | .ora z, _ => sim_ora z
  | .hash y, _ => sim_hash y
  | .coin .., a => sim_coin a
  | .reveal .., a => sim_reveal a
  | .test .., _ => sim_test _ _ _ _
  | .fix .., a => sim_fix a
  | .opens .., a => sim_opens a
  | .tell .., a => sim_tell a
  | .close .., a => sim_close a
theorem agrees_of (start : ∀ E (G : Ground E), G.Inv Ground.start)
    (kept : ∀ E (G : Ground E) w x, G.Inv w → G.Allows w x → G.Kept w x) : Agrees :=
  agrees_with start fun E G w x z a => ⟨sim x (kept E G w x z a).1, kept E G w x z a⟩
end Graupel.Flat.Agree
