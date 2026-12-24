import Rime.BoundSessions.Proof.Game.Plan
import Rime.BoundSessions.Proof.Game.Sessions.KeyBase
import Rime.BoundSessions.Witness.InnerControls.KeyBase
namespace Rime.BoundSessions.Live
export Rime.Live (Sound)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Sound)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Key

end Rime.BoundSessions.Model.Key
noncomputable section
namespace Rime.BoundSessions.Model.Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Control
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))

abbrev up {β : Type} (x : _root_.Rime.BoundSessions.Model.Message ρ W × β) : Option (_root_.Rime.BoundSessions.Model.Message ρ W) × β := (some x.1, x.2)
abbrev dn {β : Type} (x : BoundSessions.Message (setting ρ W) × β) : Option (_root_.Rime.BoundSessions.Model.Message ρ W) × β := (_root_.Rime.BoundSessions.Model.seen x.1, x.2)

theorem val_sign (c m r) : Live.val g (identitySign seed c m r) = W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r := by
  simp only [identitySign, val_bind, val_H, Option.bind_some, val_need]
theorem val_hostSign (h : Sound W) (c m r) : Live.val g (BoundSessions.identitySign seed c m r) = Live.val g (identitySign seed c m r) := by
  simp only [val_sign, BoundSessions.identitySign, val_bind, val_H, Option.bind_some, val_need]
  cases e : W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r with
  | none => rfl
  | some s => simp only [Option.bind_some, val_test, val_pure]; rw [if_pos (h _ _ _ _ _ e)]; rfl
theorem sure_sign (c m r) : Sure (identitySign (W := W) seed c m r) := (Sure.H _).bind fun _ => Sure.need _
set_option maxHeartbeats 1000000 in
attribute [local irreducible] Sure in
theorem sure_round (x a r) : Sure (round x p seed i a r) := by
  cases a <;> cases r <;> unfold round <;>
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_keyId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view .. | exact sure_sign .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | apply Sure.map | intro _ | split
theorem round1_eq : up <$> round1 p seed i = dn <$> start (T := signer ρ W) p seed i := by
  simp only [round1, start, _root_.map_bind, LawfulApplicative.map_pure]; rfl
theorem step_one (h : Sound W) (run rs mine e) : (Live.val g (round ⟨true, true⟩ p seed i (.one run rs mine) (.one e))).map up =
    (Live.val g (Run.step p seed i (.one run rs mine) (.one e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_hostSign g seed h, if_true, Option.map_bind, val_pure,
    comp_def, Option.map_some]
  rfl
theorem step_four (h : Sound W) (run rs V₂ V₃ rho sid e₃ ps got mine e) :
    (Live.val g (round ⟨true, true⟩ p seed i (.four run rs V₂ V₃ rho sid e₃ ps got mine) (.four e))).map up =
    (Live.val g (Run.step p seed i (.four run rs V₂ V₃ rho sid e₃ ps got mine) (.four e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_hostSign g seed h, if_true, Option.map_bind, val_pure,
    comp_def, Option.map_some,
    forall_const]
  iterate 5 refine bind_eq rfl fun _ => ?_
  refine bind_eq ?_ fun _ => rfl
  congr 2; funext C; cases dealer C <;> rfl
end Rime.BoundSessions.Model.Key
