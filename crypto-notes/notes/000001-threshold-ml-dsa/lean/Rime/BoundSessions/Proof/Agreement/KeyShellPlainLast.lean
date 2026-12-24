import Rime.BoundSessions.Proof.Agreement.KeyShellInvLast
import Rime.BoundSessions.Proof.Agreement.OldKeyShellInvLast
import Rime.BoundSessions.Proof.Agreement.OldKeyShellPlainLast
import Rime.BoundSessions.Proof.KeyGeneration.ShellPlainLast
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Shell.Pl W claim text)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.Keygen.Shell (calmO_bind calmO_discard)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Event Pl calm_check calm_claim calm_text eval_check eval_plainly groupOf mark noDraw_logged noDraw_upper once plainly reads run run_then)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell.On
export Rime.Keygen.Shell.On (ev)
end Rime.BoundSessions.Agreement.Keygen.Shell.On
namespace Rime.BoundSessions.Agreement.Keygen.Shell.Pl
export Rime.BoundSessions.Keygen.Shell.Pl (apart_sub pub_check run_claim run_hit run_text)
end Rime.BoundSessions.Agreement.Keygen.Shell.Pl
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Agreement.Keygen.Shell.On
variable {G : Setting} {T : Signer G}
theorem lasts : Lasts := by
  intro G T c C' ld w g r f S t fit _ hI hC
  rw [fixed_eval g (noDraw_map _ (noDraw_logged (still_ending ..) _)), eval_map]
  by_cases k : Event r (ended g c f S).1 S.1 ∧ Apart mark (ended g c f S).2
  swap
  · unfold ended at k; rw [decide_eq_false k]; simp
  obtain ⟨F, e1, e2, e3⟩ := fine_of_event hI k.1 k.2
  obtain ⟨ev, ap⟩ := k
  have rr : r ≠ G.W.qG := fun a => hC.once (by rw [Event, if_pos a] at ev; exact ev.1)
  rw [Event, if_neg rr] at ev
  obtain ⟨w1, w2, -, m, hm, gid, hg, V, P, b, s⟩ := ev
  obtain ⟨-, p, hp, ck, k, hd⟩ := ended_win hI w1 w2 ap
  cases k.symm.trans hg
  obtain ⟨R, hR, _, u⟩ := run_hit fit hI hC hp (apart_sub ap (ended_inv hI c f).2.log) hd hm s
  obtain ⟨k1, k2, -⟩ := run_claim fit hI hC hp e1 e2 e3 hd hR u
  have v : run g C' ld (OptionT.run (do
      let p ← OptionT.mk (pure t.1.params); let x ← text G.W.h 0 (check p f.recoveryData)
      discard (OptionT.mk (pure (← claim t.1 f.recoveryData x))); pure (f.ctx, f.msg, f.first, f.second) : W T _)) t.2 =
      (some (f.ctx, f.msg, f.first, f.second), { t.2 with group := some (groupOf (plainly g) p f.recoveryData) }) := by
    rw [run_then g C' ld (a := p) (b' := t.2) (by rw [hC.params, hp]; rfl), run_then g C' ld ((run_text (pub_check p f.recoveryData) G.W.h _).trans
      (by rw [eval_check, if_pos (by exact ck)])), run_then g C' ld (by exact k1)]
    rfl
  rw [fixed_bind, fixed_eval g (noDraw_upper C' ld (by
    exact calmO_bind trivial fun _ => calmO_bind (calm_text (calm_check ..)) fun _ =>
      calmO_bind (calm_claim ..) fun _ => calmO_bind (calmO_discard trivial) fun _ => trivial) _), PMF.pure_bind]
  unfold run at v
  rw [v]
  simp only [boxed, Game.on, raise_lower, hC.won, hC.lost, Bool.false_eq_true, if_false]
  rw [fixed_eval g (still_verdict (fun _ => noDraw_call _) ..), k2]
  rw [ended, eval_logger] at w1
  simp only [ending, eval_bind, eval_pure, eval_plainly, last_eq, hp, Option.elim_some, eval_check, if_pos ck] at w1
  refine (PMF.coe_le_one ..).trans (le_of_eq ?_)
  exact ((congrArg (fun x => PMF.pure x true) ((eval_verdict (by exact fun _ => rfl) ..).trans w1)).trans (PMF.pure_apply_self _)).symm
end Rime.BoundSessions.Agreement.Keygen.Shell.Pl
