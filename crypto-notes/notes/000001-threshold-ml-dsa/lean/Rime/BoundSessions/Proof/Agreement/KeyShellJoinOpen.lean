import Rime.BoundSessions.Proof.Agreement.KeyShellJoinVal
import Rime.BoundSessions.Proof.KeyGeneration.ShellJoinOpen
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Up W route serve text)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.Keygen.Shell (calm_bind calm_each mem_fixed)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Keeps Twice alive begin calm_H calm_text mineOf noDraw_logged noDraw_upper opening reads refuse_some run run_bind run_call run_each run_getD run_pure serve watch)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G)
theorem opens (k : Keeps) : Opens := by
  intro G T c C' ld w g r F F' fit h
  have n : NoDraw (opening T) := noDraw_map _ (noDraw_each fun i => by split; exacts [noDraw_call _, trivial])
  have n' := noDraw_logged n []
  have i := (k G T C' ld w g fit).1 _ (by rw [fixed_eval g n']; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  rw [fixed_eval g (noDraw_map _ n'), avg_pure, fixed_bind, avg_bind, ← avg_const (fixed g (raise ((boxed C' ld 0 T c).first ()))) (F _)]
  refine avg_le_avg fun y hy => ?_
  have e : Leaves (fun y : Unit × Box' T => ∃ a b c, y.2 = ⟨a, b, c, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none,
      fun _ _ => none, [], [], [], none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩)
      (raise ((boxed C' ld 0 T c).first ())) := fun x => ⟨_, _, _, rfl⟩
  obtain ⟨a, b, d, e⟩ := mem_fixed g e y hy
  have q (i : Party G) : run g C' ld (if Honest i then (text (T := T) i 0 (H (.identity 0))).run else pure none) y.2 =
      (if Honest i then some (g (.inr (.seed i .host))) else none, y.2) := by
    split
    · refine (run_bind g C' ld (route i 0 (.h (.identity 0))) _ _).trans ?_
      rw [show run g C' ld (route i 0 (.h (.identity 0))) y.2 = (g (.inr (.seed i .host)), y.2) from
        run_getD g C' ld ((run_call g C' ld (.own i .host) _).trans (refuse_some g C' ld (x := .own i .host) (by simp [e]) (by simp [e]) rfl))]
      rfl
    · rfl
  refine le_trans ?main (le_of_eq ((congrArg (avg · F') (fixed_eval g (noDraw_map _ (noDraw_upper C' ld ?calm _)))).trans
    ((avg_pure ..).trans (congrArg F' (eval_map ..)))).symm)
  case calm => exact calm_bind (calm_each fun i => by split; exacts [calm_text (calm_H _), trivial]) fun _ => trivial
  rw [eval_map]
  have z := run_bind g C' ld (each G.n fun i => if Honest i then (text (T := T) i 0 (H (.identity 0))).run else pure none) (fun xi =>
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, (⟨vk, none, [], [], [], none, none, [], fun _ => T.empty, []⟩ : Up T))) y.2
  rw [run_each g C' ld q, run_pure] at z
  refine le_trans ?_ (le_of_eq (congrArg (fun z : (_ × Up T) × Box' T => F' (z.1.1, z.1.2, z.2)) z).symm)
  dsimp only
  have v : (Hop.eval g ((opening T).serve (logger watch) [])).1 = begin fun i => (G.W.identity.gen (g (.inr (.seed i .host)))).1 := by
    rw [eval_logger, opening, eval_map, eval_each]
    dsimp only
    refine congrArg begin (funext fun i => ?_)
    rw [if_pos i.2]; rfl
  have u : (begin (T := T) fun i => (G.W.identity.gen (g (.inr (.seed i .host)))).1).1 =
      fun i => (if Honest i then some (g (.inr (.seed i .host))) else none : Option Key).map fun x => (G.W.identity.gen x).1 := by
    funext i; simp only [begin]; split <;> rfl
  rw [v] at i ⊢
  rw [← u]
  refine h _ _ _ i ?_
  rw [e]
  refine ⟨by simp, by simp, rfl, rfl, rfl, rfl, rfl, by simp [Twice, begin], rfl, by simp [begin], rfl, ⟨by simp [mineOf, begin], rfl⟩, rfl,
    by simp [begin], by simp, by simp [begin], by simp, by simp [alive, begin], by simp, by simp, by simp, by simp [begin], by simp [begin],
    by simp [begin], by simp, fun _ => ⟨by constructor <;> intros <;> rfl, by simp⟩, by simp⟩
end Rime.BoundSessions.Agreement.Keygen.Shell
