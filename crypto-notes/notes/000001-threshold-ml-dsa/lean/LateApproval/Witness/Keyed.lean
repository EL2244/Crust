import LateApproval.Proof.Keys
import LateApproval.Witness.Play
import LateApproval.Witness.Two.Play

/-! # The game with many keys can be won -/
noncomputable section
namespace LateApproval.Keys.Witness
open Common Common.KeyOnly Classical Function Finset
open MoulinTables (Setup)
variable {G : ℕ} (s : Fin G → Setup) (g : Fin G)

def up : (x : Bytes ⊕ Call (s g)) → Prog (Bytes ⊕ (g : Fin G) × Call (s g)) (Two (fun _ => Out) fun x => Reply (s x.1) x.2)
    (Two (fun _ => Out) (Reply (s g)) x)
  | .inl x => call (R := Two (fun _ => Out) fun x : (g : Fin G) × Call (s g) => Reply (s x.1) x.2) (.inl x)
  | .inr x => call (R := Two (fun _ => Out) fun x : (g : Fin G) × Call (s g) => Reply (s x.1) x.2) (.inr ⟨g, x⟩)
/-- An adversary against one key, in the game with many keys. -/
def onKey (A : Announcer (profile (s g)) (s g).Reply (Bytes × Sig)) : Keyed s := (g, ·) <$> A.via (up s g)
theorem up_serve {α : Type} (key : Fin G → Key) (A : Announcer (profile (s g)) (s g).Reply α) (st : States s) :
    (A.via (up s g)).serve (allHost s key) st = (fun r => (r.1, update st g r.2)) <$> A.serve (oneHost (s g) (key g)) (st g) := by
  induction A generalizing st with
  | ret a => show Prog.ret (a, st) = Prog.ret (a, update st g (st g)); rw [update_eq_self]
  | draw l k ih => exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun b => ih b st)
    · show ((fun r => (r.1, update st g r.2)) <$> whole (key g) (s g) x (st g)).bind (fun r => ((k r.1).via (up s g)).serve (allHost s key) r.2) =
        ((whole (key g) (s g) x (st g)).bind fun r => (k r.1).serve (oneHost (s g) (key g)) r.2).bind _
      rw [Law.map_bind, Law.bind_assoc]
      refine congrArg _ (funext fun r => ?_)
      rw [ih]
      simp only [update_self, update_idem]
      rfl
/-- **Each forger against one key wins as often in the game with many keys.** -/
theorem keyed_wins (ν : Notion) (A : Announcer (profile (s g)) (s g).Reply (Bytes × Sig)) :
    Pr (game ν (s g) A) ≤ Pr (gameKeyed s ν (onKey s g A)) := by
  have := MoulinCores.Profiles.lift_sum (ι := Unit) (game ν (s g) A) (fun _ => gameKeyed s ν (onKey s g A)) fun H => by
    rw [Fintype.sum_unique]
    simp only [gameKeyed_eq, game_whole, fixed_bind, fixed_sample, bind_true, onKey, Common.serve_map, up_serve, Functor.map_map, bind_map_left,
      update_self]
    rw [mean_each_update _ g]
    simp only [update_self, Common.mean_const]
    exact le_rfl
  simpa using this
/-- **The game with many keys can be won** under each key in bounds and each notion, by a forger with no bound on its work. -/
theorem winnable (ν : Notion) (ok : (s g).Ok) : ∃ A, 0.66 ≤ Pr (gameKeyed s ν (onKey s g A)) := by
  suffices ∀ t : Setup, t.Ok → ∃ A, 0.66 ≤ Pr (game ν t A) from (this (s g) ok).imp fun A h => h.trans (keyed_wins s g ν A)
  rintro (⟨p, C, C', Q⟩ | ⟨p, C, C', Q⟩) ok
  · exact ⟨_, (Three.Witness.winnable C C' Q ok.1 ok.2.1 ok.2.2.1 ν [] (pure () : MoulinTables.Adversary p Unit)).2⟩
  · exact ⟨_, (Two.Witness.winnable C C' Q ok.1 ok.2.1 ok.2.2.1 ν [] (pure () : MoulinTables.Two.Adversary p Unit)).2⟩

end LateApproval.Keys.Witness
