import MoulinMajority.Adaptive.Witness.Falls
import Common.Hops.Proof.LawPlay
/-! # Falls at the start give the static game -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ : Type}

theorem bind_congr_leaves {P : β → Prop} {f g : β → X γ} (h : ∀ b, P b → f b = g b) : ∀ {p : X β}, Leaves P p → p >>= f = p >>= g
  | .ret a, l => h a l
  | .draw p _, l => congrArg (Prog.draw p) (funext fun b => bind_congr_leaves h (l b))
  | .ask x _, l => congrArg (Prog.ask x) (funext fun b => bind_congr_leaves h (l b))
theorem leaves_and {P Q : β → Prop} : ∀ {p : X β}, Leaves P p → Leaves Q p → Leaves (fun b => P b ∧ Q b) p
  | .ret _, l, l' => ⟨l, l'⟩
  | .draw _ _, l, l' => fun b => leaves_and (l b) (l' b)
  | .ask _ _, l, l' => fun b => leaves_and (l b) (l' b)
theorem leaves_of_map {P : γ → Prop} {f : β → γ} : ∀ {p : X β}, Leaves P (f <$> p) → Leaves (fun b => P (f b)) p
  | .ret _, l => l
  | .draw _ _, l => fun b => leaves_of_map (l b)
  | .ask _ _, l => fun b => leaves_of_map (l b)
/-- On a calm state the verdict is that of the static game. -/
theorem wins_calm {z : Stand G} (hz : Calm z) (onMu : Bool) (o : Win) : z.wins onMu o = @adversaryWins (Bad.of z.fallen) G onMu o (static z).2 := by
  unfold Stand.wins
  rw [if_pos ⟨hz.capped, fun y hy => hz.stored y (List.mem_of_getElem? hy)⟩]
  cases o <;> rfl
theorem serve_plain (post : Win → X Bool → X Bool) (onMu : Bool) (l : List (Party G)) : ∀ (A : Prog (Move G) Move.Reply Win) (z : Stand G), z.falls = l → Calm z →
    letI := Bad.of l.toFinset; PlainOn A (static z) →
    ((A.via fun x => call (Act.move x)).serve Stand.answer z >>= fun r => post r.1 (r.2.wins onMu r.1)) =
      A.serve (host real) (static z) >>= fun r => post r.1 (adversaryWins onMu r.1 r.2.2)
  | .ret a, z, e, hz, _ => by subst e; exact congrArg (post a) (wins_calm hz onMu a)
  | .draw p k, z, e, hz, h => congrArg (Prog.draw p) (funext fun b => serve_plain post onMu l (k b) z e hz (h b))
  | .ask x k, z, e, hz, h => by
    have ih := fun r => serve_plain post onMu l (k r)
    subst e
    let _ := Bad.of z.fallen
    have s := same_move G z x h.1
    have h2 : Leaves (fun r => PlainOn (k r.1) r.2) (host (mode realHooks fun _ _ _ => pure 0) x (static z)) := h.2
    show (z.answer (.move x) >>= fun r => ((k r.1).via _).serve _ r.2) >>= _ = (host real x (static z) >>= fun r => (k r.1).serve _ r.2) >>= _
    rw [← s] at h2 ⊢
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, bind_map_left]
    exact bind_congr_leaves (fun r u => ih r.1 r.2 u.1.2 u.1.1 u.2) (leaves_and (calm_move z x hz h.1) (leaves_of_map h2))
theorem same_after (post : Win → X Bool → X Bool) (l : List (Party G)) (A : Adversary G Win) (onMu : Bool) (hn : l.Nodup) (hb : G.Bears l.toFinset) :
    letI := Bad.of l.toFinset; PlainOn (A ()) GameState.init → (gameFalls fun o z => post o (z.wins onMu o)).chance (afterFalls l A) =
      (game fun o s => post o (adversaryWins onMu o s)).chance A := by
  intro h
  rw [Hop.chance_eq, Hop.chance_eq]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) ?_
  simp only [Game.play, gameFalls, game, Game.on, Hop.raise_lower, Hop.play, afterFalls, Up.serve_bind]
  show ((fallAll l).serve Stand.answer .init >>= _) >>= _ = _
  rw [serve_falls_init hn hb]
  exact serve_plain post onMu l (A ()) _ rfl (calm_start l) h
theorem same_game : SameGame := fun _ l A onMu => same_after (fun _ p => p) l A onMu
end MoulinMajority.Adaptive.Witness
