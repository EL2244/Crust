import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.World
/-! # The machines around an adversary, as one game on oracles -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (serve_bind' serve_nest via_call')
open MoulinMajority.Threshold (pr_lazy)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G}

def aside' (p : X α) : Served G α := p.via fun z => .ask (.side z) .ret
/-- What the adversary gets at the start, and the empty machines. -/
def opened (W : Gear G) : Start W × Seats W := ((([], ()), fun _ => none), ⟨⟨([], ()), []⟩, fun _ => {}⟩)
def opening' (W : Gear G) : Served G (Start W × Seats W) := pure (opened W)
variable {fin : α → Seats W → X Bool}
theorem world_run' (A) : (worldBy W fin).run A () = Hop.play (opening' W) moving' (fun f s => aside' (fin f s)) A := by
  have e (p : X Bool) : (p.via fun z => .ask (.inl (.side z)) .ret : Prog (Svc G ⊕ Empty) (Two Svc.Ans Nothing) Bool) = alone (aside' p) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask (Sum.inl (Svc.side x))) (funext ih)
  rw [← aside_alone (worldBy W fin).ν (Hop.play ..), alone, via_play]
  exact congrArg (fun l => aside _ (Hop.play _ _ l A)) (funext fun f => funext fun s => e (fin f s))
theorem world_on' {Z τ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (Unit × τ)) (h : (x : Svc G) → τ → Prog Z V (x.Ans × τ))
    (l : Bool → τ → Prog Z V Bool) (A) : (Game.on ν f h l).chance ((worldBy W fin).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' W).serve h y.2) (Law.nest moving' h)
        fun a s => (aside' (fin a s.1)).serve h s.2 >>= fun r => l r.1 r.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [world_run', Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
/-- The same, with the start written out. -/
theorem world_on {Z τ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (Unit × τ)) (h : (x : Svc G) → τ → Prog Z V (x.Ans × τ))
    (l : Bool → τ → Prog Z V Bool) (A) : (Game.on ν f h l).chance ((worldBy W fin).run A) =
      (Game.on ν ((fun y => ((opened W).1, (opened W).2, y.2)) <$> f) (Law.nest moving' h)
        fun a s => (aside' (fin a s.1)).serve h s.2 >>= fun r => l r.1 r.2).chance A := world_on' ..
def lifted (p : X α) : Prog (Oracle G) (Oracle.Ans G) α := p.via fun z => .ask (.inl (.inl z)) .ret
/-- The set-up. All machines start honest. -/
def start' (W : Gear G) : Prog (Oracle G) (Oracle.Ans G) (Start W × Config (layered W)) :=
  (fun r => ((r.1, fun _ => none), ⟨⟨r.1, []⟩, r.2.1, r.2.2⟩)) <$> (layered W).setup
theorem play_eq (A : Threshold.Adversary (layered W) α) : (model W).play ∅ A = start' W >>= fun y => (A y.1).serve (model W).answer y.2 := by
  simp only [Model.play, start', bind_map_left, Finset.notMem_empty, if_false, Finset.toList_empty, List.map_nil]
theorem adv_eq' (win : Goal (layered W) α) (A) : chance W win A =
    (Game.on (Oracle.law G) (start' W) (model W).answer fun f c => (fun b => decide b) <$> (· ∨ Twice c) <$> win f c).chance A := by
  rw [chance, Model.adv, pr_lazy, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  rw [Model.game, play_eq]
  simp only [Hop.play, _root_.map_bind, LawfulMonad.bind_assoc]
theorem serve_aside (K) (p : X α) : (aside' p).serve (withKeys W) K = (·, K) <$> lifted (G := G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl (Sum.inl x))) (funext ih)
theorem countable_oracle : ∀ z, Countable (Oracle.Ans G z) := fun z => by
  rcases z with (z | z) | z
  · cases z <;> infer_instance
  · rcases z with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
  · cases z <;> infer_instance
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (c | c) | z
  · cases c with
    | base x | beside _ _ x => exact countable_oracle (.inl (.inr x))
    | _ => infer_instance
  · cases c with
    | base x | beside _ _ x => exact countable_oracle (.inr x)
    | _ => infer_instance
  · exact OnBytes.countable_oracle (G := G) (.inl z)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
