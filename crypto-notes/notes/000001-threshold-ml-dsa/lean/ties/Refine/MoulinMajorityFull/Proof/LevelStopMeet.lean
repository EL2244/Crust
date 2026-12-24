import Refine.MoulinMajorityFull.Proof.LevelStopLayer
open Common.Hop MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.OnBytes (Node)
open Common (Layer Nothing onBelow)
variable {G : Setup} {α β : Type} (k : Kit G)

def meetFin : Prog (Play G) Play.Reply α → CoordinatorProg G (β × List ℕ) → Log G →
    Prog (Call G) Reply (α × Option (β × List ℕ) × Bool)
  | .ret a, h, s => (fun y => (a, y, s.odd)) <$> finishCoordinator s h
  | .draw p g, h, s => .draw p fun b => meetFin (g b) h s
  | .ask (.inr a) g, .ask (.inr (some _)) f, s =>
      OnBytes.upTo k (fun h s => meetFin (g (OnBytes.asked h)) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ }
  | .ask (.inr _) g, h, s => meetFin (g none) h s
  | .ask (.inl x) g, h, s =>
    let go := Prog.ask x fun y => meetFin (g y) h (s.after k x y)
    match x, g, go with
    | .inr z@(.reply ..), g, go | .inr z@(.abort _), g, go | .inr z@(.sign ..), g, go =>
      if Holds (links h) z then meetFin (g none) h s else go
    | _, _, go => go

theorem meetFin_act (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (Play G) Play.Reply α)
    (h : CoordinatorProg G (β × List ℕ)) (s : Log G) :
    meetFin k (.ask (.inr a) g) h s =
      (answered k h a s).bind fun r => meetFin k (g (OnBytes.asked (Node.rest h r.1))) (Node.rest h r.1) r.2 := by
  rcases h with _ | _ | ⟨x | _ | q, f⟩
  any_goals rfl
  exact ((Law.map_bind _ _ _).trans (by exact (upTo_eq k (fun h s => meetFin k (g (OnBytes.asked h)) h s) ..).symm)).symm
theorem meetFin_call (x : Call G) (g : Reply x → Prog (Play G) Play.Reply α) (h : CoordinatorProg G (β × List ℕ))
    (s : Log G) : meetFin k (.ask (.inl x) g) h s = (OnBytes.passed k (links h) x s).bind fun r => meetFin k (g r.1) h r.2 := by
  have e (z : ByteMove G) (p q : Prog (Call G) Reply (Option Bytes × Log G))
      (f : _ → Prog (Call G) Reply (α × Option (β × List ℕ) × Bool)) :
      (if Holds (links h) z then p.bind f else q.bind f) = (if Holds (links h) z then p else q).bind f := by
    split_ifs <;> rfl
  rcases x with w | x
  · rfl
  · cases x
    case reply | abort | sign => exact Eq.trans (by rfl) (e _ _ _ _)
    all_goals rfl
variable (H : CoordinatorProg G (β × List ℕ))
theorem meetFin_eq (p : Prog (Play G) Play.Reply α) (z : Node H × Log G) :
    meetFin k p (Node.rest H z.1) z.2 = (p.serve (OnBytes.served k H) z).bind fun r =>
      (fun y => (r.1, y, r.2.2.odd)) <$> finishCoordinator r.2.2 (Node.rest H r.2.1) := by
  induction p generalizing z with
  | ret a => rfl
  | draw p g ih => exact congrArg _ (funext fun b => ih b z)
  | ask x g ih =>
    refine Eq.trans ?_ (Law.bind_assoc ..).symm
    rcases x with x | a
    · refine (meetFin_call k ..).trans ((Law.map_bind _ _ _).trans (congrArg _ (funext fun r => ?_))).symm
      exact (ih r.1 (z.1, r.2)).symm
    · refine (meetFin_act k ..).trans ((Law.map_bind _ _ _).trans (congrArg _ (funext fun r => ?_))).symm
      have := ih (OnBytes.asked (Node.rest (Node.rest H z.1) r.1)) (Node.below H z.1 r.1, r.2)
      rw [Node.rest_below] at this
      exact this.symm
theorem meetingFin_run (A : (Party G → Bytes) → Prog (Play G) Play.Reply α) :
    (meetingFin k H α).run A = fun pk => meetFin k (A pk) H {} := by
  funext pk
  have := meetFin_eq k H (A pk) (Node.root H, {})
  rw [Node.rest_root] at this
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  rw [this]
  refine ((Hop.via_bind ..).trans ?_).symm
  rw [Hop.via_serve]
  exact congrArg _ (funext fun r => Hop.via_map _ _ _)
end Refine.MoulinMajorityFull.Level
