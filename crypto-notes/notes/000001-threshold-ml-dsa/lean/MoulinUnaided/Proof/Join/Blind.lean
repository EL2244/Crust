import Shared.Games.Base.Mean
import MoulinUnaided.Layout.Join
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games MoulinUnaided.Box
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (c : List (ℕ × Points G × Toss)) (s : State G)

abbrev setC (s : State G) : State G := { s with tosses := c }
def onStep (o : Option (Msg × State G)) : Option (Msg × State G) := o.map fun p => (p.1, setC c p.2)
theorem ite_step {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a a' : Msg × State G} (h : p ↔ q) (e : a' = (a.1, setC c a.2)) :
    (if p then some a' else none) = onStep c (if q then some a else none) := by
  subst e
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq)]; rfl
  · rw [if_neg hq, if_neg (mt h.1 hq)]; rfl
theorem blind_after (r j u L y yq) (k : Then G) : (setC c s).after r j u L y yq k = onStep c <$> s.after r j u L y yq k := by
  cases k with
  | rho dq db tie tee => simp only [State.after, map_bind, map_pure]; rfl
  | tee rho g dq yq => exact congrArg pure (ite_step c Iff.rfl rfl)
  | serve d dw pool => rfl
  | weights d dq db tie => simp only [State.after, map_bind, map_pure]; rfl
  | tie g dq => exact congrArg pure (ite_step c Iff.rfl rfl)
theorem blind_begin (r j u key L d dw pool ts m) :
    (setC c s).begin r j u key L d dw pool ts m = onStep c <$> s.begin r j u key L d dw pool ts m := by
  unfold State.begin
  dsimp only
  generalize (if lead u.parties = some j then #ts else 0) = n
  split_ifs
  · simp only [map_bind, map_pure]; rfl
  · rfl
theorem blind_step (r j u x) : (setC c s).step r j u x = onStep c <$> s.step r j u x := by
  unfold State.step
  dsimp only
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg pure (ite_step c Iff.rfl rfl)
  · show ite _ _ _ = _
    split_ifs with h h' h'
    exacts [blind_after .., absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_step c Iff.rfl rfl)
  · exact blind_begin ..
  all_goals rfl
theorem blind_follow (r j u L) : (setC c s).follow r j u L = onStep c <$> s.follow r j u L := by
  unfold State.follow
  dsimp only
  split
  · show ite _ _ _ = _
    split_ifs with h h' h'
    · simp only [map_bind, map_pure]; rfl
    exacts [absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_step c Iff.rfl rfl)
  · rfl
theorem blind_turn (u n a x) : (setC c s).turn u n a x = onStep c <$> s.turn u n a x := by
  unfold State.turn
  dsimp only
  split
  · simp only [map_bind, map_pure]
    refine bind_congr fun _ => congrArg pure ?_
    split_ifs <;> rfl
  · rfl
  · rfl
  · rfl
theorem blind_unpad (u n a) : (setC c s).unpad u n a = onStep c (s.unpad u n a) := by
  unfold State.unpad
  split
  · exact ite_step c Iff.rfl rfl
  · exact ite_step c Iff.rfl rfl
  · exact ite_step c Iff.rfl rfl
  · rfl
theorem blind_inRun (r) {f f' : Run G → X (Option (Msg × State G))} (h : ∀ u, f' u = onStep c <$> f u) :
    (setC c s).inRun r f' = (fun o => (o.1, setC c o.2)) <$> s.inRun r f := by
  unfold State.inRun State.tried
  dsimp only
  cases s.runs[r]? with
  | none => rfl
  | some u =>
    simp only [Option.elim_some, h, Functor.map_map]
    exact congrArg (· <$> f u) (funext fun o => by cases o <;> rfl)
theorem blind_inWave (n) {f f' : Run G → Request G → X (Option (Msg × State G))} (h : ∀ u a, f' u a = onStep c <$> f u a) :
    (setC c s).inRequest n f' = (fun o => (o.1, setC c o.2)) <$> s.inRequest n f := by
  unfold State.inRequest
  dsimp only
  cases s.requests[n]? with
  | none => rfl
  | some a => exact blind_inRun c s _ fun u => h u a
theorem blind_outer (x : Call G) (hx : Outer x) :
    Box.answer x (setC c s) = (fun o => (o.1, setC c o.2)) <$> Box.answer x s := by
  cases x with
  | ora z => rfl
  | look => rfl
  | net r j x => exact blind_inRun c s _ fun u => blind_step c s r j u x
  | relay r j L => exact blind_inRun c s _ fun u => blind_follow c s r j u L
  | turn n x => exact blind_inWave c s _ fun u a => blind_turn c s u n a x
  | unpad n => exact blind_inWave c s _ fun u a => congrArg pure (blind_unpad c s u n a)
  | _ => exact hx.elim
theorem kept_make (N) : (fun o => (o.1, setC s.tosses o.2)) <$> Box.answer (.keygen N) s = Box.answer (.keygen N) s := by
  rw [Box.answer]
  rcases s.canKeygen N with _ | ⟨h, o⟩
  · rfl
  · simp only [map_bind, map_pure]; rfl
theorem kept_batch (P key nb x) :
    (fun o => (o.1, setC s.tosses o.2)) <$> Box.answer (.batch P key nb x) s = Box.answer (.batch P key nb x) s := by
  rw [Box.answer]
  rcases s.canBatch P key nb x with _ | ⟨h, o⟩
  · rfl
  · simp only [map_bind, map_pure]; rfl
theorem kept_hand (P key N) : (fun o => (o.1, setC s.tosses o.2)) <$> Box.answer (.reshare P key N) s = Box.answer (.reshare P key N) s := by
  rw [Box.answer]
  rcases s.canReshare P key N with _ | ⟨h, o⟩
  · rfl
  · simp only [map_bind, map_pure]; rfl
end MoulinUnaided.Join
