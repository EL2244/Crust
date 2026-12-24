import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Layout.Join
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys.Marks
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (c : List ℕ) (s : State G)

abbrev setF (s : State G) : State G := { s with fair := c }
def onStep (o : Option (Msg × State G)) : Option (Msg × State G) := o.map fun p => (p.1, setF c p.2)
theorem ite_step {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a a' : Msg × State G} (h : p ↔ q) (e : a' = (a.1, setF c a.2)) :
    (if p then some a' else none) = onStep c (if q then some a else none) := by
  subst e
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq)]; rfl
  · rw [if_neg hq, if_neg (mt h.1 hq)]; rfl
theorem blind_after (r j u L y yq) (k : Then G) : (setF c s).after r j u L y yq k = onStep c <$> s.after r j u L y yq k := by
  cases k with
  | rho dq db tie tee => simp only [State.after, _root_.map_bind, map_pure]; rfl
  | tee rho g dq yq => exact congrArg pure (ite_step c Iff.rfl rfl)
  | serve d dw pool => rfl
  | weights d dq db tie => simp only [State.after, _root_.map_bind, map_pure]; rfl
  | tie g dq => exact congrArg pure (ite_step c Iff.rfl rfl)
theorem blind_begin (r j u key L d dw pool ts m) :
    (setF c s).begin r j u key L d dw pool ts m = onStep c <$> s.begin r j u key L d dw pool ts m := by
  unfold State.begin
  dsimp only
  generalize (if lead u.parties = some j then #ts else 0) = n
  split_ifs
  · simp only [_root_.map_bind, map_pure]; rfl
  · rfl
theorem blind_step (r j u x) : (setF c s).step r j u x = onStep c <$> s.step r j u x := by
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
theorem blind_follow (r j u L) : (setF c s).follow r j u L = onStep c <$> s.follow r j u L := by
  unfold State.follow
  dsimp only
  split
  · show ite _ _ _ = _
    split_ifs with h h' h'
    · simp only [_root_.map_bind, map_pure]; rfl
    exacts [absurd h h', absurd h' h, rfl]
  · exact congrArg pure (ite_step c Iff.rfl rfl)
  · rfl
theorem blind_turn (u n a x) : (setF c s).turn u n a x = onStep c <$> s.turn u n a x := by
  unfold State.turn
  dsimp only
  split
  · simp only [_root_.map_bind, map_pure]
    refine bind_congr fun _ => congrArg pure ?_
    split_ifs <;> rfl
  · rfl
  · rfl
  · rfl
theorem blind_unpad (u n a) : (setF c s).unpad u n a = onStep c (s.unpad u n a) := by
  unfold State.unpad
  split
  · exact ite_step c Iff.rfl rfl
  · exact ite_step c Iff.rfl rfl
  · exact ite_step c Iff.rfl rfl
  · rfl
theorem blind_inRun (r) {f f' : Run G → X (Option (Msg × State G))} (h : ∀ u, f' u = onStep c <$> f u) :
    (setF c s).inRun r f' = (fun o => (o.1, setF c o.2)) <$> s.inRun r f := by
  unfold State.inRun State.tried
  dsimp only
  cases s.runs[r]? with
  | none => rfl
  | some u =>
    simp only [Option.elim_some, h, Functor.map_map]
    exact congrArg (· <$> f u) (funext fun o => by cases o <;> rfl)
theorem blind_inWave (n) {f f' : Run G → Request G → X (Option (Msg × State G))} (h : ∀ u a, f' u a = onStep c <$> f u a) :
    (setF c s).inRequest n f' = (fun o => (o.1, setF c o.2)) <$> s.inRequest n f := by
  unfold State.inRequest
  dsimp only
  cases s.requests[n]? with
  | none => rfl
  | some a => exact blind_inRun c s _ fun u => h u a
theorem blind_outer (x : Call G) (hx : Outer x) :
    Box.answer x (setF c s) = (fun o => (o.1, setF c o.2)) <$> Box.answer x s := by
  cases x with
  | ora z => rfl
  | look => rfl
  | net r j x => exact blind_inRun c s _ fun u => blind_step c s r j u x
  | relay r j L => exact blind_inRun c s _ fun u => blind_follow c s r j u L
  | turn n x => exact blind_inWave c s _ fun u a => blind_turn c s u n a x
  | unpad n => exact blind_inWave c s _ fun u a => congrArg pure (blind_unpad c s u n a)
  | _ => exact hx.elim
theorem enter_marks (v e) : (fun o => (o.1, setF [] o.2)) <$> Join.enter v e (setF c s) = (fun o => (o.1, setF [] o.2)) <$> Join.enter v e s := by
  unfold Join.enter
  by_cases h : Takes e.t s
  · rw [if_pos h, if_pos (show Takes e.t (setF c s) from h)]
    split <;> simp only [_root_.map_bind, map_pure] <;> rfl
  · rw [if_neg h, if_neg (show ¬ Takes e.t (setF c s) from h)]; rfl
theorem gate_marks (v a u out) (l l') : (fun o => (o.1, setF [] o.2.1)) <$> Join.answer (.gate v a u out) (s, l) =
    (fun o => (o.1, setF [] o.2.1)) <$> Join.answer (.gate v a u out) (s, l') := by
  have one (x : Call G) (h : ∀ k k', (fun o : x.Reply × State G => (o.1, setF [] { o.2 with tosses := s.tosses })) <$>
      Box.answer x { s with tosses := k } = (fun o => (o.1, setF [] { o.2 with tosses := s.tosses })) <$> Box.answer x { s with tosses := k' }) (k k') :
      (fun o : x.Reply × State G => (o.1, setF [] { o.2 with tosses := s.tosses })) <$> (call x : Prog (Call G) Call.Reply _).serve Box.answer
        { s with tosses := k } = (fun o => (o.1, setF [] { o.2 with tosses := s.tosses })) <$> (call x : Prog (Call G) Call.Reply _).serve
          Box.answer { s with tosses := k' } := by
    have e (z : State G) : (call x : Prog (Call G) Call.Reply _).serve Box.answer z = Box.answer x z := bind_pure (Box.answer x z)
    rw [e, e, h]
  simp only [Join.answer, Functor.map_map, Join.translate, synced]
  split
  · refine one (.keygen _) (fun k k' => ?_) _ _
    simp only [Box.answer]
    rw [show State.canKeygen { s with tosses := k } _ = s.canKeygen _ from rfl, show State.canKeygen { s with tosses := k' } _ = s.canKeygen _ from rfl]
    split
    · simp only [_root_.map_bind, map_pure]; rfl
    · rfl
  · split
    · refine one (.batch ..) (fun k k' => ?_) _ _
      simp only [Box.answer]
      rw [show State.canBatch { s with tosses := k } _ _ _ _ = s.canBatch _ _ _ _ from rfl,
        show State.canBatch { s with tosses := k' } _ _ _ _ = s.canBatch _ _ _ _ from rfl]
      split
      · simp only [_root_.map_bind, map_pure]; rfl
      · rfl
    · rfl
  · split
    · refine one (.reshare ..) (fun k k' => ?_) _ _
      simp only [Box.answer]
      rw [show State.canReshare { s with tosses := k } _ _ _ = s.canReshare _ _ _ from rfl,
        show State.canReshare { s with tosses := k' } _ _ _ = s.canReshare _ _ _ from rfl]
      split
      · simp only [_root_.map_bind, map_pure]; rfl
      · rfl
    · rfl
end MoulinUnaided.Whole.CheckKeys.Marks
