import Refine.MoulinMajorityFull.Proof.LevelStopLink
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Node)
variable {G : Setup} {α β γ : Type} (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α)
  (F : β × List ℕ → PMF Bool) (ρ : γ → β × List ℕ)

theorem q_of (q : Question G) (f : ByteBlame.CorruptReply G → Coordinator.Play G γ) (hU : ∀ a, UOn k level X root F ρ (f a)) :
    QOn k level X root F ρ q f := by
  intro Pa
  induction Pa with
  | ret a =>
    intro hPa l l' t s
    show (distOn _ ((fun y => (a, y, l'.odd)) <$> finishCoordinator l' (ρ <$> (.ask (.inr (some q)) f : Coordinator.Play G γ))) t).bind _ = _
    rw [distOn_map', PMF.bind_map]
    refine (Eq.trans ?_ (done_link k level X F ρ root a (.ask (.inr (some q)) f) l l' t s.1)).trans ?_
    · rfl
    · show ((answersOn k level X root (.inr (some q)) (.done a, l, t)).bind fun r => distOn _ (f r.1) r.2).bind _ =
        (PMF.pure ((Halt.ends a, l), t)).bind _
      simp only [answersOn, PMF.pure_bind]
      rfl
  | draw d g ih =>
    intro hPa l l' t s
    show (d.bind fun b => distOn _ (meetFin k (g b) _ l') t).bind _ =
      (d.bind fun b => distOn _ (seg k root q.1.1 (g b) ((Sub.draw b .self).trans hPa) l) t).bind _
    simp only [PMF.bind_bind]
    exact congrArg _ (funext fun b => ih b _ l l' t s)
  | ask x g ih =>
    intro hPa l l' t s
    rcases x with c | a
    · rw [meetFin_call, distOn_bind', PMF.bind_bind]
      rcases c with w | z
      · simp only [OnBytes.passed, seg, distOn, PMF.bind_bind, PMF.pure_bind]
        exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
      · cases z
        case reply c0 cm pr | abort c0 | sign c0 op =>
          have hl : links (ρ <$> (.ask (.inr (some q)) f : Coordinator.Play G γ)) = q.1.1 := rfl
          simp only [OnBytes.passed, seg, hl]
          split_ifs with hh
          · simp only [distOn, PMF.pure_bind]
            exact ih none _ l l' t s
          · simp only [distOn, PMF.bind_bind, PMF.pure_bind]
            exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        all_goals
          simp only [OnBytes.passed, seg, distOn, PMF.bind_bind, PMF.pure_bind]
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
    · show (distOn _ (OnBytes.upTo k (fun h s => meetFin k (g (OnBytes.asked h)) h s) (ρ <$> f { a with mute := a.mute ∪ l'.cut })
          { l' with cut := ∅ }) t).bind _ = (PMF.pure ((Halt.acts a (equivShrink _ ⟨_, hPa⟩), l), t)).bind _
      rw [PMF.pure_bind]
      show _ = coordinatorSide k level X root F ρ (f { a with mute := a.mute ∪ l.cut }) (.on _, { l with cut := ∅ }, t)
      rw [s.2.2]
      exact hU _ a g hPa _ _ t ⟨s.1, s.2.1, rfl⟩

theorem heard_after (q : Question G) (f : ByteBlame.CorruptReply G → Coordinator.Play G γ) (Pa : Prog (OnBytes.Play G) Play.Reply α)
    (hPa : Sub Pa root) (l : OnBytes.Log G) (t : (whole k level).σ) :
    (heard k level X root q Pa hPa l t).bind (fun r => coordinatorSide k level X root F ρ (f r.1) r.2) =
      (distOn (hostAt k level X) (seg k root q.1.1 Pa hPa l) t).bind (afterSeg k level X root F ρ f) := by
  unfold heard
  rw [fixed_whole, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  show coordinatorSide k level X root F ρ (f (match r.1.1 with
      | .acts a e => ({ a with mute := a.mute ∪ r.1.2.cut }, Wait.on e, { r.1.2 with cut := ∅ }, r.2)
      | .ends a => (idle, .done a, r.1.2, r.2)).1) (match r.1.1 with
      | .acts a e => ({ a with mute := a.mute ∪ r.1.2.cut }, Wait.on e, { r.1.2 with cut := ∅ }, r.2)
      | .ends a => (idle, .done a, r.1.2, r.2)).2 = afterSeg k level X root F ρ f r
  unfold afterSeg
  rcases r.1.1 with _ | _ <;> rfl

end Refine.MoulinMajorityFull.Level
