import Refine.MoulinMajorityFull.Proof.LevelStopProof
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Node)
variable {G : Setup} {α β γ : Type} (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α)
  (F : β × List ℕ → PMF Bool) (ρ : γ → β × List ℕ)

theorem same_ora (l l' : OnBytes.Log G) (s : SameLog l l') (x : ByteMove G) (hx : x.isOra) (y : ByteMove.Reply x) (o : Bool) :
    SameLog l { l'.after k (.inr x) y with
      cut := l'.cut ∪ univ.filter fun j => ∃ c ∈ l'.dead, Holds [c] x ∧ l'.parties[c]? = some j, odd := o } := by
  have e : l'.after k (.inr x) y = l' := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases hx
  have f : (univ.filter fun j : Party G => ∃ c ∈ l'.dead, Holds [c] x ∧ l'.parties[c]? = some j) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun j _ h => ?_
    obtain ⟨c, -, hc, -⟩ := h
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact hc | cases hx
  rw [e, f, Finset.union_empty]
  exact s
theorem u_all : ∀ P : Coordinator.Play G γ, UOn k level X root F ρ P := by
  intro P
  induction P with
  | ret e0 =>
    intro a0 g hp l l' t s
    show (distOn _ (meetFin k (g none) (.ret (ρ e0)) l') t).bind _ = (PMF.pure _).bind _
    rw [ret_link, PMF.pure_bind]
  | draw d g' ih =>
    intro a0 g hp l l' t s
    show (d.bind fun b => distOn _ (OnBytes.upTo k _ (ρ <$> g' b) l') t).bind _ = (d.bind fun b => distOn _ (g' b) _).bind _
    simp only [PMF.bind_bind]
    exact congrArg _ (funext fun b => ih b a0 g hp l l' t s)
  | ask x g' ih =>
    intro a0 g hp l l' t s
    rcases x with x | (_ | q)
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      · show ((hostAt k level X (.inr (.ora z)) t).bind fun r => distOn _ (OnBytes.upTo k _ (ρ <$> g' r.1) _) r.2).bind _ =
          ((answersOn k level X root (.inl (.ora z)) _).bind fun r => distOn _ (g' r.1) r.2).bind _
        rw [hostAt_ora]
        simp only [answersOn, PMF.pure_bind]
        exact ih _ a0 g hp l _ t (same_ora k l l' s _ rfl _ _)
      · show ((hostAt k level X (.inr (.fn f)) t).bind fun r => distOn _ (OnBytes.upTo k _ (ρ <$> g' r.1) _) r.2).bind _ =
          ((answersOn k level X root (.inl (.fn f)) _).bind fun r => distOn _ (g' r.1) r.2).bind _
        rw [hostAt_fn]
        simp only [answersOn, PMF.pure_bind]
        exact ih _ a0 g hp l _ t (same_ora k l l' s _ rfl _ _)
      all_goals
        show ((hostAt k level X (.inr _) t).bind fun r => distOn _ (OnBytes.upTo k _ (ρ <$> g' r.1) _) r.2).bind _ =
          ((answersOn k level X root (.inl _) _).bind fun r => distOn _ (g' r.1) r.2).bind _
        simp only [answersOn, PMF.bind_map, PMF.bind_bind]
        refine congrArg _ (funext fun r => ih r.1 a0 g hp _ _ r.2 ⟨(s.after k _ r.1).1, (s.after k _ r.1).2.1, ?_⟩)
        show l.cut ∪ _ = l'.cut ∪ _
        rw [s.1, s.2.1, s.2.2]
    · show (distOn _ (OnBytes.upTo k _ (ρ <$> g' l'.parties.length) l') t).bind _ =
        ((answersOn k level X root (.inr none) _).bind fun r => distOn _ (g' r.1) r.2).bind _
      simp only [answersOn, PMF.pure_bind]
      rw [s.1]
      exact ih _ a0 g hp l l' t s
    · show (distOn _ (meetFin k (g (some q)) (ρ <$> (.ask (.inr (some q)) g' : Coordinator.Play G γ)) l') t).bind _ =
        ((answersOn k level X root (.inr (some q)) (.on (equivShrink _ ⟨.ask (.inr a0) g, hp⟩), l, t)).bind
          fun r => distOn _ (g' r.1) r.2).bind _
      rw [q_of k level X root F ρ q g' ih (g (some q)) ((Sub.ask (some q) .self).trans hp) l l' t s]
      simp only [answersOn, Equiv.symm_apply_apply, PMF.bind_bind]
      exact (heard_after k level X root F ρ q g' _ _ l t).symm

theorem link (q0 : Question G) (f0 : ByteBlame.CorruptReply G → Coordinator.Play G γ) (t : (whole k level).σ) :
    (distOn (hostAt k level X) (meetFin k root (ρ <$> (.ask (.inr (some q0)) f0 : Coordinator.Play G γ)) {}) t).bind (endF k level F) =
      coordinatorSide k level X root F ρ (.ask (.inr (some q0)) f0) (.fresh, {}, t) := by
  rw [q_of k level X root F ρ q0 f0 (fun a => u_all k level X root F ρ (f0 a)) root .self {} {} t ⟨rfl, rfl, rfl⟩]
  show _ = ((answersOn k level X root (.inr (some q0)) (.fresh, {}, t)).bind fun r => distOn _ (f0 r.1) r.2).bind _
  simp only [answersOn, PMF.bind_bind]
  exact (heard_after k level X root F ρ q0 f0 root .self {} t).symm
end Refine.MoulinMajorityFull.Level
