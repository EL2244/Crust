import Rime.BoundSessions.Witness.Sessions.SureCtl
import Rime.BoundSessions.Witness.SureLocks
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest

end Rime.BoundSessions.Model.Honest
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open Rime.Live.Sign (ev ev_bind ev_map ev_pure ev_call ev_each nd_call nd_bind nd_map nd_each nd_ite nd_pure nd_digest all_bind all_pure)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept maskOf
variable {ρ : Row} {W : World ρ.n}
theorem ev_tag (τ : (z : Ora (signer ρ W)) → z.Ans) (a : Held (setting ρ W)) (j : Fin ρ.n) (c : ℕ) (lab : Dig) :
    ev (hand τ a) (Masked.tag (Masked.pair (ρ := ρ) (W := W) j) c lab) = (W.prf (a.pairKeys j) 4 c lab).cut 0 80 := by
  unfold Masked.tag
  rw [ev_bind]
  split_ifs with h h'
  · subst h; exact join_cut _
  · subst h'; exact join_cut _
  · exact (show (W.prf (a.pairKeys j) 4 c lab).cut (if c = 2 then 48 else if c = 3 then 32 else 0) 80 = _ by rw [if_neg h, if_neg h'])
theorem ev_tags (τ : (z : Ora (signer ρ W)) → z.Ans) (a : Held (setting ρ W)) (S : SignerSet (setting ρ W)) (c : Fin ρ.n → ℕ) (lab : Dig) (j : Fin ρ.n)
    (hj : j ∈ S.1.erase a.i) : ev (hand τ a) (Masked.tags (Masked.pair (ρ := ρ) (W := W)) a.i S c lab) j = (W.prf (a.pairKeys j) 4 (c j) lab).cut 0 80 := by
  simp only [Masked.tags, ev_each, if_pos hj]; exact ev_tag τ a j (c j) lab
theorem ev_all (τ : (z : Ora (signer ρ W)) → z.Ans) (a : Held (setting ρ W)) (S : SignerSet (setting ρ W)) (c : Fin ρ.n → ℕ) (lab : Dig) :
    ev (hand τ a) (Masked.tags (Masked.pair (ρ := ρ) (W := W)) a.i S c lab) =
      fun j => if j ∈ S.1.erase a.i then (W.prf (a.pairKeys j) 4 (c j) lab).cut 0 80 else 0 := by
  funext j
  split
  · next m => exact ev_tags τ a S c lab j m
  · next m => simp only [Masked.tags, ev_each, if_neg m]; rfl
theorem tagged : Tagged := by
  intro ρ W τ g a s hd v c sd t j hr hj ht o ho
  simp only [session, Masked.step, hr] at ho
  revert o
  refine all_bind _ (nd_each _ _ fun _ => nd_ite _ (nd_call _) (nd_pure _)) ?_
  split
  · refine all_bind _ (nd_pairs _ _ _ _) ?_
    rw [if_neg fun e => ht ((e j hj).trans ((congrArg (B.take 32) (ev_tags τ a c.S _ c.ssid j hj)).trans (take_cut _)))]
    exact fun o ho => (PMF.mem_support_pure_iff _ _).1 ho
  · exact fun o ho => (PMF.mem_support_pure_iff _ _).1 ho
theorem keeps : Kept := by
  intro ρ W τ g a s hd v S S' hds cms sum ctx msg hr ne o ho
  simp only [session, Masked.step, hr, ne, false_and, if_false] at ho
  exact (PMF.mem_support_pure_iff _ _).1 ho
theorem placed : Placed := by
  intro ρ W τ g a s hd salt S hds ne o ho
  simp only [session, Masked.step, ne, and_false, false_and, if_false] at ho
  exact (PMF.mem_support_pure_iff _ _).1 ho
theorem joined : Joined := by
  refine fun ρ W => ⟨fun τ g a s hd v S hds cms sum ctx msg hr o ho S' ct m e => ?_, fun gid mu S cms sum hds hds' ⟨j, hj, ne⟩ e => ?_⟩
  · simp only [session, Masked.step, hr] at ho
    split_ifs at ho with c₁ c₂
    · revert e; revert o
      refine all_bind _ (nd_digest (hash := Masked.fips) (fun _ => nd_call _) _ _) ?_
      refine all_bind _ (nd_call _) ?_
      rw [if_pos (show free.bind _ = true from rfl)]
      refine all_bind _ (nd_pairs _ _ _ _) (all_bind _ (nd_pairs _ _ _ _) ?_)
      refine all_pure _ fun e => ?_
      rw [← (Note.bind.inj (List.cons.inj e).1).2.1]
      exact ⟨by simp only [digest, ev_bind, ev_pure]; rfl, _, _, rfl, fun j hj => ev_tags τ a S _ _ j hj⟩
    all_goals rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases e
  · simp only [Masked.Point.session.injEq, heq_eq_eq, true_and] at e
    exact ne (congrFun e ⟨j, hj⟩)
theorem gates : Gated := by
  refine fun ρ W => ⟨fun τ g a s hd v S hds cms sum ctx msg hr o ho S' ct m e => ?_, gated_twice⟩
  simp only [session, Masked.step, hr] at ho
  split_ifs at ho with c₁ c₂
  · revert e; revert o
    refine all_bind _ (nd_digest (hash := Masked.fips) (fun _ => nd_call _) _ _) ?_
    refine all_bind _ (nd_call _) ?_
    rw [if_pos (show free.bind _ = true from rfl)]
    refine all_bind _ (nd_pairs _ _ _ _) (all_bind _ (nd_pairs _ _ _ _) ?_)
    refine all_pure _ fun e => ?_
    rw [← (Note.bind.inj (List.cons.inj e).1).2.1]
    exact ⟨_, congrArg (fun t' => some (Masked.gated v.sd t', _)) (ev_all τ a S _ _)⟩
  all_goals rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases e
theorem controls : Controls := ⟨tagged, keeps, placed, joined, gates, fun _ _ e e' _ _ d lt s n => Locks.opening_differs e e' d lt s n,
  sent4, kept3⟩
end Rime.BoundSessions.Model.Honest
