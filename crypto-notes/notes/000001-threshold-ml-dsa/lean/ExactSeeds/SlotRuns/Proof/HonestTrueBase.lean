import ExactSeeds.SlotRuns.Proof.HonestTrail
/-! True replies stay in the view, and the first replies of a path of true replies. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal

section Trail
variable {E : Scene} {r : RunReq E.Γ.N} {h : Held E.ρ} {v zs l : List Reply} {x y z w : Reply}
theorem Trail.head (p : Trail E r h v (z :: zs)) : z = trueReply E r h v ∧ Trail E r h (v ++ [z]) zs := by
  cases p with | cons _ q => exact ⟨rfl, q⟩
theorem Trail.one (p : Trail E r h [] (x :: l)) : x = .tops (E.top0 r h) := p.head.1
theorem Trail.two (p : Trail E r h [] (x :: y :: l)) : y = .shifts (E.s0 r h) := by
  obtain rfl := p.one
  exact p.head.2.head.1
theorem Trail.three (p : Trail E r h [] (x :: y :: z :: l)) : z = .marks (E.φ0 r h) := by
  obtain rfl := p.one
  obtain rfl := p.two
  exact p.head.2.head.2.head.1
theorem Trail.four {s} (p : Trail E r h [] (x :: y :: z :: .shifts s :: l)) : s = E.s1 r h := by
  obtain rfl := p.one
  obtain rfl := p.two
  obtain rfl := p.three
  have := p.head.2.head.2.head.2.head.1
  have e : E.stepAt r ([] ++ [.tops (E.top0 r h)] ++ [.shifts (E.s0 r h)] ++ [.marks (E.φ0 r h)]) =
      if unmarked r [E.φ0 r h] = [] then .stop else .shift true := rfl
  unfold trueReply at this
  rw [e] at this
  split_ifs at this
  exact Reply.shifts.inj this
end Trail

namespace Setup
open ExactSeeds.Proof (chalOf)
variable {X : Setup} {u₀ u v : X.G.Sight} {V : X.Vals} {a : ℕ} {z : X.G.Spot}
theorem chal_scene (r : RunReq X.Γ.N) (v : List Reply) : X.scene.chal r v = chalOf X.Γ X.H X.pk r v.head? := by
  rcases v with _ | ⟨x, v⟩
  · rfl
  · cases x <;> rfl
theorem Grown.chal_scene (h : X.Grown u) (a : ℕ) : ((u.seen a).ct, (u.seen a).c) = X.scene.chal u.req u.view a := by
  rw [Setup.chal_scene]; exact h.chal a
theorem Grown.step_scene (h : X.Grown u) : u.step X.t = X.scene.stepAt u.req u.view := by
  unfold Sight.step Scene.stepAt Scene.eps
  simp only [← h.chal_scene]
theorem Grown.most (h : X.Grown u) : u.req.attempts.length ≤ X.G.most := by
  obtain ⟨u₀, f, p⟩ := h
  rw [after_req p]; exact f.1
theorem Grown.name_scene (h : X.Grown u) (l : a < u.req.attempts.length) : X.scene.name u.req a = (u.seen a).name := by
  rw [Scene.name, List.getD_eq_getElem?_getD, h.name l]; rfl
theorem Vals.Round.follows (p : V.Round u v) : X.Follows u v := let ⟨y, t, e⟩ := p; ⟨_, y, t, e⟩
theorem exact_after (p : V.Exact u₀ u) : X.After u₀ u := Sched.after_of (fun _ _ => Vals.Round.follows) p

/-- At a place of the round the reply is the true one. -/
theorem reply_on (h : X.Grown u) (q : u.Holds X.t a z) : (V.reply u).on a z = V.truth (u.seen a) u.one z := by
  have l : a < X.G.most := (h.holds_lt q).1.trans_le h.most
  unfold Msg.on
  rw [dif_pos l]
  exact if_pos q
theorem reply_off (q : ¬ u.Holds X.t a z) : (V.reply u).on a z = 0 := by
  unfold Msg.on
  split
  · exact if_neg q
  · rfl
/-- A place that stands before a view on true replies holds its true reply there. -/
theorem got_true (f : X.First u₀) (p : V.Exact u₀ v) (l : X.After u₀ u) (l' : TransGen X.Follows u v) (q : u.Holds X.t a z) :
    (v.seen a).got z = V.truth (v.seen a) v.one z := by
  obtain ⟨u', p', t, q'⟩ := on_path (fun _ _ => Vals.Round.follows) f p l l' q
  obtain ⟨w, ⟨y, k, rfl⟩, t'⟩ := TransGen.head'_iff.1 t
  have g : X.Grown u' := ⟨u₀, f, exact_after p'⟩
  rw [got_held g k (exact_after t') q', reply_on g q',
    truth_stays V g (.head ⟨_, y, k, rfl⟩ (exact_after t')) q']
/-- The step after a reply that ends its step. -/
theorem took_ends {e : X.G.Msg} (n : u.Ends X.t) :
    (u.took X.t e (X.ch u e)).step X.t = X.scene.stepAt u.req (u.view ++ [u.said X.t e]) := by
  unfold Scene.stepAt Scene.eps
  rw [chal_scene]
  change step X.Γ u.req _ (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) = _
  rw [if_pos n]
  rfl
theorem took_stays {e : X.G.Msg} (h : X.Grown u) (n : ¬ u.Ends X.t) : (u.took X.t e (X.ch u e)).step X.t = u.step X.t := by
  have ne : u.view ≠ [] := fun c => n (Sched.ends_nil c)
  rw [h.step_scene]
  unfold Scene.stepAt Scene.eps
  rw [chal_scene, ← List.head?_append_of_ne_nil (l₂ := [u.said X.t e]) _ ne]
  change step X.Γ u.req _ (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) = _
  rw [if_neg n]
  rfl
end Setup
end ExactSeeds.SlotRuns.Proof
