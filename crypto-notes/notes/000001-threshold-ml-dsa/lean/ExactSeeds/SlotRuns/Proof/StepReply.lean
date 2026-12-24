import ExactSeeds.SlotRuns.Proof.StepReplyRest
/-! The reply to a round. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup

variable (X : Setup) (μ : X.G.Streams)
theorem step_reply (i n e y) : StepAt X μ (.inr (.reply i n e y)) := by
  rintro ⟨⟨m, st⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ I
  obtain rfl : m' = m := I.mem
  obtain rfl : T' = T := I.table
  refine Coupled.map (Coupled.mono (Rel := fun r r' => X.Break m' T' none r.1.2.1 r.2.2 (X.vals μ r.1.2.1 r.1.2.2) ∨ ReplyAgree μ r r') ?_
    (fun r r' h => h.imp (fun b => b.imp_right fun b => b.elim (fun ⟨_, k, _⟩ => by cases k) .inr) id) le_rfl le_rfl)
  by_cases h : ∃ u, (m'.runs i)[n]? = some (some (true, u))
  swap
  · rw [leftFront, rightFront, front_refuse _ _ _ fun u k => h ⟨u, k⟩, front_refuse _ _ _ fun u k => h ⟨u, k⟩]
    exact .pure (.inr ⟨rfl, I⟩)
  obtain ⟨u, run⟩ := h
  rw [leftFront, rightFront, front_reply _ _ _ run, front_reply _ _ _ run]
  by_cases q : u.check X.t = none
  · rw [if_pos q, if_pos q, pure_bind, pure_bind]
    exact I.afterTest run fun _ k => (k q).elim
  rw [if_neg q, if_neg q]
  rcases y with _ | y
  · exact I.afterTest run (·.elim)
  have l : lawWith X.leftHost ((X.boxed μ).passes m' i u y st) (L, T') = .pure ((Passes m' x i u y, st), L, T') := by
    change lawWith X.leftHost ((·, st) <$> X.box _) _ = _
    rw [lawWith_map, Setup.box, lawWith_call]
    simp only [beside, I.test run q y, PMF.pure_map]
  rw [Option.elim, lawWith_seq, l, PMF.pure_bind]
  exact I.afterTest run fun k _ => ⟨y, k⟩
end ExactSeeds.SlotRuns.Proof
