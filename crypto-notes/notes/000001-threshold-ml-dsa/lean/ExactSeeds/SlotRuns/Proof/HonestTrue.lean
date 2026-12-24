import ExactSeeds.SlotRuns.Proof.HonestTrueSaid
/-! On true replies each check sees a true view, and the schedule reads what the ideal engine gives. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
variable {X : Setup} {u₀ u : X.G.Sight} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {V : X.Vals} {a : ℕ} {k : Check} {c : Rg}

theorem Vals.Exact.after (p : V.Exact u₀ u) : X.After u₀ u := exact_after p
theorem Grown.stepAt (h : X.Grown u) : u.step X.t = X.scene.stepAt u.req u.view := h.step_scene
theorem Grown.goes (h : X.Grown u) : u.Goes X.t ↔ liveOf (X.scene.stepAt u.req u.view) = true := by
  unfold Sight.Goes
  rw [← h.stepAt]
  cases u.step X.t <;> simp [liveOf]
theorem exact_true (b : Basis st.values u₀) (p : (X.vals μ m st).Exact u₀ u) (q : u.check X.t = some (k, a)) :
    (X.vals μ m st).True u k a c := by
  refine ⟨(rows_iff _ u.one _).2 fun x w => ?_, fun f => ?_⟩
  · obtain ⟨u', l, l', d⟩ | ⟨i, e, d, n⟩ := covered b.first p.after q w
    · exact (got_true b.first p l l' d).symm
    · have key (z : X.G.Spot) (e : z = .plain .long (.band i)) (n : ∀ u', X.After u₀ u' → X.After u' u → ¬ u'.Holds X.t a z) :
          (X.vals μ m st).truth (u.seen a) u.one z = (u.seen a).got z := by
        rw [got_zero b.first p.after fun u' l l' => n u' l l'.to_reflTransGen]
        subst e
        rw [truth_band, if_neg d]
      exact key _ e n
  · obtain ⟨h1, h2⟩ := folded_held b.first p.after q f
    refine ⟨fun i j hi hj => ?_, fun n => ?_⟩
    · obtain ⟨u', l, l', d⟩ := (h1 i j).1 ⟨hi, hj⟩
      exact got_true b.first p l l' d
    · by_cases w : (u.seen a).lay.1.Busy X.Γ.σ c n
      · obtain ⟨u', l, l', d⟩ := (h2 n).1 w
        exact got_true b.first p l l' d
      · rw [truth_idle _ _ w]
        exact got_zero b.first p.after fun u' l l' d => w ((h2 n).2 ⟨u', l, l', d⟩)
theorem replies_of_view (b : Basis st.values u₀) (p : (X.vals μ m st).Exact u₀ u) (t : Trail X.scene u.req st.values [] u.view)
    (g : u.Goes X.t) :
    Trail X.scene u.req st.values u.view (u.replies X.t ((X.vals μ m st).reply u) (X.ch u ((X.vals μ m st).reply u))) := by
  have h : X.Grown u := ⟨u₀, b.first, p.after⟩
  unfold Sight.replies
  rw [Sched.skips_eq]
  by_cases n : u.Ends X.t
  · rw [if_pos n, took_ends n, said_eq b p t n]
    refine .cons (h.goes.1 g) ?_
    generalize u.view ++ [trueReply X.scene u.req st.values u.view] = v
    rcases Sched.skip_cases (Γ := X.Γ) (X.scene.stepAt u.req v) with e | ⟨-, e, a, i, s⟩ | ⟨e, a, i, s⟩ <;> rw [e]
    · exact .nil _
    · have : trueReply X.scene u.req st.values v = .tick := by rw [trueReply, s]
      exact this ▸ Trail.cons (by rw [s]; rfl) (.nil _)
    · have : trueReply X.scene u.req st.values v = .pass := by rw [trueReply, s]
      exact this ▸ Trail.cons (by rw [s]; rfl) (.nil _)
  · rw [if_neg n, took_stays h n, Sched.skips h]
    exact .nil _
/-- The view is one of true replies. -/
theorem exact_view (b : Basis st.values u₀) (p : (X.vals μ m st).Exact u₀ u) : Trail X.scene u.req st.values [] u.view := by
  induction p with
  | refl => rw [b.first.step.1]; exact .nil _
  | tail p s ih =>
    obtain ⟨y, t, rfl⟩ := s
    rw [next_view]
    exact ih.append (replies_of_view b p ih t.1)
/-- The replies that the schedule gets in a round are the true ones. -/
theorem exact_replies (b : Basis st.values u₀) (p : (X.vals μ m st).Exact u₀ u) (g : u.Goes X.t) :
    Trail X.scene u.req st.values u.view (u.replies X.t ((X.vals μ m st).reply u) (X.ch u ((X.vals μ m st).reply u))) :=
  replies_of_view b p (exact_view b p) g
theorem exact_release (b : Basis st.values u₀) (p : (X.vals μ m st).Exact u₀ u) (e : u.step X.t = .release a) :
    assemble X.A X.t (u.seen a).tops (u.seen a).ct (u.seen a).c
      (fun i => ((X.vals μ m st).reply u).on a (.plain .long (.release i))) = X.scene.sigAt u.req st.values u.view a :=
  said_release b p e
end ExactSeeds.SlotRuns.Proof.Setup
