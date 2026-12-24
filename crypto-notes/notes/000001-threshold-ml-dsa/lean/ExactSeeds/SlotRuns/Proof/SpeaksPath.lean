import ExactSeeds.SlotRuns.Proof.SpeaksDefs
/-! Views that lie before a view of the table. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}
variable {m : X.Mem} {T : X.Tb}
open Sched (skipOf lastOf stepOn)
/-- A round of a step before a view of the table lies in the table. -/
theorem Leads.reach (h : X.Leads m T v) {w : List Reply} {s : ℕ} (q : w <+: v.view) (k : skipOf X.Γ (stepOn v w) = [])
    (l : s ≤ lastOf X.G v.one (stepOn v w)) (lt : w.length < v.view.length ∨ s < v.sub) :
    ∃ u, X.Leads m T u ∧ TransGen (X.Steps T) u v ∧ u.view = w ∧ u.sub = s ∧ u.step X.t = stepOn v w := by
  obtain ⟨r, pl, d, f, c, t⟩ := h
  obtain ⟨u, a, b, rfl, e⟩ := Sched.reach_on (fun _ _ => Steps.follows) (f.first d) t q k l lt
  have lu : X.Leads m T u := ⟨r, pl, d, f, c, a⟩
  exact ⟨u, lu, b, rfl, e, Sched.step_on lu.grown (path_after b.to_reflTransGen)⟩
/-- Each of the first five replies ended a round on the path. -/
theorem Leads.earlier (t : X.Tidy m T) (h : X.Leads m T v) {l : ℕ} (b : l < v.view.length) (b' : l < 5) :
    ∃ u, X.Leads m T u ∧ TransGen (X.Steps T) u v ∧ u.view = v.view.take l ∧ u.Ends X.t := by
  have _ := t
  have len : (v.view.take l).length = l := by simp [b.le]
  have k : skipOf X.Γ (stepOn v (v.view.take l)) = [] := by
    rcases Sched.skip_cases (Γ := X.Γ) (stepOn v (v.view.take l)) with k | ⟨-, -, a, g, k⟩ | ⟨-, a, g, k⟩
    · exact k
    all_goals
      have := (ExactSeeds.Proof.step_tail (a := a) (g := g) (congrArg ExactSeeds.Proof.spot k)).length
      omega
  obtain ⟨u, lu, q, e, s, z⟩ := h.reach (List.take_prefix ..) k le_rfl (.inl (by omega))
  exact ⟨u, lu, q, e, (Sched.ends lu.grown).2 (by rw [s, z, Sched.after_one (path_after q.to_reflTransGen)])⟩
/-- With folds, the round before Shift holds Fetch. -/
theorem Leads.fetch (h : X.Leads m T v) {side : Bool} (s : v.step X.t = .shift side) (f : X.Γ.fast = false) (e : v.Ends X.t) :
    ∃ u, X.Leads m T u ∧ X.Steps T u v ∧ ∀ a (z : Seat X.Γ.σ) l, v.Active a → OnSide side z.1 → u.Holds X.t a (.plain .short (.fetch z l)) := by
  have s1 : v.sub = 1 := by simpa [s, lastOf, f] using (Sched.ends h.grown).1 e
  rcases h.cases with ⟨r, pl, d, -, -, rfl⟩ | ⟨u, x, y, l, t, c, rfl⟩
  · cases s1
  · have n : ¬ u.Ends X.t := fun n => by simp [Sched.next_sub, n] at s1
    have s0 : u.sub = 0 := by simpa [Sched.next_sub, n] using s1
    have su : u.step X.t = .shift side := (Sched.stays l.grown t n).2.symm.trans s
    refine ⟨u, l, ⟨x, y, t, c, rfl⟩, fun a z b ac o => ⟨Sched.active_back (.single ⟨x, y, t, rfl⟩) ac, ?_⟩⟩
    simp [su, f, s0, o]
/-- After the check on Band comes Release, which ends the run. -/
theorem after_third (h : X.Grown u) {g : ℕ} (s : u.step X.t = .verdict .third a g) (q : TransGen X.Follows u v) :
    v.step X.t = .release a := by
  obtain ⟨e, y, t, q⟩ := Sched.opens q
  have en : u.Ends X.t := by unfold Sight.Ends; rw [s]; trivial
  have sd : u.said X.t e = .pass := by unfold Sight.said; rw [s]
  have s' : stepOn (X.next u e y) u.view = .verdict .third a g := (Sched.step_on h (.single ⟨e, y, t, rfl⟩)).symm.trans s
  have r : stepOn (X.next u e y) (u.view ++ [.pass]) = .release a := by
    obtain ⟨base, hd, w1, a', g', z, A, H⟩ := ExactSeeds.Proof.step_at' s' trivial
    cases H with | third V m c d p => simpa [z, stepOn] using A.step (.banded V m c d p)
  have w : (X.next u e y).step X.t = .release a := by
    rw [← Sched.stepOn_self, Sched.moves en, sd, r]
    simpa [skipOf] using r
  rcases q.cases_head with rfl | ⟨_, ⟨_, _, t', _⟩, _⟩
  exacts [w, (t'.1.2 a w).elim]
end ExactSeeds.SlotRuns.Proof.Setup
