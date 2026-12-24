import ExactSeeds.Robust.Proof.SchedAudit
/-! The rounds of a commit and of a reveal, and the rounds next to them. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

/-- A round of a commit or of a reveal holds no place. -/
theorem tally_empty (s : u.step X.t = .commit k a g ∨ u.step X.t = .reveal k a g) : ¬ u.Holds X.t a' z := fun q => by
  by_cases n : ∀ c x, z ≠ .plain c x
  · obtain ⟨i, t⟩ := (holds_clock q n).1
    rcases s with s | s <;> simpa [s] using clock_iff.1 t
  simp only [ne_eq, not_forall, not_not] at n
  obtain ⟨c, x, rfl⟩ := n
  rcases s with s | s <;> cases c <;> cases x <;> simp [Sight.Holds, s] at q
theorem reveals_silent (q : u.Reveals X.t) : u.check X.t = none ∧ ∀ a z, ¬ u.Holds X.t a z :=
  let ⟨_, _, _, s⟩ := q; ⟨by simp only [Sight.check, s], fun _ _ => tally_empty (.inr s)⟩
/-- The round of the last Mark in Table 2 holds marks of the first attempt only. -/
theorem early_marks (s : u.step X.t = .mark true) (f : u.full = true) (o : u.mode = .one) (q : u.Holds X.t a z) :
    a = 0 ∧ ∃ x, z = .plain .two (.mark x) := by
  obtain ⟨r, k, -⟩ := step_own s trivial
  have l := ((active_iff k).1 (holds_active k q)).1
  rw [(run_one k).1 o] at l
  refine ⟨by omega, ?_⟩
  by_cases n : ∀ c x, z ≠ .plain c x
  · obtain ⟨c, t⟩ := (holds_clock q n).2
    cases f.symm.trans t.1
  simp only [ne_eq, not_forall, not_not] at n
  obtain ⟨c, x, rfl⟩ := n
  cases c <;> cases x <;> first | exact ⟨_, rfl⟩ | simp [Sight.Holds, s] at q
theorem ends_of (h : u.step X.t = s) (n : (∀ b, s ≠ .shift b) ∧ ∀ a g, s ≠ .levels a g) : u.Ends X.t := by
  unfold Sight.Ends
  split
  exacts [(n.1 _ (h.symm.trans ‹_›)).elim, (n.2 _ _ (h.symm.trans ‹_›)).elim, trivial]
/-- A round that ends its step leads to the step at its reply, if this step is not the levels. -/
theorem step_next (n : u.Ends X.t) (h : stepOn (X.next u e y) (u.view ++ [u.said X.t e]) = s) (m : ∀ a g, s ≠ .levels a g) :
    (X.next u e y).step X.t = s := by
  rw [← stepOn_self, moves n, h]
  rcases skip_cases (u := u) s with j | ⟨-, -, a, g, j⟩
  · rw [j, List.append_nil, h]
  · exact (m a g j).elim
theorem forced (q : u.check X.t ≠ none ∨ u.Reveals X.t) (t : X.Takes u e y) (n : (X.next u e y).step X.t ≠ .stop) : e = 0 := by
  funext i z
  have part : e i z = e.on i z := by simp [Msg.on]
  change e i z = 0
  rw [part]
  by_cases m : u.Holds X.t i z
  swap
  · exact on_zero t m
  obtain ⟨x, q⟩ := Option.ne_none_iff_exists'.1 (q.resolve_right fun q => (reveals_silent q).2 _ _ m)
  rcases check_iff.1 q with ⟨k, a, g, s, -⟩ | ⟨s, f, o, -⟩
  · exact (tally_empty (.inl s) m).elim
  obtain ⟨i0, x, rfl⟩ := early_marks s f o m
  obtain ⟨r, k, s'⟩ := step_own s trivial
  obtain ⟨w1, s1, φ, s2, hv, -⟩ := step_mark_true.1 s'
  obtain ⟨φ', sd, hφ⟩ : ∃ φ', u.said X.t e = .marks φ' ∧ φ' 0 x.1 x.2 = e.on 0 (.plain .two (.mark x)) := by
    unfold Sight.said
    rw [s]
    exact ⟨_, rfl, by simp⟩
  by_contra c
  have none : r.unmarked [φ, φ'] = [] := List.eq_nil_iff_forall_not_mem.2 fun j hj => by
    have := mem_unmarked.1 hj
    have l := this.1
    rw [(run_one k).1 o] at l
    obtain rfl : j = 0 := by omega
    rw [i0, ← hφ, this.2 φ' (by simp)] at c
    exact c rfl
  refine n (step_next (ends_of s (by simp)) ?_ (by simp))
  rw [on_run (next_key.trans k), hv, sd]
  exact (step_five ..).trans (by rw [none]; rfl)
/-- The root of a tally leads from the commit to the reveal. -/
theorem commit_tick (h : stepOn v w = .commit k a g) : stepOn v (w ++ [.tick]) = .reveal k a g := by
  rcases q : v.key with r | l
  · rw [on_run q] at h ⊢
    obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
    cases H with
    | commit c => simpa using A.step (.first c)
    | count V c => simpa using A.step (.second V c)
    | passes V m c d p => simpa using A.step (.third V m c d p)
  · rw [on_audit q] at h ⊢
    have := audit_commit.1 h
    exact audit_reveal.2 ⟨by simp [this.1], this.2⟩
theorem commit_next (h : X.Grown u) (q : u.check X.t ≠ none) (p : X.Follows u v) (n : v.step X.t ≠ .stop) : v.Reveals X.t := by
  have so := step_on h (.single p)
  obtain ⟨e, y, t, rfl⟩ := p
  obtain ⟨x, q⟩ := Option.ne_none_iff_exists'.1 q
  rcases check_iff.1 q with ⟨k, a, g, s, -⟩ | ⟨s, f, o, -⟩
  · have : u.said X.t e = .tick := by unfold Sight.said; rw [s]
    exact ⟨k, a, g, step_next (ends_of s (by simp)) (this ▸ commit_tick (so.symm.trans s)) (by simp)⟩
  · obtain ⟨r, k, s'⟩ := step_own s trivial
    obtain ⟨w1, s1, φ, s2, hv, -⟩ := step_mark_true.1 s'
    obtain ⟨φ', sd⟩ : ∃ φ', u.said X.t e = .marks φ' := by unfold Sight.said; rw [s]; exact ⟨_, rfl⟩
    have E := ends_of s (by simp)
    have j := on_run (v := X.next u e y) (w := u.view ++ [u.said X.t e]) k
    have : stepOn (X.next u e y) (u.view ++ [u.said X.t e]) = r.tail w1 ((X.next u e y).hints X.t) (r.unmarked [φ, φ'])
        (List.range r.gates.length) [] := by rw [j, hv, sd]; rfl
    rcases tail_start with b | ⟨a, g, b | b⟩ <;> rw [b] at this
    · exact (n (step_next E this (by simp))).elim
    · have := (step_levels (j.symm.trans this)).1
      rw [(run_short k).2 ⟨f, o⟩] at this
      cases this
    · exact ⟨_, a, g, step_next E this (by simp)⟩
/-- A view at a step other than Shift, the levels and the commit of check 1 follows from the view before by its reply alone. -/
theorem view_back (h : X.Grown u) (t : X.Takes u e y) (q : (X.next u e y).step X.t = s)
    (n : (∀ b, s ≠ .shift b) ∧ (∀ a g, s ≠ .levels a g) ∧ ∀ a g, s ≠ .commit .first a g) :
    (X.next u e y).view = u.view ++ [u.said X.t e] := by
  have E : u.Ends X.t := by_contra fun m => m (ends_of ((stays h t m).2.symm.trans q) ⟨n.1, n.2.1⟩)
  rcases skip_cases (u := u) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, a, g, b⟩
  · rw [moves E, j, List.append_nil]
  · rw [← stepOn_self, moves E, j, on_tick b] at q
    exact (n.2.2 a g q.symm).elim
theorem before_reveal (h : X.Grown u) (p : X.Follows u v) (q : v.step X.t = .reveal k a g) : u.check X.t = some (u.test k a) := by
  have so := step_on h (.single p)
  obtain ⟨e, y, t, rfl⟩ := p
  have b := view_back h t q (by simp)
  refine checks_iff.2 ⟨k, a, ?_, rfl⟩
  rcases n : u.key with r | l
  · have q' := (step_run (next_key.trans n)).symm.trans q
    by_cases c : k = .early
    · subst c
      have S : Shape r _ a g := step_tail (by rw [q']; rfl)
      have m := S.mark (e := (X.next u e y).hints X.t)
      obtain ⟨sh, l⟩ := step_early_short q'
      rw [b] at m l
      rw [List.take_left' (by simpa using l)] at m
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, z, -⟩ := S
      exact .inr ⟨so.trans ((on_run (next_key.trans n)).trans m), ((run_short n).1 sh).1, ((run_short n).1 sh).2, rfl, z sh⟩
    · obtain ⟨w, j, m⟩ := step_reveal q' c
      obtain ⟨rfl, -⟩ := List.append_inj' (b.symm.trans j) rfl
      exact .inl ⟨g, so.trans ((on_run (next_key.trans n)).trans m)⟩
  · have := audit_reveal.1 ((step_audit (next_key.trans n)).symm.trans q)
    rw [b] at this
    exact .inl ⟨g, (step_audit n).trans (audit_commit.2 ⟨by simpa using this.1, this.2⟩)⟩
theorem after_check (h : X.Grown u) (p : X.Follows u v) (q : (∃ a g, v.step X.t = .low a g) ∨ (∃ a g D, v.step X.t = .band a g D) ∨
    ∃ a, v.step X.t = .release a) : u.Reveals X.t := by
  have last : v.view.getLast? = some .pass := by
    rcases q with ⟨a, g, s⟩ | ⟨a, g, D, s⟩ | ⟨a, s⟩ <;> obtain ⟨r, -, s⟩ := step_own s trivial
    · obtain ⟨w, e, -⟩ := step_low s; rw [e]; simp
    · obtain ⟨w, V, w1, e, -⟩ := step_band s; rw [e]; simp
    · obtain ⟨w, V, w1, g, -, -, -, -, -, ⟨e, -⟩ | ⟨m, e, -⟩⟩ := step_release s <;> rw [e] <;> simp
  obtain ⟨e, y, t, rfl⟩ := p
  rw [view_back h t rfl (by rcases q with ⟨a, g, s⟩ | ⟨a, g, D, s⟩ | ⟨a, s⟩ <;> simp [s])] at last
  have : u.said X.t e = .pass := by simpa using last
  unfold Sight.said at this
  unfold Sight.Reveals
  generalize u.step X.t = s at this
  cases s <;> simp at this ⊢
end ExactSeeds.Robust.Proof.Sched
