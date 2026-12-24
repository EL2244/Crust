import MoulinHelped.Sealed.Proof.Inner.Top
/-! # A set-up with no batch leaves four rounds untouched -/
open MoulinMajority MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals.Core MoulinHelped.Linking.Mch
variable {G : Setup} {o : Oracles} {α : Type}

theorem settle_fast (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : At o (·.2.fast = s.fast) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle]; cases s.runs[c]?
    · exact at_pure rfl
    refine at_bind (P := (·.2.fast = s.fast)) ?_ fun r u => u ▸ ih r.1 r.2
    cases x <;> first | exact at_map (at_any fun _ => rfl) | exact at_pure rfl
  | send f k => rw [State.settle]; cases s.runs[c]? <;> exact at_pure rfl
  | done | fail => exact at_pure rfl
theorem enter_fast (e : Entry G) (s : State G) : At o (·.2.fast = s.fast) (State.enter realHooks e s) := by
  unfold State.enter; dsimp only
  split
  · exact at_bind (at_true _) fun _ _ => settle_fast _ _ _
  all_goals exact settle_fast _ _ _
theorem fast_step {z z' : GameState G} (x : Move G) {y} (e : z.2.fast.waits = []) (nw : ¬ isWave x) (d : Approvals.Does o x z y z') : z'.2.fast = z.2.fast := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_at (U := fun r => r.2.fast = s.fast) d (at_pure rfl)
  | abort e =>
    refine does_at (U := fun r => r.2.fast = s.fast) d ?_
    rw [answer_stop]
    rcases w.runs[e]? with _ | a <;> exact at_pure rfl
  | start j t =>
    refine does_at (U := fun r => r.2.fast = s.fast) d ?_
    rw [answer_start]
    refine at_then o (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
    cases u
    split_ifs <;> exact at_pure rfl
  | reply e r p =>
    refine does_at (U := fun r => r.2.fast = s.fast) d ?_
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact at_pure rfl
    rcases ha : w.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure rfl
    rw [answer_reply _ _ _ ha hh]
    refine at_then o (P := fun y => y.2 = s) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure rfl
      · dsimp only; split_ifs
        exacts [at_pure rfl, at_map (at_map (at_any fun _ => rfl))]
    obtain rfl : s₁ = s := u
    refine at_then o (P := fun y => y.2 = s₁) ?_ fun dv s₂ u => ?_
    · split_ifs
      exacts [at_map (at_any fun _ => rfl), at_pure rfl]
    obtain rfl : s₂ = s₁ := u
    cases k with
    | ask x _ => exact x.elim
    | fail => exact at_pure rfl
    | send m k => exact at_pure rfl
    | done κ =>
      rw [settle_done]
      rcases hI : ({ heard a r p dv with result := some κ } : PrepRun G).transcript.sid with _ | I
      · rw [pass_none (h := hI)]; exact at_pure rfl
      rw [pass_eq (h := hI)]
      refine at_then o (P := fun y => y.2 = s₂) ?_ fun w' s' u => ?_
      · unfold World.firstAt; split_ifs
        exacts [at_pure rfl, at_map (at_map (at_pure rfl))]
      · obtain rfl : s' = s₂ := u
        exact at_map (enter_fast _ _)
  | online x =>
    cases x with
    | ora => exact does_at (U := fun r => r.2.fast = s.fast) d (at_map (at_map (at_any fun _ => rfl)))
    | look => exact does_at (U := fun r => r.2.fast = s.fast) d (at_map (at_pure rfl))
    | sign | fastSign => exact (nw rfl).elim
    | peek c r =>
      exact congrArg _ (does_after (U := fun r => r.2 = s) d (by
        unfold State.answer; dsimp only; split
        exacts [at_map (at_any fun _ => rfl), at_pure rfl])).2
    | fastNext c r x =>
      exact (does_after (U := fun r => r.2.fast = s.fast) d (by
        have : s.fast.waits.lookup c = none := by rw [show s.fast.waits = [] from e]; rfl
        rcases ha : s.runs[c]? with _ | a <;> simp only [State.answer, ha, this] <;> exact at_pure rfl)).2
    | next c r p =>
      exact (does_after (U := fun r => r.2.fast = s.fast) d (by
        rcases ha : s.runs[c]? with _ | a
        · simp only [State.answer, ha]; exact at_pure rfl
        rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
        exacts [at_pure rfl, at_pure rfl, settle_fast _ _ _])).2
theorem driven_fast (hG : G.Ok) (o : Oracles) (p : Moves G α) : ∀ z : GameState G, Law.Calls startsBatch p 0 → Good z → NoBatch z →
    z.2.fast = {} → At o (fun r => r.2.2.fast = {}) (p.serve core z) := by
  induction p with
  | ret a => exact fun z _ _ _ v => at_pure v
  | draw q k ih =>
    intro z c₁ u nb v r mr
    obtain ⟨b, hb, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    exact ih b z (c₁ b hb) u nb v r mr
  | ask x k ih =>
    intro z c₁ u nb v
    have no : startsBatch x = false := by simpa using c₁.1
    have st : ∀ j S key K, x ≠ .start j (.batch S key K) := fun _ _ _ _ e => by subst e; cases no
    refine at_bind (P := (· ∈ (fixed o (core x z)).support)) (fun _ m => m) fun y d => ?_
    obtain ⟨u', -⟩ := good_step hG x (.inr nb) u (y := y.1) (z' := y.2) d
    obtain ⟨nb', wv⟩ := nobatch_step hG x u nb (y := y.1) (z' := y.2) d st
    refine ih y.1 y.2 (by simpa [no] using c₁.2 y.1) u' nb' ?_
    by_cases w : isWave x
    · rw [wv w]; exact v
    · rcases Does.old (o := o) (x := x) (z := z) (y := y.1) (z' := y.2) d with e | d
      · rw [e]; exact v
      · rw [fast_step x (by rw [v]) w d]; exact v
end MoulinHelped.Sessions
