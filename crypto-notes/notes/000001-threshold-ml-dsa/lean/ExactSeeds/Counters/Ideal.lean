import ExactSeeds.Shares.Proof.HonestCourseRounds
import ExactSeeds.Statement.Completes
/-! # The count of rounds in the honest coordinator over the ideal engine

The coordinator allows `6 k + 6` rounds for `k` attempts. Each larger count gives the same program, because the schedule ends sooner
on all answers. -/
noncomputable section
namespace ExactSeeds.Counters
open Classical Finset Function Common
open ExactSeeds.Proof (Late step_at' step_early)
open ExactSeeds.Shares.Proof.Course (blocks_le head_le)
variable {Γ : Profile}

theorem view_le {r : RunReq Γ.N} {E v s} (e : step Γ r E v = s) (a : s ≠ .stop) (b : ∀ a, s ≠ .release a) : v.length ≤ 6 * r.attempts.length + 4 := by
  by_cases l : Late s
  · obtain ⟨base, hd, w1, a, i, rfl, ⟨x, φ, x', φ', bs, rfl, hb, hk, -⟩, K⟩ := step_at' e l
    have := (blocks_le hb).1
    have := (head_le K b).1
    have := (List.getElem?_eq_some_iff.1 hk).1
    have : (unmarked r [φ, φ']).length ≤ r.attempts.length := (List.length_filter_le _ _).trans (by simp)
    simp; omega
  · obtain e | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ := step_early e l
    · exact (a e).elim
    all_goals simp
theorem rounds_reach (H : Bytes → Out) (ρ : Rule) (C : Finset (Fin Γ.N)) (pk : Online.Key) (r : RunReq Γ.N) (k : ℕ) :
    ∀ n n' v last, v.length ≤ 6 * r.attempts.length + 5 → 6 * r.attempts.length + 6 ≤ v.length + n → 6 * r.attempts.length + 6 ≤ v.length + n' →
      Completes.rounds H Γ ρ C pk r k n v last = Completes.rounds H Γ ρ C pk r k n' v last := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; omega
  | succ n ih =>
    intro n' v last a b c
    obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
    simp only [Completes.rounds]
    refine congrArg _ (funext fun ch => ?_)
    generalize e : step Γ r _ v = s
    have key (g : s ≠ .stop ∧ ∀ a, s ≠ .release a) (x : Reply) (y) := ih n' (v ++ [x]) y (by have := view_le e g.1 g.2; simp; omega)
      (by simp; omega) (by simp; omega)
    clear e
    split <;> first | rfl | simp only [key ⟨nofun, nofun⟩]
/-- **Runs over the ideal engine.** Each count of rounds from the allowed one on gives the same program. -/
theorem rounds_same (H : Bytes → Out) (ρ : Rule) (C : Finset (Fin Γ.N)) (pk : Online.Key) (r : RunReq Γ.N) (k n : ℕ)
    (l : 6 * r.attempts.length + 6 ≤ n) :
    Completes.rounds H Γ ρ C pk r k (6 * r.attempts.length + 6) [] .done = Completes.rounds H Γ ρ C pk r k n [] .done :=
  rounds_reach H ρ C pk r k _ _ _ _ (Nat.zero_le _) (by simp) (by simpa using l)
end ExactSeeds.Counters
