import Gyre.Async.Proof.Runs.RunNet
import Gyre.Async.Proof.Runs.RunTrue

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

abbrev positions4 : List ℕ := [1, 2, 3, 4]

def pairs4 : List (ℕ × ℕ) := [(1, 2), (1, 3), (1, 4), (2, 1), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3)]

theorem mem_pairs4 {j k : ℕ} : (j, k) ∈ pairs4 ↔ j ∈ positions4 ∧ k ∈ positions4 ∧ j ≠ k := by
  simp only [pairs4, positions4, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
  omega

theorem pairs4_nodup : pairs4.Nodup := by decide

def acts4 (p : ℕ → ℕ) (b : ℕ → Local ℕ A) (r : ℕ → Res ℕ A) : List (ℕ × Local ℕ A × Res ℕ A) :=
  positions4.map fun j => (p j, b j, r j)

theorem acts4_filter_self {p : ℕ → ℕ} (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (b : ℕ → Local ℕ A)
    (r : ℕ → Res ℕ A) {j : ℕ} (hj : j ∈ positions4) :
    ((acts4 p b r).filter (·.1 = p j)).flatMap (·.2.2.facts) = (r j).facts := by
  have : (acts4 p b r).filter (·.1 = p j) = [(p j, b j, r j)] := by
    simp only [acts4, List.filter_map, Function.comp_def]
    have e : positions4.filter (fun k => decide (p k = p j)) = [j] := by
      rw [List.filter_congr (q := fun k => decide (k = j)) fun k hk => by
        simp only [decide_eq_decide]
        exact ⟨fun e => hinj k hk j hj e, fun e => e ▸ rfl⟩]
      simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    rw [e]; rfl
  rw [this]; simp

theorem acts4_filter_other {p : ℕ → ℕ} (b : ℕ → Local ℕ A) (r : ℕ → Res ℕ A) {pid : ℕ}
    (h : ∀ j ∈ positions4, pid ≠ p j) : (acts4 p b r).filter (·.1 = pid) = [] := by
  simp only [acts4, List.filter_eq_nil_iff, List.mem_map]
  rintro _ ⟨j, hj, rfl⟩
  simpa using (h j hj).symm

def jobs4 (p : ℕ → ℕ) (s : Sid ℕ A) (pay : ℕ → ℕ → Pay ℕ A) : List (Job ℕ A) :=
  pairs4.map fun q => ⟨p q.1, p q.2, s, q.1, q.2, pay q.1 q.2⟩

end JoinRun
end Gyre.Async
