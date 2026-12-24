import MoulinMajority.Proof.Selection.Text
import MoulinMajority.Witness.Runs.Spec
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset MoulinMajority Moulin.Proof Common

theorem hides : Hides := by
  intro G ρ U stop aim k z c a hc h
  have hq : ¬ (a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) := by
    rintro ⟨h1, -, -, h4⟩
    rcases h with ⟨y, hy, hl⟩ | h
    · exact h4 y hy hl
    · simp [h] at h1
  simp only [step, answer, hc]
  split
  · exact absurd ‹_› hq
  · rw [StateT.run_pure]; exact PMF.pure_map _ _

theorem refuses : Refuses := by
  intro G ρ U stop aim k z j t h
  have hq : ¬ (t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.1.runs.length < G.maxRuns ∧ U.takes t j z.2 = true ∧
      (t.IsLeader j → z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)) := by
    rintro ⟨h1, h2, h3, h4, h5⟩
    rcases h with h | h | h | h | ⟨hl, hc⟩
    · exact h h1
    · exact h h2
    · omega
    · simp [h] at h4
    · exact absurd (h5 hl) (not_lt.2 hc)
  simp only [step, answer, mode', StateT.run_bind]
  rw [show (StateT.run (fun s => pure (U.takes t j s, s) : Laws U Bool) z.2) = pure (U.takes t j z.2, z.2) from rfl, pure_bind]
  dsimp only
  split
  · exact absurd ‹_› hq
  · rw [StateT.run_pure]; exact PMF.pure_map _ _

def small (k : ℕ) : Setup :=
  ⟨2 * k + 1, 1, 0, 0, 0, 0, univ.filter fun j => j.val < k, fun _ => 0, fun j => j.val + 1, fun _ => 2 * k + 1, fun _ => .c32⟩

theorem small_card_univ (k : ℕ) : #(univ : Finset (Party (small k))) = 2 * k + 1 := Finset.card_fin _
theorem mem_small_C {k : ℕ} {j : Party (small k)} : j ∈ (small k).corrupt ↔ j.val < k := by
  exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩

theorem mem_small_on {k ρ : ℕ} {j : Party (small k)} : j ∈ (small k).members ρ ↔ ρ = 0 := by
  exact ⟨fun h => (mem_filter.1 h).2.symm, fun h => mem_filter.2 ⟨mem_univ _, h.symm⟩⟩

theorem small_on_zero (k : ℕ) : (small k).members 0 = univ := by ext j; simp [mem_small_on]

theorem small_ok {k : ℕ} (h1 : 1 ≤ k) (h2 : 2 * k + 1 ≤ 32) : (small k).Ok := by
  refine ⟨fun j => ⟨by simp [small], by have := j.2; simp only [small] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [small]; exact Nat.succ_lt_succ hab
  · calc #((small k).members ρ ∩ (small k).corrupt) ≤ #(small k).corrupt := card_le_card inter_subset_right
      _ = k := by simp [small, Fin.card_filter_val_lt]; omega
      _ = (small k).f ρ := by simp [Setup.f, small]
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [small]; omega, by rw [small_on_zero, small_card_univ]; simp [small], by simp [small]⟩
    · left; ext j; simp [mem_small_on, hρ]

theorem small_card (k : ℕ) : #((small k).members 0 ∩ (small k).corrupt) = (small k).f 0 := by
  rw [small_on_zero, univ_inter]; simp [small, Setup.f, Fin.card_filter_val_lt]; omega

theorem setups : Setups := by
  intro t ht; simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact ⟨small 1, small_ok le_rfl (by norm_num), rfl, small_on_zero 1, small_card 1, by simp [small, Setup.f]⟩
  · exact ⟨small 2, small_ok (by norm_num) (by norm_num), rfl, small_on_zero 2, small_card 2, by simp [small, Setup.f]⟩

theorem liars_exist : CheatersExist := fun _ =>
  ⟨⟨Unit, (), fun _ _ => pure (⟨fun _ => .quiet, fun _ => ∅, ∅, 0, ⟨0, 0, 0, 0, 0⟩, 0, none, false, textSearch⟩, ()),
    fun _ _ => trivial⟩⟩

def one : Party (small 1) := ⟨1, by simp [small]⟩

end MoulinMajority.Witness
