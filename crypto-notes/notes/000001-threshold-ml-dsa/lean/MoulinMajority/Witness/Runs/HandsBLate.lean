import MoulinMajority.Witness.Runs.HandsBCalm
import MoulinMajority.Witness.Runs.HandsBStore
import MoulinMajority.Witness.Runs.HandsLate2
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem reach_step {P : Ask → Prop} {m n : ℕ} {j : Party G} (h : ReachAt P (m + 2) (lqS g t S own q₀ n j))
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hf : lqS g t S own q₀ n j = .send f k) :
    ReachAt P (m + 1) (lqS g t S own q₀ (n + 1) j) := by
  rw [hf] at h
  show ReachAt P (m + 1) (lateAtS g t S own q₀ (n + 1) j).2
  simp only [lateAtS]
  rw [show (lateAtS g t S own q₀ n j).2 = .send f k from hf]
  exact reachAt_served g _ (h _ _)

theorem reach_last {P : Ask → Prop} {n : ℕ} {j : Party G} (h : ReachAt P 1 (lqS g t S own q₀ n j))
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hf : lqS g t S own q₀ n j = .send f k)
    (hnf : lqS g t S own q₀ (n + 1) j ≠ .fail) : ∃ x ∈ (lateAtS g t S own q₀ (n + 1) j).1, P x := by
  rw [hf] at h
  have e : lateAtS g t S own q₀ (n + 1) j = servedLog g (k (lateViewS t S own (lqS g t S own q₀ n)).broadcast
      (lateGotS t S own (lqS g t S own q₀ n) j)) := by
    simp only [lateAtS]; rw [show (lateAtS g t S own q₀ n j).2 = .send f k from hf]; rfl
  rw [e]
  have hr := h (lateViewS t S own (lqS g t S own q₀ n)).broadcast (lateGotS t S own (lqS g t S own q₀ n) j)
  rw [reachAt_zero] at hr
  refine reaches_log g _ hr ?_
  rw [← e]; exact hnf

theorem hand_late_of {g : Oracles} {key : KeyInfo} {T : Table (trio 2)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 2)}
    {κ : Party (trio 2) → PrepResult (trio 2)} {w : World (trio 2)} {s : State (trio 2)}
    (hnf : ∀ n < 3, ∀ j, lqS g (th key) univ (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) n j ≠ .fail)
    (hnew : ∀ j ∈ (trio 2).members 1, lqS g (th key) univ (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) 3 j ≠ .fail) :
    HandLate g key T δ r κ w s := by
  have hK : ∀ j, Kinds (handKinds (th key)) (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ j) :=
    fun j => Kinds.map _ (kinds_handing (th key) j key 1 _)
  have h₀ : ∀ j, EveryL Calm1H Served (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ j) :=
    fun j => everyH_handQ _ key 1 j _
  refine ⟨lcalmS_of (th key) g univ _ _ (handKinds (th key)) hK h₀ (by simp [handKinds]) (fun _ _ => subset_univ _)
    (fun n hn j _ => hnf n hn j), fun j hj => ?_⟩
  have hev := lateAtS_every (th key) g univ (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s) _ h₀
  have hk := kinds_lqS (th key) g univ (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s) _ _ hK h₀
  have hl : (handKinds (th key)).length = 4 := rfl
  have h0 : ReachAt (StoreOf key 1) 3 (lqS g (th key) univ (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) 0 j) :=
    reachAt_served g _ (ReachAt.map _ (reachAt_handing (th key) j key 1 _))
  obtain ⟨f0, k0, hf0⟩ := fly_of_kinds (hk 0 j) (by omega) (hnf 0 (by omega) j) ((hev 0 j).2)
  have h1 := reach_step g (th key) univ _ _ (m := 1) h0 hf0
  obtain ⟨f1, k1, hf1⟩ := fly_of_kinds (hk 1 j) (by omega) (hnf 1 (by omega) j) ((hev 1 j).2)
  have h2 := reach_step g (th key) univ _ _ (m := 0) h1 hf1
  obtain ⟨f2, k2, hf2⟩ := fly_of_kinds (hk 2 j) (by omega) (hnf 2 (by omega) j) ((hev 2 j).2)
  obtain ⟨x, hx, no, sh, rfl⟩ := reach_last g (th key) univ _ _ h2 hf2 (hnew j hj)
  exact ⟨3, le_rfl, no, sh, hx⟩
end MoulinMajority.Witness
