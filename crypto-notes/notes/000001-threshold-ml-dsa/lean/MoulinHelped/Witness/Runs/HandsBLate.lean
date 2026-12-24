import MoulinHelped.Witness.Runs.HandsBStore
import MoulinHelped.Witness.Runs.HandsLate2
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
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

theorem testers_th (key : KeyInfo) : (th key).testers = (trio 2).members 1 := by
  unfold Task.testers; exact if_neg (show ¬ (trio 2).members 1 = ∅ by decide)

theorem lcalm_hand {G : Setup} (g : Oracles) (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (own : Party G → OutputShares) (no : Party G → ℕ)
    (hne : G.members ρ ≠ ∅)
    (hnf : ∀ n < 6, ∀ j ∈ G.members ρ, lqS g (.reshare Sh key ρ) (G.members ρ) own
      (fun j => (fun _ => none) <$> resharing (.reshare Sh key ρ) j key ρ (no j)) n j ≠ .fail) :
    LCalmS g (.reshare Sh key ρ) (G.members ρ) own (fun j => (fun _ => none) <$> resharing (.reshare Sh key ρ) j key ρ (no j)) 6 := by
  have hK : ∀ j, Kinds (handKinds (.reshare Sh key ρ : Task G))
      ((fun _ => none) <$> resharing (.reshare Sh key ρ) j key ρ (no j) : PostCommit G (Option ReadyBatch)) :=
    fun j => Kinds.map _ (kinds_handing _ j key ρ _)
  have h₀ : ∀ j, EveryL Calm1H Served ((fun _ => none) <$> resharing (.reshare Sh key ρ : Task G) j key ρ (no j) : PostCommit G (Option ReadyBatch)) :=
    fun j => EveryL.map _ (everyH_handing _ j key ρ _)
  have htS : (Task.reshare Sh key ρ : Task G).testers = G.members ρ := by unfold Task.testers; exact if_neg hne
  have hecho : ∀ e ∈ handKinds (.reshare Sh key ρ : Task G), e.1 ⊆ G.members ρ := by
    intro e he
    simp only [handKinds, htS, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact empty_subset _ | exact subset_rfl
  exact lcalmS_of _ g (G.members ρ) _ _ (handKinds (.reshare Sh key ρ : Task G)) hK h₀ (by simp [handKinds]) hecho hnf

theorem hand_late_of {g : Oracles} {key : KeyInfo} {T : Table (trio 2)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 2)}
    {κ : Party (trio 2) → PrepResult (trio 2)} {w : World (trio 2)} {s : State (trio 2)}
    (hnf : ∀ n < 6, ∀ j ∈ (trio 2).members 1, lqS g (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) n j ≠ .fail) :
    HandLate g key T δ r κ w s := by
  have hK : ∀ j, Kinds (handKinds (th key)) (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ j) :=
    fun j => Kinds.map _ (kinds_handing (th key) j key 1 _)
  have h₀ : ∀ j, EveryL Calm1H Served (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ j) :=
    fun j => everyH_handQ _ key 1 j _
  have hecho : ∀ e ∈ handKinds (th key), e.1 ⊆ (trio 2).members 1 := by
    intro e he
    simp only [handKinds, testers_th, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact empty_subset _ | exact subset_rfl
  refine ⟨lcalmS_of (th key) g ((trio 2).members 1) _ _ (handKinds (th key)) hK h₀ (by simp [handKinds]) hecho hnf, fun j hj => ?_⟩
  have hev := lateAtS_every (th key) g ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s) _ h₀
  have hk := kinds_lqS (th key) g ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s) _ _ hK h₀
  have hl : (handKinds (th key)).length = 6 := rfl
  have h0 : ReachAt (StoreOf key 1) 5 (lqS g (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) 0 j) :=
    reachAt_served g _ (ReachAt.map _ (reachAt_handing (th key) j key 1 _))
  have fly (n : ℕ) (hn : n < 6) := fly_of_kinds (hk n j) (by omega) (hnf n hn j hj) ((hev n j).2)
  obtain ⟨f0, k0, hf0⟩ := fly 0 (by omega)
  have h1 := reach_step g (th key) _ _ _ (m := 3) h0 hf0
  obtain ⟨f1, k1, hf1⟩ := fly 1 (by omega)
  have h2 := reach_step g (th key) _ _ _ (m := 2) h1 hf1
  obtain ⟨f2, k2, hf2⟩ := fly 2 (by omega)
  have h3 := reach_step g (th key) _ _ _ (m := 1) h2 hf2
  obtain ⟨f3, k3, hf3⟩ := fly 3 (by omega)
  have h4 := reach_step g (th key) _ _ _ (m := 0) h3 hf3
  obtain ⟨f4, k4, hf4⟩ := fly 4 (by omega)
  obtain ⟨x, hx, no, sh, rfl⟩ := reach_last g (th key) _ _ _ h4 hf4 (hnf 5 (by omega) j hj)
  exact ⟨5, le_rfl, no, sh, hx⟩
end MoulinHelped.Witness
