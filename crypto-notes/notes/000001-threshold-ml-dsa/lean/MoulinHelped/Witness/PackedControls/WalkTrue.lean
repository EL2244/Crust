import MoulinHelped.Proof.Packed.SizeBounds
import MoulinHelped.Witness.PackedControls.WalkBuild
import MoulinHelped.Witness.PackedControls.WalkRun
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} (C : Copy) (ρ : Task G → Plan) (t : Task G) (T : Table G) (γ : ℕ → Broadcast G)
  (p : ℕ → Party G → Private G) (v : Party G → ℕ → Pair)

theorem runC_own_succ (n : ℕ) (j : Party G) : (runC C ρ t T γ p v (n + 1) j).own =
    (Witness.heard (runC C ρ t T γ p v n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC C ρ t T γ p v n j))).own := by
  simp only [runC]; split <;> rfl
theorem runC_own_zero (j : Party G) : (runC C ρ t T γ p v 0 j).own = (⟨fun _ => none, 0, ∅⟩, 0) := by
  simp only [runC]; split <;> rfl

section True
variable {C t} {r : ℕ → Broadcast G} {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → MoulinMajority.Vals}
  {Gv : Gives G}

theorem runC_dg_len (n : ℕ) (j : Party G) : (runC C ρ t T γ p v n j).transcript.past.length = n := by
  rw [runC_dg]; simp [LW_length]

theorem runC_handed (j : Party G) : ∀ n, (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n j).own.1.received =
    ((buildS t r T K δ bump (saidC t C) Gv n).2 j).received
  | 0 => by rw [runC_own_zero]; rfl
  | n + 1 => by
    rw [runC_own_succ]
    simp only [Witness.heard, runC_dg, List.length_reverse, LW_length]
    rw [runC_handed j n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Task.hands_zero]
      show _ = t.receives (0 + 1 - 1) _ _
      rw [Task.hands_zero]
    · show t.receives n _ _ = t.receives (n + 1 - 1) _ _
      rw [Nat.add_sub_cancel]
      congr 1
      funext b i
      simp only [pC, show n + 1 ≠ 1 by omega, ne_eq, not_false_eq_true, true_and]
      rfl

theorem runC_named (ok : Ok t) (j : Party G) : ∀ n, 1 ≤ n →
    (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n j).own.1.named = fun i => if i ∈ G.corrupt then some (K j i) else none
  | 0, h => absurd h (by omega)
  | 1, _ => by
    rw [runC_own_succ]
    obtain ⟨S, key, K', k', w', T', rfl⟩ := Task.packed ok.packed
    funext i
    simp only [Witness.heard, runC_dg, List.length_reverse, LW_length, if_true, pC, Task.receivers]
    by_cases hi : i ∈ G.corrupt <;> simp [hi]
  | n + 2, _ => by
    rw [runC_own_succ]
    simp only [Witness.heard, runC_dg, List.length_reverse, LW_length, show n + 1 ≠ 0 by omega, if_false]
    exact runC_named ok j (n + 1) (by omega)

theorem runC_dith (ok : Ok t) (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) {j : Party G} (hj : j ∈ hon t) : ∀ n, 2 ≤ n →
    (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n j).own.2 = δ j
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
    rw [runC_own_succ]
    simp only [Witness.heard, dithC]
    have htr : t.attempts ≠ 0 := by have := ok.facts.K4; omega
    by_cases hr : j ∈ t.rounders
    · simp [hr, htr]
    · rw [if_neg (by simp [hr]), runC_own_succ]
      simp only [Witness.heard, dithC, show ¬ (0 = 1 ∧ j ∈ t.rounders ∧ t.attempts ≠ 0) by omega, if_false, runC_own_zero]
      exact (hδ0 j hj hr).symm
  | n + 3, _ => by
    rw [runC_own_succ]
    simp only [Witness.heard, dithC, show ¬ (n + 2 = 1 ∧ j ∈ t.rounders ∧ t.attempts ≠ 0) by omega, if_false]
    exact runC_dith ok hδ0 hj (n + 2) (by omega)

theorem body_true (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0)
    {j : Party G} (hj : j ∈ hon t) {n : ℕ} (hn : n ≤ 17) :
    (C.sent t (γC t r T K δ bump Gv C) j (n + 1)).body
      (ownT T (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n j)) = histC C t r T K δ bump Gv (n + 1) j := by
  have hk : t.slots ≠ 0 := ok.packed
  have hjC : j ∉ G.corrupt := (mem_sdiff.1 ((mem_hon t).1 hj)).2
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [histC, saidC, C.one, ite_self]
  show _ = if j ∈ t.parties then (C.sent t (γC t r T K δ bump Gv C) j (n + 1)).body (oC t r T K δ bump Gv C j) else {}
  rw [if_pos (mem_sdiff.1 ((mem_hon t).1 hj)).1]
  refine C.causal G t ok _ j (n + 1) _ _ (fun e he => hgo e (by omega)) ?_ (fun h3 => ?_) fun b x hx => ?_
  · funext i
    simp only [ownT, runC_named ρ T ok j n hn0]
    rw [show (oC t r T K δ bump Gv C j).streams = (own₀C T K δ j).streams from buildS_keys t r T K δ bump _ Gv 18 j]
    by_cases hi : i ∈ G.corrupt <;> simp [hi, own₀C, hjC, runC_seat]
  · simp only [ownT]
    rw [runC_dith ρ T ok hδ0 hj n (by omega)]
    exact (buildS_dith t r T K δ bump _ Gv 18 j).symm
  · simp only [ownT]
    rw [runC_handed ρ T j n]
    exact (buildS_handed r T K δ bump _ Gv hk (show n ≤ 18 by omega) b j hx).symm
end True
end MoulinHelped.Packed.Ablation.Walk
