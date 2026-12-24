import MoulinMajority.Witness.Controls.RunShowCopyHalfCalm
import MoulinMajority.Witness.Controls.RunShowCopyWalkRounds
import MoulinMajority.Witness.Controls.RunShowWalkFirst
import MoulinMajority.Witness.Controls.RunShowWalkLast
import MoulinMajority.Witness.Controls.RunShowWalkNoPad
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

def FlyTwo : Prop := ∀ (T : Table G3) (δ : Party G3 → ℕ → Pair) (j : Party G3), ∃ m k,
  Witness.after t3 j (LC t3 T δ walkR 2) = .send m k

theorem bodies_zero (T : Table G3) (δ : Party G3 → ℕ → Pair) : (![{}, {}, {}] : Party G3 → Message G3) = bodies T δ 0 := by
  funext j
  obtain ⟨k, hk⟩ := member_first t3 j
  have hb : bodies T δ 0 j = {} := by
    simp only [bodies, nextBody, Witness.after, LC, replies, List.map_nil, PartySteps.after_nil, hk]
  rw [hb]
  rcases seat3_cases j with rfl | rfl | rfl <;> rfl

theorem copyPays_show' (planned : Planned) (fly2 : FlyTwo) (T : Table G3)
    (δ : Party G3 → ℕ → Pair) (hb : ¬ BadAt T) :
    worthC own false Task.plan (copyMode T δ) (pay1 G3) A2 s1 = 1 := by
  have hm (j : Party G3) : ∃ k, own (Task.plan t3) t3 j = .send {} k := memberC_first true true true (Task.plan t3) t3 j
  unfold worthC
  rw [val_starts (α := Unit) own false T δ (fun g z => pay1 G3 g z.2) s1 hm, bodies_zero T δ]
  have haud : #(walkR 2).audited = t3.attempts ∧ (walkR 2).audited ⊆ range (2 * t3.attempts) := by
    refine ⟨?_, ?_⟩
    · simp [walkR, t3, Task.attempts, show (4 : Size).attempts = 4 from rfl]
    · intro x hx
      simp [walkR, t3, Task.attempts, show (4 : Size).attempts = 4 from rfl] at hx ⊢
      omega
  have hbad : ¬ Find.Bad t3 (Find.totals t3 (ownOf t3 T (dC t3 δ))) := by
    have e : Find.totals t3 (ownOf t3 T (dC t3 δ)) = Find.totals t3 (ownOf t3 T 0) := rfl
    rw [e]; exact hb
  obtain ⟨N, κ, hN30, hdone, hmin⟩ := walk_batch_first planned ok3 t3 t3_ok (by decide) rfl T (dC t3 δ) walkR haud hbad
  have hdone' : ∀ j ∈ t3.parties, Witness.after t3 j (LC t3 T δ walkR N) = .done κ := hdone
  have hmin' : ∀ n < N, ∀ j ∈ t3.parties, ∀ κ', Witness.after t3 j (LC t3 T δ walkR n) ≠ .done κ' := hmin
  have hcalm : CalmC t3 T δ walkR N := calm_of_doneC t3 T δ walkR rfl rfl (fun _ => κ) hdone' hmin'
  have hold (j : Party G3) : j ∈ t3.parties := by simp [t3_old]
  have hN3 : 3 ≤ N := by
    by_contra h
    push Not at h
    interval_cases N
    · obtain ⟨k, hk⟩ := member_first t3 s0
      have := hdone' s0 (hold s0)
      simp only [Witness.after, LC, replies, List.map_nil, PartySteps.after_nil, hk] at this
      cases this
    · obtain ⟨k, hk⟩ := afterC_one t3 T δ walkR rfl s0; rw [hdone' s0 (hold s0)] at hk; cases hk
    · obtain ⟨m, k, hk⟩ := fly2 T δ s0; rw [hdone' s0 (hold s0)] at hk; cases hk
  obtain ⟨w', hw', hl', hp', hv⟩ := val_rounds own false T δ (fun g z => pay1 G3 g z.2) s1 hcalm (w3 own)
    (half_start T δ walkR) rfl (N - 1) (by omega) (32 - N)
  rw [show (31 : ℕ) = 32 - N + (N - 1) by omega, hv, show 32 - N = 31 - N + 1 by omega]
  obtain ⟨m1, k1, hf1, -, -⟩ := hcalm.fly (N - 1) (by omega) s1' (hold s1')
  obtain ⟨m0, k0, hf0, -, -⟩ := hcalm.fly (N - 1) (by omega) s0 (hold s0)
  obtain ⟨m2, k2, hf2, -, -⟩ := hcalm.fly (N - 1) (by omega) s2 (hold s2)
  have hr (j : Party G3) : w'.runs[cIdx j]? = some (runAtC t3 T δ walkR (N - 1) j) := by
    simpa using hw'.runs j (hold j)
  have hlen (j : Party G3) : (runAtC t3 T δ walkR (N - 1) j).transcript.past.length = N - 1 := runAtC_len t3 T δ walkR _ j
  have htake := take_halfC t3 T δ walkR cIdx (N := N) (n := N - 1) (by omega) hcalm hw' (hold s1') (notMem_empty _) hf1
  have hkdone : k1 (VC t3 T δ walkR (N - 1)).broadcast (VC t3 T δ walkR (N - 1)).broadcast.list = .done κ := by
    have := hdone' s1' (hold s1')
    rw [show N = N - 1 + 1 by omega, afterC_succ, hf1] at this
    simpa [PartySteps.after_nil] using this
  rw [hkdone] at htake
  have hdgN : (⟨(runAtC t3 T δ walkR (N - 1) s1').transcript.task, (VC t3 T δ walkR (N - 1)).broadcast ::
      (runAtC t3 T δ walkR (N - 1) s1').transcript.past⟩ : Transcript G3) = DC t3 T δ walkR (N - 1 + 1) := by
    rw [runAtC_dg]; simp [DC, LC_succ]
  have hridj (j : Party G3) : (runAtC t3 T δ walkR (N - 1) j).transcript.sid = some (rid₀C t3 T δ walkR) := by
    rw [runAtC_dg, show N - 1 = N - 2 + 1 by omega, DC_rid]
  have hwait (j : Party G3) (m : Outgoing G3 (PartyState G3)) (k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3))
      (h : Witness.after t3 j (LC t3 T δ walkR (N - 1)) = .send m k) : (runAtC t3 T δ walkR (N - 1) j).wait.isSome := by
    rw [(runAtC_wait t3 T δ walkR h (fun h0 => by omega)).1]; rfl
  have ht (j : Party G3) : (runAtC t3 T δ walkR (N - 1) j).transcript.task = t3 := by rw [runAtC_dg]; rfl
  have hpne (j : Party G3) : (runAtC t3 T δ walkR (N - 1) j).transcript.past ≠ [] := by
    intro h; have := hlen j; rw [h] at this; simp at this; omega
  exact copy_last_round own false T δ (31 - N) (N - 1) (bodies T δ (N - 1)) w' _ _ _ κ (rid₀C t3 T δ walkR)
    (hr s0) (hr s1') (hr s2) (runAtC_seat ..) (runAtC_seat ..) (runAtC_seat ..) (ht s1') htake
    (by rw [hlen]; omega) (fun h => absurd h.1 (by rw [hlen]; omega))
    ((congrArg Transcript.sid hdgN).trans (DC_rid t3 T δ walkR (N - 1))) (hridj s0) (hridj s2)
    (hw'.table (.inl (by omega))) (by rw [hp']; rfl)
    (hw'.named _ (List.mem_of_getElem? (hr s0))) (hw'.named _ (List.mem_of_getElem? (hr s1')))
    (hw'.named _ (List.mem_of_getElem? (hr s2)))
    (fun o => kept_pad_zero univ _ 4 s1' _ (hdone' s1' (hold s1')) s1' o 0)
    (hwait s0 m0 k0 hf0) (by rw [ht]; decide) (hpne s0) (fun h => absurd h (by decide))
    (hwait s2 m2 k2 hf2) (by rw [ht]; decide) (hpne s2) (fun h => absurd h (by decide))
end MoulinMajority.Ablation.Game
