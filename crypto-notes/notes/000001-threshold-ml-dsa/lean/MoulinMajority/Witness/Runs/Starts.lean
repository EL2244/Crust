import MoulinMajority.Witness.Runs.Half
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem runAt_zero (j : Party G) : ∃ k, t.plan.party t j = .send {} k ∧ runAt t T δ r 0 j = fresh t j k := by
  obtain ⟨k, hk⟩ := member_first t j
  exact ⟨k, hk, by simp only [runAt, hk]⟩

theorem Leads_unique {i j : Party G} (hi : t.IsLeader i) (hj : t.IsLeader j) : i = j := by
  unfold Task.IsLeader at hi hj; rw [hi] at hj; exact WithTop.coe_injective hj

theorem starts (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (ht : t.Ok) (s : State G × Bool) (hs : ∀ j ∈ t.parties, (later G g).takes t j s = true) :
    ∀ (l : List (Party G)) (w : World G), l.Nodup → (∀ j ∈ l, j ∈ t.parties) → w.runs.length + l.length ≤ G.maxRuns →
    (∀ j ∈ l, t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) →
    ∃ w', Path Task.plan g (w, s) (l.map (.start · t)) (w', s) ∧ w'.runs = w.runs ++ l.map (runAt t T δ r 0) ∧
      w'.tags = w.tags ∧ w'.tables = w.tables ∧ w'.committed = w.committed
  | [], w, _, _, _, _ => ⟨w, .nil _, by simp, rfl, rfl, rfl⟩
  | j :: l, w, hnd, hl, hn, hc => by
    obtain ⟨k, hk, hr⟩ := runAt_zero t T δ r j
    have hj := hl j List.mem_cons_self
    have hst := start_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s j t ht (by simp [hj, hC])
      (by simp at hn; omega) (hs j hj) (hc j List.mem_cons_self) hk
    have hp₁ := Path.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hr', htg, htb, hpa⟩ := starts hP hδ hC ht s hs l { w with runs := w.runs ++ [fresh t j k] }
      (List.nodup_cons.1 hnd).2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (by simp at hn ⊢; omega)
      (fun i hi hL => by
        have hij : i ≠ j := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hi)
        have hjL : ¬ t.IsLeader j := fun h => hij (Leads_unique t hL h)
        simp only [List.countP_append]
        have : List.countP (fun a : PrepRun G => decide (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1)) [fresh t j k] = 0 := by
          simp [fresh, hjL]
        rw [this, add_zero]; exact hc i (List.mem_cons_of_mem _ hi) hL)
    refine ⟨w', Path.append g hp₁ hp, ?_, htg, htb, hpa⟩
    rw [hr']; simp [hr]
end MoulinMajority.Witness
