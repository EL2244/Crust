import MoulinMajority.Witness.Runs.CorruptLock
import MoulinMajority.Witness.Runs.Starts
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem startsC (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (s : State G × Bool) (hs : ∀ j ∈ hon t, (later G g).takes t j s = true) :
    ∀ (l : List (Party G)) (w : World G), l.Nodup → (∀ j ∈ l, j ∈ hon t) → w.runs.length + l.length ≤ G.maxRuns →
    (∀ j ∈ l, t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) →
    ∃ w', Path Task.plan g (w, s) (l.map (.start · t)) (w', s) ∧ w'.runs = w.runs ++ l.map (runAt t T δ r 0) ∧
      w'.tags = w.tags ∧ w'.tables = w.tables ∧ w'.committed = w.committed
  | [], w, _, _, _, _ => ⟨w, .nil _, by simp, rfl, rfl, rfl⟩
  | j :: l, w, hnd, hl, hn, hc => by
    obtain ⟨k, hk, hr⟩ := runAt_zero t T δ r j
    have hj := hl j List.mem_cons_self
    have hst := start_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s j t ht
      (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)
      (by simp at hn; omega) (hs j hj) (hc j List.mem_cons_self) hk
    have hp₁ := Path.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hr', htg, htb, hpa⟩ := startsC hP hδ ht s hs l { w with runs := w.runs ++ [fresh t j k] }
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

def numberedC (n : ℕ) (j : Party G) : ℕ := n + ((hon t).sort (· ≤ ·)).idxOf j

theorem numberedC_inj (n : ℕ) : Set.InjOn (numberedC t n) (hon t) := by
  intro i hi j hj h
  simp only [numberedC, Nat.add_left_cancel_iff] at h
  exact (List.idxOf_inj ((mem_sort _).2 hi)).1 h

theorem first_halfC (w₀ w : World G) (hw : w.runs = w₀.runs ++ ((hon t).sort (· ≤ ·)).map (runAt t T δ r 0))
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w.tables.lookup (rid₀ t T δ r) = none) :
    HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w := by
  refine ⟨fun j hj => ?_, fun b hb i' hi' => ?_, fun h => by simp at h, fun _ => hun, fun i hi m hm s k hs hie => ?_⟩
  · have hmem : j ∈ (hon t).sort (· ≤ ·) := (mem_sort _).2 hj
    simp only [notMem_empty, if_false, hw, numberedC]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_idxOf hmem]
    rfl
  · rw [hw, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hnamed b hb i' hi'
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨k, -, hr⟩ := runAt_zero t T δ r i
      rw [hr]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨k', hk', -⟩ := runAt_zero t T δ r i
    simp only [after, L, replies, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie; simp at hie
end MoulinMajority.Witness
