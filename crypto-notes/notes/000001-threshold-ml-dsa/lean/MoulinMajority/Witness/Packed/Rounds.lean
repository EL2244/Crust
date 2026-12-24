import MoulinMajority.Witness.Packed.Move
import MoulinMajority.Witness.Runs.CorruptStart
open Moulin.Engine MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G)

theorem round_listK (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : CalmK t T δ Vw N) (s : State G × Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G), l.Nodup →
    (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfK t T δ Vw c n D' w →
    (n = 0 → ∀ j ∈ l, (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, ∃ m k, Witness.after t j (LK Vw (n + 1)) = .send m k) →
    ∃ w', Witness.Path Task.plan g (w, s) (l.map fun j => .reply (c j) (Vw n).broadcast ((Vw n).priv j)) (w', s) ∧
      HalfK t T δ Vw c n (D' ∪ l.toFinset) w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed ∧
      ∀ i, (∀ j ∈ l, i ≠ c j) → w'.runs[i]? = w.runs[i]?
  | [], D', w, _, _, hw, _, _ => ⟨w, .nil _, by simpa using hw, rfl, rfl, fun _ _ => rfl⟩
  | j :: l, D', w, hnd, hl, hw, h0, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨m, k, hmk⟩ := hf j List.mem_cons_self
    obtain ⟨b, w₁, hst, hw₁, hlen, hpass, hkeep⟩ := step_halfK t T δ Vw (ρ := Task.plan) (U := later G g) false World.ideal 0 s hv c
      hci hn hcalm hw hj hjD (fun h => h0 h j List.mem_cons_self) hmk
    have hp₁ := Path.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hw', hlen', hpass', hkeep'⟩ := round_listK hP hδ hv c hci hn hcalm s l (insert j D') w₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    refine ⟨w', ?_, ?_, hlen'.trans hlen, hpass'.trans hpass, fun i hi => (hkeep' i fun j' hj' => hi j' (List.mem_cons_of_mem _ hj')).trans
      (hkeep i (hi j List.mem_cons_self))⟩
    · exact Path.append g hp₁ hp
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'

theorem HalfK.next {c : Party G → ℕ} {n : ℕ} {w : World G} (hne : (hon t).Nonempty) (h : HalfK t T δ Vw c n (hon t) w) :
    HalfK t T δ Vw c (n + 1) ∅ w :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, h.named, fun _ => h.table (.inr hne), fun hn => absurd (.inl (by omega)) hn,
    fun i hi m hm => h.tags i hi m (by simpa [hi] using hm)⟩

theorem roundsK (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {N : ℕ}
    (hcalm : CalmK t T δ Vw N) (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfK t T δ Vw c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', Witness.after t j (LK Vw (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ hon t, (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', Witness.Path Task.plan g (w, s) xs (w', s) ∧ HalfK t T δ Vw c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed ∧ ∀ i, (∀ j ∈ hon t, i ≠ c j) → w'.runs[i]? = w.runs[i]?
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil _, hw, rfl, rfl, fun _ _ => rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁, hk₁⟩ := round_listK g t T δ Vw hP hδ hv c hci (N := N) (n := n) (by omega) hcalm s
      ((hon t).sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfK t T δ Vw c (n + 1) ∅ w₁ := HalfK.next t T δ Vw hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq', hk'⟩ := roundsK hP hδ hv c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁,
      fun i hi => (hk' i hi).trans (hk₁ i fun j hj => hi j ((mem_sort _).1 hj))⟩

theorem runK_zero (j : Party G) : ∃ k, t.plan.party t j = .send {} k ∧ runK t T δ Vw 0 j = fresh t j k := by
  obtain ⟨k, hk⟩ := member_first t j
  exact ⟨k, hk, by simp only [runK, hk]⟩

theorem startsK (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (s : State G × Bool) (hs : ∀ j ∈ hon t, (later G g).takes t j s = true) :
    ∀ (l : List (Party G)) (w : World G), l.Nodup → (∀ j ∈ l, j ∈ hon t) → w.runs.length + l.length ≤ G.maxRuns →
    (∀ j ∈ l, t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) →
    ∃ w', Witness.Path Task.plan g (w, s) (l.map (.start · t)) (w', s) ∧ w'.runs = w.runs ++ l.map (runK t T δ Vw 0) ∧
      w'.tags = w.tags ∧ w'.tables = w.tables ∧ w'.committed = w.committed
  | [], w, _, _, _, _ => ⟨w, .nil _, by simp, rfl, rfl, rfl⟩
  | j :: l, w, hnd, hl, hn, hc => by
    obtain ⟨k, hk, hr⟩ := runK_zero t T δ Vw j
    have hj := hl j List.mem_cons_self
    have hst := start_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s j t ht
      (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)
      (by simp at hn; omega) (hs j hj) (hc j List.mem_cons_self) hk
    have hp₁ := Path.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hr', htg, htb, hpa⟩ := startsK hP hδ ht s hs l { w with runs := w.runs ++ [fresh t j k] }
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

theorem first_halfK (w₀ w : World G) (hw : w.runs = w₀.runs ++ ((hon t).sort (· ≤ ·)).map (runK t T δ Vw 0))
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w.tables.lookup (ridK t Vw) = none) :
    HalfK t T δ Vw (numberedC t w₀.runs.length) 0 ∅ w := by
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
      obtain ⟨k, -, hr⟩ := runK_zero t T δ Vw i
      rw [hr]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨k', hk', -⟩ := runK_zero t T δ Vw i
    simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie; simp at hie
end MoulinMajority.Packed.Wit
