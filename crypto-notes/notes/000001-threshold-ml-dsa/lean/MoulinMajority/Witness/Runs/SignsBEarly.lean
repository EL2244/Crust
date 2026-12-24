import MoulinMajority.Witness.Runs.First
import MoulinMajority.Witness.Runs.PassRound
import MoulinMajority.Witness.Runs.Rounds
import MoulinMajority.Witness.Runs.SignsBPath
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem startsN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (ht : t.Ok) (s : State G × Bool) (hs : ∀ j ∈ t.parties, (later G g).takes t j s = true) :
    ∀ (l : List (Party G)) (w : World G), l.Nodup → (∀ j ∈ l, j ∈ t.parties) → w.runs.length + l.length ≤ G.maxRuns →
    (∀ j ∈ l, t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) →
    ∃ w', PathN g (w, s) (l.map (.start · t)) (w', s) ∧ w'.runs = w.runs ++ l.map (runAt t T δ r 0) ∧
      w'.tags = w.tags ∧ w'.tables = w.tables ∧ w'.committed = w.committed
  | [], w, _, _, _, _ => ⟨w, PathN.nil g _, by simp, rfl, rfl, rfl⟩
  | j :: l, w, hnd, hl, hn, hc => by
    obtain ⟨k, hk, hr⟩ := runAt_zero t T δ r j
    have hj := hl j List.mem_cons_self
    have hst := start_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s j t ht (by simp [hj, hC])
      (by simp at hn; omega) (hs j hj) (hc j List.mem_cons_self) hk
    have hp₁ := PathN.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hr', htg, htb, hpa⟩ := startsN hP hδ hC ht s hs l { w with runs := w.runs ++ [fresh t j k] }
      (List.nodup_cons.1 hnd).2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (by simp at hn ⊢; omega)
      (fun i hi hL => by
        have hij : i ≠ j := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hi)
        have hjL : ¬ t.IsLeader j := fun h => hij (Leads_unique t hL h)
        simp only [List.countP_append]
        have : List.countP (fun a : PrepRun G => decide (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1)) [fresh t j k] = 0 := by
          simp [fresh, hjL]
        rw [this, add_zero]; exact hc i (List.mem_cons_of_mem _ hi) hL)
    refine ⟨w', PathN.append g hp₁ hp, ?_, htg, htb, hpa⟩
    rw [hr']; simp [hr]
theorem round_listN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N)
    (s : State G × Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G), l.Nodup →
    (∀ j ∈ l, j ∈ t.parties ∧ j ∉ D') → Half t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, ∃ m k, after t j (L t T δ r (n + 1)) = .send m k) →
    ∃ w', PathN g (w, s) (l.map fun j => .reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w', s) ∧
      Half t T δ r c n (D' ∪ l.toFinset) w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed
  | [], D', w, _, _, hw, _, _ => ⟨w, PathN.nil g _, by simpa using hw, rfl, rfl⟩
  | j :: l, D', w, hnd, hl, hw, h0, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨m, k, hmk⟩ := hf j List.mem_cons_self
    obtain ⟨b, w₁, hst, hw₁, hlen, hpass⟩ := step_half t T δ r (ρ := Task.plan) (U := later G g) false World.ideal 0 s hC c hci
      hn hcalm hw hj hjD (fun h => h0 h j List.mem_cons_self) hmk
    have hp₁ := PathN.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hw', hlen', hpass'⟩ := round_listN hP hδ hC c hci hn hcalm s l (insert j D') w₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    refine ⟨w', ?_, ?_, hlen'.trans hlen, hpass'.trans hpass⟩
    · exact PathN.append g hp₁ hp
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'

theorem roundsN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) (hne : t.parties.Nonempty) {N : ℕ} (hcalm : Calm t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → Half t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ t.parties, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ t.parties, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', PathN g (w, s) xs (w', s) ∧ Half t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, PathN.nil g _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listN g t T δ r hP hδ hC c hci (N := N) (n := n) (by omega) hcalm s
      (t.parties.sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : Half t T δ r c (n + 1) ∅ w₁ := Half.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq'⟩ := roundsN hP hδ hC c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
theorem round_passN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ t.parties ∧ j ∉ D') → Half t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', PathN g (w, (s, b)) xs (w', (s', b)) ∧ Half t T δ r c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (rid₀ t T δ r)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, PathN.nil g _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags⟩ := step_pass g t T δ r (s, b) hC c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : PathN g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      PathN.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass', hnil', htags'⟩ := round_passN hP hδ hC c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', PathN.append g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]
theorem early_pathN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (ht : t.Ok) {N : ℕ} (hN : 1 < N) (hcalm : Calm t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ t.parties, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ t.parties, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #t.parties ≤ G.maxRuns)
    (hcap : ∀ j ∈ t.parties, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, b.own.1.named = fun _ => none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ t.parties, (r 0).nonces j = .inl (numbered t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #t.parties)
    (he : Enters g t T δ r w₀.committed (N - 1) κ (t.parties.sort (· ≤ ·)) s₀ s') :
    ∃ xs w', PathN g (w₀, (s₀, b)) xs (w', (s', b)) ∧
      Half t T δ r (numbered t w₀.runs.length) (N - 1) t.parties w' ∧ w'.runs.length = w₀.runs.length + #t.parties ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) := by
  have hsort : ∀ j ∈ t.parties.sort (· ≤ ·), j ∈ t.parties := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := startsN g t T δ r hP hδ hC ht (s₀, b) hs (t.parties.sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #t.parties := by rw [hr₁]; simp
  have hw₁ : Half t T δ r (numbered t w₀.runs.length) 0 ∅ w₁ := first_half t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := roundsN g t T δ r hP hδ hC (numbered t w₀.runs.length) (numbered_inj t _) ⟨_, ht.2.1.choose_spec⟩
    hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, hp₃, hw₃, hl₃, hq₃, -, ht₃⟩ := round_passN g t T δ r hP hδ hC (numbered t w₀.runs.length) (numbered_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b (t.parties.sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨_ ++ (xs₂ ++ xs₃), w₃, PathN.append g hp₁ (PathN.append g hp₂ hp₃), by simpa using hw₃, by rw [hl₃, hl₂, hlen₁], ?_⟩
  have hne : (t.parties.sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact ht.2.1.card_pos.ne' this
  rw [hq₃ hne, hq₂, hpa₁]
end MoulinMajority.Witness
