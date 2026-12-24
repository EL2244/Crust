import MoulinMajority.Witness.Runs.Move
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem round_list (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N)
    (s : State G × Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G), l.Nodup →
    (∀ j ∈ l, j ∈ t.parties ∧ j ∉ D') → Half t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, ∃ m k, after t j (L t T δ r (n + 1)) = .send m k) →
    ∃ w', Path Task.plan g (w, s) (l.map fun j => .reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w', s) ∧
      Half t T δ r c n (D' ∪ l.toFinset) w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed
  | [], D', w, _, _, hw, _, _ => ⟨w, .nil _, by simpa using hw, rfl, rfl⟩
  | j :: l, D', w, hnd, hl, hw, h0, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨m, k, hmk⟩ := hf j List.mem_cons_self
    obtain ⟨b, w₁, hst, hw₁, hlen, hpass⟩ := step_half t T δ r (ρ := Task.plan) (U := later G g) false World.ideal 0 s hC c hci
      hn hcalm hw hj hjD (fun h => h0 h j List.mem_cons_self) hmk
    have hp₁ := Path.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hw', hlen', hpass'⟩ := round_list hP hδ hC c hci hn hcalm s l (insert j D') w₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    refine ⟨w', ?_, ?_, hlen'.trans hlen, hpass'.trans hpass⟩
    · exact Path.append g hp₁ hp
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'

theorem Half.next {c : Party G → ℕ} {n : ℕ} {w : World G} (hne : t.parties.Nonempty) (h : Half t T δ r c n t.parties w) :
    Half t T δ r c (n + 1) ∅ w :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, h.named, fun _ => h.table (.inr hne), fun hn => absurd (.inl (by omega)) hn,
    fun i hi m hm => h.tags i hi m (by simpa [hi] using hm)⟩

theorem rounds (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) (hne : t.parties.Nonempty) {N : ℕ} (hcalm : Calm t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → Half t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ t.parties, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ t.parties, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', Path Task.plan g (w, s) xs (w', s) ∧ Half t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_list g t T δ r hP hδ hC c hci (N := N) (n := n) (by omega) hcalm s
      (t.parties.sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : Half t T δ r c (n + 1) ∅ w₁ := Half.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq'⟩ := rounds hP hδ hC c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
end MoulinMajority.Witness
