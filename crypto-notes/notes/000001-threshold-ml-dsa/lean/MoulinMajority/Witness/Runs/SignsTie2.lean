import MoulinMajority.Witness.Runs.SignsTie
import MoulinMajority.Witness.Runs.WaveAlgOpen
import MoulinMajority.Witness.Runs.WaveCalm2
import MoulinMajority.Witness.Runs.WaveRounds
import MoulinMajority.Witness.Runs.WaveSign
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem wave_ends_ofT (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1))
    (ts : List ℕ) (m : Bytes)
    (hcalm : LCalmW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 5)
    (h6 : ∀ j, ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 5 j = .send f k) :
    WaveEndsT g own p D₀ ts m := by
  intro z₃ base _ hruns htags
  obtain ⟨w, s, b⟩ := z₃
  have hlq0 : ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j = waveQ₀ g p D₀ ts m j ∧
      (lateAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQ₀_fly g p D₀ ts m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : LHalfW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ ts m) (waveQ₀ g p D₀ ts m)
      (fun j => base + j.val) 0 ∅ s := by
    refine ⟨fun j _ => ?_, fun i _ m' hm f k hf hie => ?_, fun i _ m' hm key sh h => ?_, fun i _ m' hm key h => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQ₀, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQ₀_fly g p D₀ ts m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i).2).entry = 0 := hen _
      rw [this]; exact htags i
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
  obtain ⟨xs, s', hp, hs', hk⟩ := late_roundsW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ ts m)
    (waveQ₀ g p D₀ ts m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 5 0 s le_rfl h0
  refine ⟨xs, (w, (s', b)), hp, fun j => ?_, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ ts m) (waveQ₀ g p D₀ ts m) 5 j
  refine ⟨_, List.mem_of_getElem? hr, hseat, by rw [hdg, DlW_t]; rfl, ?_, ?_⟩
  · rw [hdg]; exact DlW_suffix g D₀.task univ (fun j => (own j).2) (waveDg D₀ ts m) (waveQ₀ g p D₀ ts m) 5
  exact lrunW_log g D₀.task univ _ _ _ _ j 5 fun m' hm' => by
    rcases Nat.lt_or_ge m' 5 with h | h
    · obtain ⟨f, k, hf, -⟩ := hcalm.fly m' h j (mem_univ _); exact ⟨f, k, hf⟩
    · obtain rfl : m' = 5 := by omega
      exact h6 j

theorem wave_ends_atT {g : Oracles} {key : KeyInfo} {z : Play (trio 1)} {d : Party (trio 1) → ℕ} {own : Party (trio 1) → ℕ × OutputShares}
    {p : Party (trio 1) → ReadyBatch} {D₀ : Transcript (trio 1)} (hr : ReadyAt g key z d own p D₀) (hw : WaveAt g own p D₀) :
    ∃ (ts : List ℕ) (m : Bytes), ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ 3 * ts.length ≤ 32 ∧
      (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧ WaveEndsT g own p D₀ ts m := by
  obtain ⟨ts, m, h1, h2, h3, h4, hnf⟩ := hw
  have hold : D₀.task.parties = univ := by rw [hr.task]; rfl
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQ₀ g p D₀ ts m j) := fun j => (waveQ_facts D₀.task j (p j) ts m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQ₀ g p D₀ ts m j) := fun j => (waveQ_facts D₀.task j (p j) ts m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hc := lcalm_ofW D₀.task g (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 5 hq
    (fun n hn j _ => by rw [hold]; exact fly_of_nofailW D₀.task g _ _ _ hq hk univ (by rw [hlen]; omega) j (hnf n hn.le j))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at hc
  exact ⟨ts, m, h1, h2, h3, h4, wave_ends_ofT g own p D₀ ts m hc
    fun j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (by rw [hlen]; omega) j (hnf 5 le_rfl j)⟩

theorem signs_tied_of (h : ∃ g key z d own p D₀ ts m, ReadyAt g key z d own p D₀ ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧
    3 * ts.length ≤ 32 ∧ (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧ WaveEndsT g own p D₀ ts m) : SignsTied := by
  obtain ⟨g, key, ⟨w, s, b⟩, d, own, p, D₀, ts, m, hr, hts, hpw, hlen3, himg, hwe⟩ := h
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  obtain ⟨xs, s', hp, hlen, htg, hwv, hrec, hrep, htag, hent, -, hruns⟩ := waves_list g d hr.inj own p D₀ ts m ⟨hts, hpw⟩ himg w b
    ((univ : Finset (Party (trio 1))).sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hr.loads j)
    (by rw [hL, hr.met]; show 0 + 3 * ts.length ≤ 32; omega)
  obtain ⟨xs₀, hp₀⟩ := hr.reached
  have hreach : Reached g (w, (s', b)) := ⟨xs₀ ++ xs, Path.append g hp₀ hp⟩
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  obtain ⟨ys, z', hp', hsix, htg', hwv', hrec', hrep'⟩ := hwe (w, (s', b)) s.runs.length hreach
    (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩)
    (fun j => htag j (hmem j) (by rw [hr.task]; exact mem_univ _))
  obtain ⟨xs₁, hp₁⟩ := hreach
  have hok : (Task.batch univ key 4 : Task (trio 1)).Ok := by
    have hon : (trio 1).members key.committee = univ := by rw [hr.home]; exact trio_on_zero
    refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩, ?_, ?_⟩
    · show (trio 1).threshold key.committee ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; rfl
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  let j₀ : Party (trio 1) := ⟨0, by simp [trio]⟩
  refine ⟨trio 1, g, z', key, univ, 4, trio_ok 1, rfl, ⟨xs₁ ++ ys, Path.append g hp₁ hp'⟩, ?_, hok, ?_,
    ⟨_, hwv' _ (hent j₀ (hmem j₀)), by simp [hr.pool], by simp [waveDg, hr.task]; rfl, fun j _ => ?_, fun j _ => ?_⟩⟩
  · rw [hr.home]; intro j hj
    obtain ⟨v, hv⟩ := hr.stored j hj
    exact ⟨v, hrec' _ (by rw [hrec]; exact hv)⟩
  · obtain ⟨j, hj⟩ := hr.report
    exact ⟨j, hrep' _ (by rw [hrep]; exact hj)⟩
  · exact ⟨_, htg' _ (htag j (hmem j) (by rw [hr.task]; exact mem_univ _)), rfl, rfl⟩
  · obtain ⟨a, ha, h1, h2, h3, h4⟩ := hsix j
    exact ⟨a, ha, h1, h2, h3, h4⟩

theorem signs_tied_of_go (h : ∃ (g : Oracles) (key : KeyInfo) (z : Play (trio 1)) (d : Party (trio 1) → ℕ)
    (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) (ts : List ℕ) (m : Bytes),
    ReadyAt g key z d own p D₀ ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ 3 * ts.length ≤ 32 ∧
    (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧ ∀ j, WaveGo g own p D₀ ts m j) : SignsTied := by
  obtain ⟨g, key, z, d, own, p, D₀, ts, m, hr, h1, h2, h3, h4, hgo⟩ := h
  obtain ⟨ts', m', h1', h2', h3', h4', h5'⟩ := wave_ends_atT hr ⟨ts, m, h1, h2, h3, h4, wave_nofail_of g own p D₀ ts m hgo⟩
  exact signs_tied_of ⟨g, key, z, d, own, p, D₀, ts', m', hr, h1', h2', h3', h4', h5'⟩

theorem signs_tied : SignsTied := signs_tied_of_go wave_values
end MoulinMajority.Witness
