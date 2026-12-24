import MoulinHelped.Witness.Packed.WaveGoRounds
import MoulinHelped.Witness.Runs.SignsTie
import MoulinHelped.Witness.Runs.WaveAlg
import MoulinHelped.Witness.Runs.WaveCalm2
import MoulinHelped.Witness.Runs.WaveSign
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (own : Party G → OutputShares) (no : Party G → ℕ) (p : Party G → ReadyBatch) (D₀ : Transcript G)
  (ts : List ℕ) (m : Bytes)

def waveQG (j : Party G) : PostCommit G (Option ReadyBatch) := waveQ D₀.task j (p j) ts m (muAt g (p j) m)

theorem waveQG_fly (j : Party G) : ∃ f k, waveQG g p D₀ ts m j = .send f k ∧ f.echo = D₀.task.parties ∧ ∀ o, (f.body o).entry = 0 := by
  obtain ⟨k, hq, hk⟩ := signing_start D₀.task j (p j) ts m
  obtain ⟨f, k', hf, he, hen⟩ := hk (muAt g (p j) m)
  exact ⟨f, k', by unfold waveQG waveQ; rw [hq]; exact hf, he, hen⟩

def WaveGoG (j : Party G) : Prop :=
  ∃ c1 c2 c3 c4 : ℕ → Vals,
    fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 1 j).2 = some c1 ∧
    fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 2 j).2 = some c2 ∧
    liveW g D₀.task (p j) ts (muAt g (p j) m) c2 ≠ [] ∧
    fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 3 j).2 = some c3 ∧
    fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 4 j).2 = some c4 ∧
    takenW g D₀.task (p j) ts (muAt g (p j) m) c2 c4 ≠ []

theorem wave_nofailG (j : Party G) (hgo : WaveGoG g own p D₀ ts m j) :
    ∀ n ≤ 5, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) n j ≠ .fail := by
  intro n hn
  obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo
  show (lateAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) n j).2 ≠ .fail
  rw [lateAtW_walk]
  interval_cases n
  · obtain ⟨f, k, hf, -, -⟩ := waveQG_fly g p D₀ ts m j
    intro h
    simp only [List.range_zero, List.map_nil, walkLogW] at h
    rw [hf] at h; cases h
  · obtain ⟨f, k, hf, -⟩ := wave_one_fly g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j)
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_two g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j) _ h1
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_three g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j) _ _ h1 h2 hl
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_four g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j) _ _ _ h1 h2 hl h3
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_five g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
    intro h; have := hf.symm.trans h; cases this

theorem wave_endsG (hgo : ∀ j ∈ D₀.task.parties, WaveGoG g own p D₀ ts m j) (z₃ : Play G) (base : ℕ)
    (hruns : ∀ j ∈ D₀.task.parties, ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no j, own j) ∧
      z₃.2.1.runs[base + j.val]? = some (waveRun a (p j) ts m (muAt g (p j) m)))
    (htags : ∀ j ∈ D₀.task.parties, (j, waveDg D₀ ts m, (0 : Party G → Vals)) ∈ z₃.2.1.tags) :
    ∃ xs z', Witness.Path Task.plan g z₃ xs z' ∧ (∀ j ∈ D₀.task.parties, ∃ a ∈ z'.2.1.runs, a.party = j ∧ a.transcript.task = D₀.task ∧
        (waveDg D₀ ts m).past <:+ a.transcript.past ∧ a.log.length = 6) ∧
      (∀ x ∈ z₃.2.1.tags, x ∈ z'.2.1.tags) ∧ (∀ x ∈ z₃.2.1.sessions, x ∈ z'.2.1.sessions) ∧
      (∀ x ∈ z₃.2.1.stored, x ∈ z'.2.1.stored) ∧ (∀ x ∈ z₃.2.1.reports, x ∈ z'.2.1.reports) ∧ z'.1 = z₃.1 := by
  obtain ⟨w, s, b⟩ := z₃
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQG g p D₀ ts m j) := fun j => (waveQ_facts D₀.task j (p j) ts m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQG g p D₀ ts m j) := fun j => (waveQ_facts D₀.task j (p j) ts m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hnf : ∀ n ≤ 5, ∀ j ∈ D₀.task.parties, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) n j ≠ .fail :=
    fun n hn j hj => wave_nofailG g own p D₀ ts m j (hgo j hj) n hn
  have hcalm := lcalm_ofW D₀.task g own (waveQG g p D₀ ts m) 5 hq
    (fun n hn j hj => fly_of_nofailW D₀.task g _ _ _ hq hk D₀.task.parties (by rw [hlen]; omega) j (hnf n hn.le j hj))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  have h6 : ∀ j ∈ D₀.task.parties, ∃ f k, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 5 j = .send f k :=
    fun j hj => fly_of_nofailW D₀.task g _ _ _ hq hk D₀.task.parties (by rw [hlen]; omega) j (hnf 5 le_rfl j hj)
  have hlq0 : ∀ j, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j = waveQG g p D₀ ts m j ∧
      (lateAtW g D₀.task D₀.task.parties own (waveQG g p D₀ ts m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQG_fly g p D₀ ts m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : LHalfW g D₀.task D₀.task.parties own no (waveDg D₀ ts m) (waveQG g p D₀ ts m) (fun j => base + j.val) 0 ∅ s := by
    refine ⟨fun j hj => ?_, fun i _ m' hm f k hf hie => ?_, fun i _ m' hm key sh h => ?_, fun i _ m' hm key h => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j hj
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQG, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQG_fly g p D₀ ts m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i)).entry = 0 := hen _
      rw [this]; exact htags i ‹_›
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
  obtain ⟨xs, s', hp, hs', hk'⟩ := waveRounds g D₀.task D₀.task.parties own no (waveDg D₀ ts m) (waveQG g p D₀ ts m)
    (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 5 0 s le_rfl h0
  refine ⟨xs, (w, (s', b)), hp, fun j hj => ?_, hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2, rfl⟩
  have hr := hs'.runs j hj
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task D₀.task.parties own no (waveDg D₀ ts m) (waveQG g p D₀ ts m) 5 j
  refine ⟨_, List.mem_of_getElem? hr, hseat, by rw [hdg, DlW_t]; rfl, ?_, ?_⟩
  · rw [hdg]; exact DlW_suffix g D₀.task D₀.task.parties own (waveDg D₀ ts m) (waveQG g p D₀ ts m) 5
  exact lrunW_log g D₀.task D₀.task.parties _ _ _ _ j 5 fun m' hm' => by
    rcases Nat.lt_or_ge m' 5 with h | h
    · obtain ⟨f, k, hf, -⟩ := hcalm.fly m' h j hj; exact ⟨f, k, hf⟩
    · obtain rfl : m' = 5 := by omega
      exact h6 j hj
end MoulinHelped.Packed.Wit
