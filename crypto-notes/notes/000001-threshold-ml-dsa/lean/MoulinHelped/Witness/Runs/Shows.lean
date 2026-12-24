import MoulinHelped.Proof.Packed.FindAny
import MoulinHelped.Witness.Runs.KeyState
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

theorem member_two {G : Setup} (t : Task G) (j : Party G) {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hk : t.plan.party t j = .send {} k) (r : Broadcast G) (l : Party G → Vals) : ∃ m k', k r l = .send m k' ∧ m.step = .other := by
  obtain ⟨K, hK, hK'⟩ := Find.member_first t j
  rw [hK] at hk
  cases hk
  obtain ⟨K', e⟩ := hK' r l
  refine ⟨_, _, e, ?_⟩
  unfold Find.dealSent
  split <;> rfl

theorem stop_shows {G : Setup} {ρ : Task G → Plan} {U : Above G} (μ : Mode G (Laws U)) (w : World G) (s : U.σ) (c : ℕ)
    (a : PrepRun G) (hc : w.runs[c]? = some a) (hw : a.wait.isSome) (ht : a.transcript.task.attempts ≠ 0) (hp : a.transcript.past ≠ [])
    (hl : ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) :
    ∃ y ∈ (step ρ μ (.abort c) (w, s)).support, y.1 matches .disclosed .. := by
  refine ⟨(.disclosed (w.own a).streams a.own.2, { w with runs := w.runs.set c { a with wait := none } }, s), ?_, rfl⟩
  simp only [step, answer, hc]
  rw [if_pos ⟨hw, ht, hp, hl⟩, StateT.run_pure]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩

theorem shows_of (hP : Pins) (h : ∃ g T δ r N κ wd M key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key) : Shows := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, he, hl⟩ := h
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, -⟩ := keys_state hP he hl
  have hkey : key.committee = 0 := hl.home
  let j₀ : Party (trio 1) := ⟨0, by simp [trio]⟩
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  have htb : (Task.batch univ key 4 : Task (trio 1)).Ok := by
    refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨j₀⟩, ?_, ?_⟩
    swap; · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
    refine ⟨by show (trio 1).minBatch key.committee ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; rfl, rfl, ?_⟩
    decide
  have hshare : (later (trio 1) g).takes (.batch univ key 4) j₀ (sM, false) = true := by
    obtain ⟨v, hv⟩ := hst j₀ (mem_sdiff.2 ⟨show j₀ ∈ (trio 1).members 0 by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    simp only [later, State.share, Task.parties, mem_univ, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  obtain ⟨k, hk⟩ := member_first (.batch univ key 4 : Task (trio 1)) j₀
  have hstart := start_eq T δ (ρ := Task.plan) (U := later (trio 1) g) false World.ideal 0 w' (sM, false) j₀ _ htb
    (mem_sdiff.2 ⟨mem_union_left _ (mem_univ _), notMem_empty _⟩) (by rw [hlen]; simp [trio]) hshare
    (fun _ => by
      have : w'.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (Task.batch univ key 4 : Task (trio 1)).cap.1) = 0 := by
        rw [List.countP_eq_zero]; intro a ha; simp [(hruns a ha).1, Task.cap]
      rw [this]; simp [Task.cap, trio]) hk
  have hp₁ := Path.pinned g T δ he.dith hP hstart
  have hc : ({ w' with runs := w'.runs ++ [fresh (.batch univ key 4) j₀ k] } : World (trio 1)).runs[3]? =
      some (fresh (.batch univ key 4) j₀ k) := by simp [← hlen]
  have htake := take_ok (fresh (.batch univ key 4 : Task (trio 1)) j₀ k) ({ w' with runs := w'.runs ++ [fresh (.batch univ key 4) j₀ k] } : World (trio 1)).tags
    (fun i => (fresh (.batch univ key 4 : Task (trio 1)) j₀ k).transcript.past.length = 2 ∧
      ({ w' with runs := w'.runs ++ [fresh (.batch univ key 4) j₀ k] } : World (trio 1)).KeysDiffer (fresh (.batch univ key 4) j₀ k) i)
    ({ nonces := fun j => if j = j₀ then .inl 3 else .inr 0 } : Broadcast (trio 1)) ⟨fun _ => none, 0, ∅⟩ rfl rfl rfl
    (fun h => absurd h (by simp)) rfl (fun i hi => by simp at hi)
  have hreply := reply_eq T δ (ρ := Task.plan) (U := later (trio 1) g) false World.ideal 0 _ ((sM, false) : (later (trio 1) g).σ) 3 _ _ _ hc htake
    (fun _ => ⟨by simp [fresh], fun j i h => by
      by_cases hj : j = j₀
      · simp [hj] at h; subst h; simp [hlen]
      · simp [hj] at h⟩)
  obtain ⟨m, k', hk', hm⟩ := member_two _ j₀ hk ({ nonces := fun j => if j = j₀ then .inl 3 else .inr 0 } : Broadcast (trio 1))
    ({ nonces := fun j => if j = j₀ then .inl 3 else .inr 0 } : Broadcast (trio 1)).list
  rw [hk'] at hreply
  erw [settle_fly] at hreply
  rw [PMF.pure_map] at hreply
  have hp₂ := Path.pinned g T δ he.dith hP hreply
  refine ⟨trio 1, g, _, 3, trio_ok 1, ⟨xs ++ ([_] ++ [_]), Path.append g hp (Path.append g hp₁ hp₂)⟩, ?_, ?_⟩
  all_goals have hX : ∀ a : PrepRun (trio 1), ((({ w' with runs := w'.runs ++ [fresh (.batch univ key 4) j₀ k] } : World (trio 1)).noted
    ⟨(fresh (.batch univ key 4 : Task (trio 1)) j₀ k).transcript.task, ({ nonces := fun j => if j = j₀ then .inl 3 else .inr 0 } : Broadcast (trio 1)) ::
      (fresh (.batch univ key 4 : Task (trio 1)) j₀ k).transcript.past⟩ T).runs.set 3 a)[3]? = some a :=
    fun a => List.getElem?_set_self (by simp [(noted_runs T _ _).1, hlen])
  · exact ⟨_, hX _, rfl⟩
  · refine stop_shows _ _ _ 3 _ (hX _) (by simp [Run.send]) (by simp [Run.send, Task.attempts, heard, fresh])
      (by simp [Run.send, heard, fresh]) ?_
    intro y hy
    simp only [Run.send, List.head?_cons, Option.mem_some_iff] at hy
    subst hy; simp [hm]
end MoulinHelped.Witness
