import MoulinHelped.Witness.Fast.DuoPathSpec
import MoulinHelped.Witness.Fast.KeyReachN
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon PathN)

theorem batch_after_key (hS : StartOfKeyed) (hB : BatchReadyC) {G : Setup} (hG : G.Ok) (hB0 : 0 < G.maxBatches) (hR : 0 < G.maxKeys)
    (hne : (hon (Task.keygen 0 : Task G)).Nonempty) (hnb : 2 * #(hon (Task.keygen 0 : Task G)) ≤ G.maxRuns) (K : Size)
    (hK : K.slots = 0) (h4 : K.attempts = 4) (hok : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key K : Task G).Ok) :
    ∃ (key : KeyInfo) (z₁ : Play G) (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (s : State G) (D : Transcript G)
      (said : Response G), key.committee = 0 ∧ Witness.Reached Chain.table z₁ ∧ Stored z₁ 0 key ∧
      Witness.Reached Chain.table (w, (s, false)) ∧ Stored (w, (s, false)) 0 key ∧
      (said, (w, (s, false))) ∈ (step Task.plan (at' Task.plan Chain.table) (.online (.next c r p)) z₁).support ∧
      D.task = .batch (G.members 0) key K ∧ s.attemptsSpent = 0 ∧
      (∃ a pool, s.runs[c]? = some a ∧ a.party = (hon (Task.keygen 0 : Task G)).max' hne ∧ a.transcript = D ∧ a.result = some (some pool) ∧
        (a.party ∉ (Task.batch (G.members 0) key K : Task G).signers →
          said = .sent { sum := depositShare (.batch (G.members 0) key K) a.party pool a.own.2 })) ∧
      ∀ j ∈ hon (Task.keygen 0 : Task G), ∃ (i : ℕ) (a : OnlineRun G) (pool : ReadyBatch), s.runs[i]? = some a ∧ a.party = j ∧ a.transcript = D ∧
        a.result = some (some pool) ∧ pool.key = key ∧ pool.image 0 ≠ none := by
  have hmk : (Task.keygen 0 : Task G).Ok := by
    refine ⟨subset_rfl, ?_, ?_, trivial⟩
    · obtain ⟨j, hj⟩ := hne; exact ⟨j, (mem_sdiff.1 hj).1⟩
    · rcases (hG.2 0).2.2 with h | h
      · obtain ⟨j, hj⟩ := hne
        have hj' : j ∈ G.members 0 := (mem_sdiff.1 hj).1
        rw [h] at hj'; simp at hj'
      · exact h.2.1
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hne (by omega) hR hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := hS G Chain.table 0 _ T δ n key w s xs K hG rfl hB0 hnb hp hk
  have hstored : Stored (w, (s, false)) 0 key := by
    obtain ⟨c₀, -, hin, -⟩ := hk.line
    intro j hj; exact ⟨_, hin j hj⟩
  obtain ⟨ys, z₁, c, r, p, w', s', D, said, hp', hstep, hD, hmet', hrecs, ⟨a, pool, ha, hseat, hdg, hkept, hsaid⟩, hall⟩ :=
    hB G Chain.table (G.members 0) key K (.batch (G.members 0) key K) w s u hne hG rfl (hok key hhome) hK h4 hst
      (by rw [hhome]; exact hu) hpass
  have hreach : Witness.Reached Chain.table z₁ := ⟨xs ++ ys, Path.append _ hp.1 hp'.1⟩
  refine ⟨key, z₁, c, r, p, w', s', D, said, hhome, hreach, fun j hj => ?_, ?_, fun j hj => ?_, hstep, hD,
    hmet'.trans hmet, ⟨a, pool, ha, hseat, hdg, hkept, hsaid⟩, hall⟩
  · obtain ⟨v, hv⟩ := hstored j hj; exact ⟨v, recs_path' hp'.1 _ hv⟩
  · obtain ⟨zs, hz⟩ := hreach
    exact ⟨zs ++ [.online (.next c r p)], Path.append _ hz (.cons _ _ said _ [] _ hstep (.nil _))⟩
  · obtain ⟨v, hv⟩ := hstored j hj; exact ⟨v, hrecs _ hv⟩
end MoulinHelped.Fast.Witness
