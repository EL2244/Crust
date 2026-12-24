import MoulinHelped.Witness.Runs.KeyAll
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

theorem keys_state (hP : Pins) {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → MoulinMajority.Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) :
    ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), Path Task.plan g Play.init xs (w', (sM, false)) ∧ w'.runs.length = 3 ∧
      (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j, (j, key) ∈ sM.reports) := by
  have hold : (Task.keygen 0 : Task (trio 1)).parties = univ := trio_on_zero
  have hcard : #(Task.keygen 0 : Task (trio 1)).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have ht : (Task.keygen 0 : Task (trio 1)).Ok := by
    refine ⟨subset_rfl, ?_, ?_, trivial⟩
    · show ((trio 1).members 0).Nonempty; rw [trio_on_zero]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩
    · show (trio 1).threshold 0 ≤ #((Task.keygen 0 : Task (trio 1)).parties); rw [hcard]; rfl
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_list g T δ r (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', hp, hw', hlen, -⟩ := early_path g (.keygen 0) T δ r hP he.dith (by rfl) ht he.long he.calm κ
    (fun j _ => he.done j) World.empty GameState.init.2 false _ (fun j _ => rfl) (by rw [hcard]; simp [trio, World.empty])
    (fun j _ _ => by simp [World.empty, Task.cap, trio]) (by simp [World.empty]) (by simp [World.empty])
    (fun j _ => by
      refine ⟨?_, fun j' i h => ?_⟩
      · rw [(he.nonce j).1]; congr 1
        simp only [numbered, World.empty, List.length_nil, zero_add, hold]
        rw [Fin.sort_univ]; exact (List.idxOf_finRange j).symm
      · have := (he.nonce j).2 j' i h; rw [hcard]; simp [World.empty]; omega)
    (by rw [hold]; exact hen)
  have hs0 := lhalf_zero g T δ r N κ wd { GameState.init.2 with runs := GameState.init.2.runs ++ ((univ.sort (· ≤ ·)).map fun j =>
    keyRun0 (.keygen 0) (D (.keygen 0) T δ r N) ((entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepK])
  obtain ⟨ys, sM, hp', hsM⟩ := late_rounds g δ (.keygen 0) univ (keepK T δ r N κ wd) (fun _ => 0) (D (.keygen 0) T δ r N)
    (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) T hP he.dith (by rfl) (fun j => j.val) Fin.val_injective.injOn hl.calm w' false
    M 0 _ (by omega) hs0
  refine ⟨xs ++ ys, w', sM, Path.append g hp hp', by rw [hlen, hcard]; rfl, fun a ha => ?_, fun j _ => ?_, fun j => ?_⟩
  · obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    have hi3 : i < 3 := by rw [hlen, hcard] at hi; simpa [World.empty] using hi
    have hr := hw'.runs ⟨i, by simp [trio]; omega⟩ (by rw [hold]; exact mem_univ _)
    have hc : numbered (Task.keygen 0 : Task (trio 1)) (World.empty : World (trio 1)).runs.length ⟨i, by simp [trio]; omega⟩ = i := by
      simp only [numbered, World.empty, List.length_nil, zero_add, hold]
      rw [Fin.sort_univ, List.idxOf_finRange]
    rw [hc, List.getElem?_eq_getElem hi, hai] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨by rw [runAt_dg]; rfl, hw'.named _ ha⟩
  · obtain ⟨m, hm, sh, hst⟩ := hl.store j
    exact ⟨_, hsM.recs j (mem_univ _) m (by simpa using hm) key sh hst⟩
  · obtain ⟨m, hm, hre⟩ := hl.report j
    exact hsM.reports j (mem_univ _) m (by simpa using hm) key hre
end MoulinHelped.Witness
