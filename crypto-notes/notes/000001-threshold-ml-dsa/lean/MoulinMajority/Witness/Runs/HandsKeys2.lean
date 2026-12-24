import MoulinMajority.Witness.Runs.EarlyPath
import MoulinMajority.Witness.Runs.HandsKeys
import MoulinMajority.Witness.Runs.LateRounds
import MoulinMajority.Witness.Runs.ReadyTables
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem keys_state_on (hP : Pins) (hC : G.corrupt = ∅) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (hnb : #(G.members ρ) ≤ G.maxRuns)
    (hR : 0 < G.maxKeys) {g : Oracles} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N : ℕ} {κ : Party G → PrepResult G}
    {wd : Party G → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarlyOn ρ T δ r N κ) (hl : KeyLateOn g ρ T δ r N κ wd M key) :
    ∃ (xs : List (Move G)) (w' : World G) (sM : State G), Path Task.plan g Play.init xs (w', (sM, false)) ∧
      w'.runs.length = #(G.members ρ) ∧ (∀ a ∈ w'.runs, a.transcript.task = .keygen ρ ∧ a.own.1.named = fun _ => none) ∧ TablesOk w' ∧
      Stored (w', (sM, false)) ρ key ∧ (∀ j ∈ G.members ρ, (j, key) ∈ sM.reports) ∧ (∀ y ∈ w'.committed, y.2 = 0) := by
  have hold : (Task.keygen ρ : Task G).parties = G.members ρ := rfl
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_on g ρ T δ r (N - 1) κ wd hl.wide ((G.members ρ).sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', hp, hw', hlen, hpass⟩ := early_path g (.keygen ρ) T δ r hP he.dith hC ht he.long he.calm κ
    (fun j hj => he.done j hj) World.empty GameState.init.2 false _ (fun j _ => rfl) (by simpa [World.empty, hold] using hnb)
    (fun j _ _ => by simpa [World.empty, Task.cap] using hR) (by simp [World.empty]) (by simp [World.empty])
    (fun j hj => by
      refine ⟨(he.nonce j hj).1, fun j' i h => ?_⟩
      have := (he.nonce j hj).2 j' i h; simpa [World.empty, hold] using this)
    hen
  have hs0 := lhalf_zero_on g ρ T δ r N κ wd { GameState.init.2 with runs := GameState.init.2.runs ++ (((G.members ρ).sort (· ≤ ·)).map fun j =>
    keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r N) ((entryAt (.keygen ρ) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepOn])
  obtain ⟨ys, sM, hp', hsM⟩ := late_rounds g δ (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (fun _ => 0) (D (.keygen ρ) T δ r N)
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) T hP he.dith hC (numbered (Task.keygen ρ : Task G) 0) (numbered_inj _ 0) hl.calm w' false
    M 0 _ (by omega) hs0
  refine ⟨xs ++ ys, w', sM, Path.append g hp hp', by simpa [World.empty, hold] using hlen, fun a ha => ?_,
    tables_path hp (by intro I hI; simp [World.empty] at hI), fun j hj => ?_, fun j hj => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    have hi' : i < ((G.members ρ).sort (· ≤ ·)).length := by
      rw [length_sort]; have := hlen; simp [World.empty, hold] at this; omega
    have hjm : ((G.members ρ).sort (· ≤ ·))[i] ∈ G.members ρ := (mem_sort _).1 (List.getElem_mem hi')
    have hr := hw'.runs _ hjm
    have hc : numbered (Task.keygen ρ : Task G) (World.empty : World G).runs.length ((G.members ρ).sort (· ≤ ·))[i] = i := by
      simp only [numbered, World.empty, List.length_nil, zero_add, hold]
      exact (sort_nodup _ _).idxOf_getElem i hi'
    rw [hc, List.getElem?_eq_getElem hi, hai] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨by rw [runAt_dg]; rfl, hw'.named _ ha⟩
  · obtain ⟨m, hm, sh, hst⟩ := hl.store j (mem_sdiff.1 hj).1
    exact ⟨_, hsM.recs j (mem_sdiff.1 hj).1 m (by simpa using hm) key sh hst⟩
  · obtain ⟨m, hm, hre⟩ := hl.report j hj
    exact hsM.reports j hj m (by simpa using hm) key hre
  · rw [hpass] at hy
    simp [passedAfter, World.empty] at hy
    rw [hy]
end MoulinMajority.Witness
