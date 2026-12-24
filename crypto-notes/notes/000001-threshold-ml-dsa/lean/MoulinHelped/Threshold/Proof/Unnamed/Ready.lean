import MoulinHelped.Threshold.Proof.Unnamed.Early
import MoulinHelped.Witness.Correct.Full
/-! # A key generation among three honest parties -/
open Common Moulin.Proof Moulin.Engine MoulinMajority MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Witness.More.Bare
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval)
open MoulinHelped.Threshold (Plays Unnamed)

theorem key_fits_from {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) (plain : ∀ n, (r n).request.1 = []) :
    ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), PathN g Play.init xs (w', (sM, false)) ∧ w'.runs.length = 3 ∧
      (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j, (j, key) ∈ sM.reports) ∧ BatchBase (w', (sM, false)) key ∧ ∀ x ∈ sM.stored, x.2.2 =
        shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd x.1) := by
  have hold : (Task.keygen 0 : Task (trio 1)).parties = univ := trio_on_zero
  have hcard : #(Task.keygen 0 : Task (trio 1)).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_list g T δ r (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', hp, hw', hlen, hpass⟩ := early_pathN g (.keygen 0) T δ r plain pins he.dith (by rfl) mk0_ok he.long he.calm κ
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
  obtain ⟨ys, sM, hp', hsM, hfrom⟩ := late_roundsF g (.keygen 0) univ (keepK T δ r N κ wd) (fun _ => 0) (D (.keygen 0) T δ r N)
    (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) (by rfl) (fun j => j.val) Fin.val_injective.injOn hl.calm w' false
    M 0 _ (by omega) hs0 (fun x hx => absurd hx List.not_mem_nil)
  have hst : Stored (w', (sM, false)) 0 key := fun j _ => by
    obtain ⟨m, hm, sh, hst⟩ := hl.store j
    exact ⟨_, hsM.recs j (mem_univ _) m (by simpa using hm) key sh hst⟩
  refine ⟨xs ++ ys, w', sM, PathN.append g hp hp', by rw [hlen, hcard]; rfl, fun a ha => ?_, hst, fun j => ?_,
    ⟨hl.home, ?_, hst, fun y hy => ?_⟩, fun x hx => ?_⟩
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
  · obtain ⟨m, hm, hre⟩ := hl.report j
    exact hsM.reports j (mem_univ _) m (by simpa using hm) key hre
  · obtain ⟨K, Mb, Gd, hK, hM, hG⟩ := keepK_lines he wd
    obtain ⟨c, hc⟩ := share_line (keepK T δ r N κ wd)
      (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) hK hM hG
    refine ⟨c, fun j _ v hv => ?_⟩
    obtain ⟨m, sh, hm, hv'⟩ := hfrom _ hv
    rw [← hc j, ← store_share g _ _ _ _ hm]
    exact hv'
  · change y ∈ w'.committed at hy
    rw [hpass] at hy
    simp [passedAfter, World.empty] at hy
    rw [hy]
  · obtain ⟨m, sh, hm, e⟩ := hfrom x hx
    rw [e, store_share g _ _ _ _ hm]
end MoulinHelped.Witness.More.Bare
