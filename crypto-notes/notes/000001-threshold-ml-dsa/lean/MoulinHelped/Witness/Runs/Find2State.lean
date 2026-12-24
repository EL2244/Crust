import MoulinHelped.Witness.Runs.CorruptEarly
import MoulinHelped.Witness.Runs.CorruptKey
import MoulinHelped.Witness.Runs.CorruptState
import MoulinHelped.Witness.Runs.Find2LateX
import MoulinHelped.Witness.Runs.Find2Paired
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

structure KeyLateX (g : Oracles) (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad) (N : ℕ)
    (κ : Party quad → PrepResult quad) (wd : Party quad → Vals) (M : ℕ) (key : KeyInfo) : Prop where
  wide : ∀ j, wd j ∈ (fixed g drawWideMask).support
  calm : LCalmX g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) M
  store : ∀ j ∈ hon (Task.keygen 0 : Task quad), ∃ m ≤ M, ∃ sh, Ask.store key sh ∈
    (lateAt g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1
  report : ∀ j ∈ hon (Task.keygen 0 : Task quad), ∃ m ≤ M, Ask.report key ∈
    (lateAt g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1
  home : key.committee = 0

theorem keys_stateX' (hP : Pins) {g : Oracles} {T : Table quad} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast quad} {N : ℕ}
    {κ : Party quad → PrepResult quad} {wd : Party quad → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarlyC T δ r N κ)
    (hl : KeyLateX g T δ r N κ wd M key) :
    ∃ (xs : List (Move quad)) (w' : World quad) (sM : State quad), Path Task.plan g Play.init xs (w', (sM, false)) ∧
      w'.runs.length = 3 ∧ (∀ a ∈ w'.runs, a.transcript.task = .keygen 0) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j ∈ hon (Task.keygen 0 : Task quad), (j, key) ∈ sM.reports) := by
  have hne : (hon (Task.keygen 0 : Task quad)).Nonempty := by
    rw [← card_pos, quad_hon_card]; norm_num
  have ht : (Task.keygen 0 : Task quad).Ok := by
    refine ⟨subset_rfl, ?_, ?_, trivial⟩
    · show (quad.members 0).Nonempty; rw [quad_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [quad]⟩⟩
    · show quad.threshold 0 ≤ #(quad.members 0); rw [quad_on0, Finset.card_univ, Fintype.card_fin]; simp [quad]
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_listG g 0 T δ r (N - 1) κ wd hl.wide ((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', hp, hw', hlen, -⟩ := early_pathC g (.keygen 0) T δ r hP he.dith ht hne he.long he.calm κ
    he.done World.empty GameState.init.2 false _ (fun j _ => rfl) (by rw [quad_hon_card]; simp [quad, World.empty])
    (fun j _ _ => by simp [World.empty, Task.cap, quad]) (by simp [World.empty]) (by simp [World.empty])
    (fun j hj => by
      refine ⟨by simpa [World.empty] using (he.nonce j hj).1, fun j' i h => ?_⟩
      have := (he.nonce j hj).2 j' i h; rw [quad_hon_card]; simp [World.empty]; omega)
    hen
  have hs0 := lhalf_zeroG g 0 (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (D (.keygen 0) T δ r N)
    { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen 0) (D (.keygen 0) T δ r N) ((entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepC])
  obtain ⟨ys, sM, hp', hsM⟩ := late_roundsX g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (fun _ => 0)
    (D (.keygen 0) T δ r N) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) (fun j => ((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hl.calm w' false M 0 _ (by omega) hs0
  refine ⟨xs ++ ys, w', sM, Path.append g hp hp', by rw [hlen, quad_hon_card]; rfl, fun a ha => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    have hi3 : i < ((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)).length := by
      rw [length_sort, quad_hon_card]; rw [hlen, quad_hon_card] at hi; simpa [World.empty] using hi
    set j := ((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·))[i] with hjdef
    have hjm : j ∈ hon (Task.keygen 0 : Task quad) := (mem_sort _).1 (List.getElem_mem hi3)
    have hr := hw'.runs j hjm
    have hc : numberedC (Task.keygen 0 : Task quad) (World.empty : World quad).runs.length j = i := by
      simp only [numberedC, World.empty, List.length_nil, zero_add]
      exact (sort_nodup _ _).idxOf_getElem i hi3
    rw [hc, List.getElem?_eq_getElem hi, hai] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    rw [runAt_dg]; rfl
  · have hj' : j ∈ hon (Task.keygen 0 : Task quad) := mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, (mem_sdiff.1 hj).2⟩
    obtain ⟨m, hm, sh, hst⟩ := hl.store j hj'
    exact ⟨_, hsM.recs j hj' m (by simpa using hm) key sh hst⟩
  · obtain ⟨m, hm, hre⟩ := hl.report j hj
    exact hsM.reports j hj m (by simpa using hm) key hre

theorem misfit_walk_ofX (hP : Pins) {g : Oracles} (hg : ∀ z, g z ∈ (Ora.law z).support) {T : Table quad}
    {δ : Row → ℕ → Pair} {r : ℕ → Broadcast quad} {N : ℕ} {κ : Party quad → PrepResult quad} {wd : Party quad → Vals} {M : ℕ} {key : KeyInfo}
    (he : KeyEarlyC T δ r N κ) (hl : KeyLateX g T δ r N κ wd M key) : MisfitWalk := by
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, hrep⟩ := keys_stateX' hP he hl
  have hcap : w'.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; simp [hruns a ha, Task.cap]
  exact misfit_walk_from hP hg (T := T) he.dith hl.home hp hlen hcap hst
    ⟨⟨1, by decide⟩, hrep _ (mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, by
      show (⟨1, by decide⟩ : Party quad) ∉ ({⟨0, by decide⟩} : Finset (Party quad))
      rw [Finset.mem_singleton, Fin.ext_iff]; simp⟩)⟩

theorem paired_walk_ofX (hP : Pins) {g : Oracles} (hg : ∀ z, g z ∈ (Ora.law z).support) {T : Table quad}
    {δ : Row → ℕ → Pair} {r : ℕ → Broadcast quad} {N : ℕ} {κ : Party quad → PrepResult quad} {wd : Party quad → Vals} {M : ℕ} {key : KeyInfo}
    (he : KeyEarlyC T δ r N κ) (hl : KeyLateX g T δ r N κ wd M key) : PairedWalk := by
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, hrep⟩ := keys_stateX' hP he hl
  have hcap : w'.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; simp [hruns a ha, Task.cap]
  exact paired_walk_from hP hg (T := T) he.dith hl.home hp hlen hcap hst
    ⟨⟨1, by decide⟩, hrep _ (mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, by
      show (⟨1, by decide⟩ : Party quad) ∉ ({⟨0, by decide⟩} : Finset (Party quad))
      rw [Finset.mem_singleton, Fin.ext_iff]; simp⟩)⟩

theorem misfit_of_valuesX (hP : Pins)
    (h : ∃ (g : Oracles) (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad) (N : ℕ) (κ : Party quad → PrepResult quad)
      (wd : Party quad → Vals) (M : ℕ) (key : KeyInfo), (∀ z, g z ∈ (Ora.law z).support) ∧ KeyEarlyC T δ r N κ ∧
        KeyLateX g T δ r N κ wd M key) : Misfit := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, hg, he, hl⟩ := h
  exact misfit_of (misfit_walk_ofX hP hg he hl)

theorem paired_of_valuesX (hP : Pins)
    (h : ∃ (g : Oracles) (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad) (N : ℕ) (κ : Party quad → PrepResult quad)
      (wd : Party quad → Vals) (M : ℕ) (key : KeyInfo), (∀ z, g z ∈ (Ora.law z).support) ∧ KeyEarlyC T δ r N κ ∧
        KeyLateX g T δ r N κ wd M key) : Paired := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, hg, he, hl⟩ := h
  exact paired_of_walk (paired_walk_ofX hP hg he hl)
end MoulinHelped.Witness
