import MoulinHelped.Witness.Runs.EarlyPath
import MoulinHelped.Witness.Runs.KeyEnter
import MoulinHelped.Witness.Runs.KeyTop
import MoulinHelped.Witness.Runs.LateRounds
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

structure KeyEarly (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
    (κ : Party (trio 1) → PrepResult (trio 1)) : Prop where
  dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support
  long : 1 < N
  calm : Calm (.keygen 0) T δ r N
  done : ∀ j, after (.keygen 0) j (L (.keygen 0) T δ r N) = .done (κ j)
  nonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3

def keepK (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ) (κ : Party (trio 1) → PrepResult (trio 1))
    (wd : Party (trio 1) → Vals) (j : Party (trio 1)) : OutputShares :=
  (entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)

structure KeyLate (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
    (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (M : ℕ) (key : KeyInfo) : Prop where
  wide : ∀ j, wd j ∈ (fixed g drawWideMask).support
  calm : LCalm g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) M
  store : ∀ j, ∃ m ≤ M, ∃ sh, Ask.store key sh ∈ (lateAt g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1
  report : ∀ j, ∃ m ≤ M, Ask.report key ∈ (lateAt g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) m j).1
  home : key.committee = 0

variable (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1))

theorem entryAt_make (n : ℕ) (j : Party (trio 1)) (κ : PrepResult (trio 1)) :
    (entryAt (.keygen 0) T δ r [] n j κ).transcript.task = .keygen 0 ∧ (entryAt (.keygen 0) T δ r [] n j κ).runNo = 0 ∧
      (entryAt (.keygen 0) T δ r [] n j κ).keyNo = 0 ∧ (entryAt (.keygen 0) T δ r [] n j κ).party = j ∧
      (entryAt (.keygen 0) T δ r [] n j κ).transcript = D (.keygen 0) T δ r (n + 1) := by
  simp [entryAt, passedAfter, D]
  exact ⟨rfl, rfl⟩

theorem enters_list (n : ℕ) (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals)
    (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support) : ∀ (l : List (Party (trio 1))) (s : State (trio 1)),
    Enters g (.keygen 0) T δ r [] n κ l s { s with runs := s.runs ++ (l.map fun j =>
      keyRun0 (.keygen 0) (D (.keygen 0) T δ r (n + 1)) ((entryAt (.keygen 0) T δ r [] n j (κ j)).out + Pi.single .wideMask (wd j)) j) }
  | [], s => by simp [Enters]
  | j :: l, s => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := entryAt_make T δ r n j (κ j)
    obtain ⟨said, hy⟩ := enter_key g (entryAt (.keygen 0) T δ r [] n j (κ j)) 0 h1 h2 h3 s (wd j) (hwd j)
    refine ⟨_, hy, ?_⟩
    have := enters_list n κ wd hwd l { s with runs := s.runs ++ [keyRun0 (.keygen 0) (entryAt (.keygen 0) T δ r [] n j (κ j)).transcript
      ((entryAt (.keygen 0) T δ r [] n j (κ j)).out + Pi.single .wideMask (wd j)) (entryAt (.keygen 0) T δ r [] n j (κ j)).party] }
    rw [h4, h5] at this ⊢
    simpa using this

theorem lq_zero_key (N : ℕ) (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (j : Party (trio 1)) :
    lateAt g (.keygen 0) univ (keepK T δ r N κ wd) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) 0 j =
      ([], keyQ (.keygen 0) (D (.keygen 0) T δ r N) j) := by
  obtain ⟨f, k, hf, -, -⟩ := keyQ_fly (.keygen 0) (D (.keygen 0) T δ r N) j
  simp only [lateAt, hf]; rfl

theorem lhalf_zero (N : ℕ) (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (s : State (trio 1))
    (hs : s.runs = (univ.sort (· ≤ ·)).map fun j => keyRun0 (.keygen 0) (D (.keygen 0) T δ r N) (keepK T δ r N κ wd j) j) :
    LHalf g (.keygen 0) univ (keepK T δ r N κ wd) (fun _ => 0) (D (.keygen 0) T δ r N) (keyQ (.keygen 0) (D (.keygen 0) T δ r N))
      (fun j => j.val) 0 ∅ s := by
  refine ⟨fun j _ => ?_, fun i _ m hm f k hf hie => ?_, fun i _ m hm key sh h => ?_, fun i _ m hm key h => ?_⟩
  · have hfin : (List.finRange (trio 1).n)[j.val]? = some j := by simp
    simp only [notMem_empty, if_false, hs, Fin.sort_univ, List.getElem?_map, hfin]
    simp only [Option.map_some, lrun, lq, lq_zero_key]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨f', k', hf', he, -⟩ := keyQ_fly (.keygen 0) (D (.keygen 0) T δ r N) i
    simp only [lq, lq_zero_key, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
    rw [he] at hie; simp at hie
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_key] at h
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_key] at h

theorem keys_of_runs (hP : Pins) (h : ∃ g T δ r N κ wd M key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key) : Keys := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, he, hl⟩ := h
  have hold : (Task.keygen 0 : Task (trio 1)).parties = univ := trio_on_zero
  have hcard : #(Task.keygen 0 : Task (trio 1)).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have ht : (Task.keygen 0 : Task (trio 1)).Ok := by
    refine ⟨subset_rfl, ?_, ?_, trivial⟩
    · show ((trio 1).members 0).Nonempty; rw [trio_on_zero]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩
    · show (trio 1).threshold 0 ≤ #((Task.keygen 0 : Task (trio 1)).parties); rw [hcard]; rfl
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_list g T δ r (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', hp, -, -, -⟩ := early_path g (.keygen 0) T δ r hP he.dith (by rfl) ht he.long he.calm κ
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
  refine ⟨trio 1, g, (w', (sM, false)), key, trio_ok 1, rfl, trio_on_zero, rfl, ⟨xs ++ ys, Path.append g hp hp'⟩, hl.home,
    fun j _ => ?_, fun j _ => ?_⟩
  · obtain ⟨m, hm, sh, hst⟩ := hl.store j
    exact ⟨_, hsM.recs j (mem_univ _) m (by simpa using hm) key sh hst⟩
  · obtain ⟨m, hm, hre⟩ := hl.report j
    exact hsM.reports j (mem_univ _) m (by simpa using hm) key hre
end MoulinHelped.Witness
