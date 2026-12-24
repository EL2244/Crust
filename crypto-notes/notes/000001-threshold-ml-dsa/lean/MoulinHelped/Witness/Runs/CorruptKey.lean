import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Witness.Runs.KeyEnter
import MoulinHelped.Witness.Runs.LateHalf
import MoulinHelped.Witness.Runs.PassRound
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (ρ : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem entryAt_makeG (n : ℕ) (j : Party G) (κ : PrepResult G) :
    (entryAt (.keygen ρ) T δ r [] n j κ).transcript.task = .keygen ρ ∧ (entryAt (.keygen ρ) T δ r [] n j κ).runNo = 0 ∧
      (entryAt (.keygen ρ) T δ r [] n j κ).keyNo = 0 ∧ (entryAt (.keygen ρ) T δ r [] n j κ).party = j ∧
      (entryAt (.keygen ρ) T δ r [] n j κ).transcript = D (.keygen ρ) T δ r (n + 1) := by
  simp [entryAt, passedAfter, D]
  exact ⟨rfl, rfl⟩

theorem enters_listG (n : ℕ) (κ : Party G → PrepResult G) (wd : Party G → MoulinMajority.Vals)
    (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support) : ∀ (l : List (Party G)) (s : State G),
    Enters g (.keygen ρ) T δ r [] n κ l s { s with runs := s.runs ++ (l.map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) ((entryAt (.keygen ρ) T δ r [] n j (κ j)).out + Pi.single .wideMask (wd j)) j) }
  | [], s => by simp [Enters]
  | j :: l, s => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := entryAt_makeG ρ T δ r n j (κ j)
    obtain ⟨said, hy⟩ := enter_key g (entryAt (.keygen ρ) T δ r [] n j (κ j)) ρ h1 h2 h3 s (wd j) (hwd j)
    refine ⟨_, hy, ?_⟩
    have := enters_listG n κ wd hwd l { s with runs := s.runs ++ [keyRun0 (.keygen ρ) (entryAt (.keygen ρ) T δ r [] n j (κ j)).transcript
      ((entryAt (.keygen ρ) T δ r [] n j (κ j)).out + Pi.single .wideMask (wd j)) (entryAt (.keygen ρ) T δ r [] n j (κ j)).party] }
    rw [h4, h5] at this ⊢
    simpa using this

variable (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem lq_zero_keyG (j : Party G) : lateAt g (.keygen ρ) S own (keyQ (.keygen ρ) D₀) 0 j = ([], keyQ (.keygen ρ) D₀ j) := by
  obtain ⟨f, k, hf, -, -⟩ := keyQ_fly (.keygen ρ) D₀ j
  simp only [lateAt, hf]; rfl

theorem lhalf_zeroG (s : State G) (hs : s.runs = (S.sort (· ≤ ·)).map fun j => keyRun0 (.keygen ρ) D₀ (own j) j) :
    LHalf g (.keygen ρ) S own (fun _ => 0) D₀ (keyQ (.keygen ρ) D₀) (fun j => (S.sort (· ≤ ·)).idxOf j) 0 ∅ s := by
  refine ⟨fun j hj => ?_, fun i _ m hm f k hf hie => ?_, fun i _ m hm key sh h => ?_, fun i _ m hm key h => ?_⟩
  · have hmem : j ∈ S.sort (· ≤ ·) := (mem_sort _).2 hj
    simp only [notMem_empty, if_false, hs, List.getElem?_map, List.getElem?_idxOf hmem]
    simp only [Option.map_some, lrun, lq, lq_zero_keyG]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨f', k', hf', he, -⟩ := keyQ_fly (.keygen ρ) D₀ i
    simp only [lq, lq_zero_keyG, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
    rw [he] at hie; simp at hie
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_keyG] at h
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_keyG] at h
end MoulinHelped.Witness
