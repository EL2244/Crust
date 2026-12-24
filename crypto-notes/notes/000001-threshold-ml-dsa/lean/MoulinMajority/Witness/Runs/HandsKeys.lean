import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Runs.First
import MoulinMajority.Witness.Runs.KeyEnter
import MoulinMajority.Witness.Runs.LateHalf
import MoulinMajority.Witness.Runs.PassRound
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (ρ : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

structure KeyEarlyOn (N : ℕ) (κ : Party G → PrepResult G) : Prop where
  dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support
  long : 1 < N
  calm : Calm (.keygen ρ) T δ r N
  done : ∀ j ∈ G.members ρ, after (.keygen ρ) j (L (.keygen ρ) T δ r N) = .done (κ j)
  nonce : ∀ j ∈ G.members ρ, (r 0).nonces j = .inl (numbered (Task.keygen ρ : Task G) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members ρ)

def keepOn (N : ℕ) (κ : Party G → PrepResult G) (wd : Party G → Vals) (j : Party G) : OutputShares :=
  (entryAt (.keygen ρ) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)

structure KeyLateOn (N : ℕ) (κ : Party G → PrepResult G) (wd : Party G → Vals) (M : ℕ) (key : KeyInfo) : Prop where
  wide : ∀ j, wd j ∈ (fixed g drawWideMask).support
  calm : LCalm g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) M
  store : ∀ j ∈ G.members ρ, ∃ m ≤ M, ∃ sh, Ask.store key sh ∈
    (lateAt g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) m j).1
  report : ∀ j ∈ G.members ρ, ∃ m ≤ M, Ask.report key ∈
    (lateAt g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N)) m j).1
  home : key.committee = ρ

theorem enters_on (n : ℕ) (κ : Party G → PrepResult G) (wd : Party G → Vals) (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support) :
    ∀ (l : List (Party G)) (s : State G), Enters g (.keygen ρ) T δ r [] n κ l s { s with runs := s.runs ++ (l.map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) ((entryAt (.keygen ρ) T δ r [] n j (κ j)).out + Pi.single .wideMask (wd j)) j) }
  | [], s => by simp [Enters]
  | j :: l, s => by
    have h1 : (entryAt (.keygen ρ) T δ r [] n j (κ j)).transcript.task = .keygen ρ := rfl
    have h2 : (entryAt (.keygen ρ) T δ r [] n j (κ j)).runNo = 0 := by simp [entryAt, passedAfter]
    have h3 : (entryAt (.keygen ρ) T δ r [] n j (κ j)).keyNo = 0 := by simp [entryAt, passedAfter]
    obtain ⟨said, hy⟩ := enter_key g (entryAt (.keygen ρ) T δ r [] n j (κ j)) ρ h1 h2 h3 s (wd j) (hwd j)
    refine ⟨_, hy, ?_⟩
    have := enters_on n κ wd hwd l { s with runs := s.runs ++ [keyRun0 (.keygen ρ) (entryAt (.keygen ρ) T δ r [] n j (κ j)).transcript
      ((entryAt (.keygen ρ) T δ r [] n j (κ j)).out + Pi.single .wideMask (wd j)) (entryAt (.keygen ρ) T δ r [] n j (κ j)).party] }
    have hA : ∀ p, ({ task := .keygen ρ, past := p } : Transcript G).afterCommit = { task := .keygen ρ, past := p } := fun _ => Transcript.after_plain rfl
    simpa [entryAt, D, hA] using this

theorem lq_zero_on (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (j : Party G) :
    lateAt g (.keygen ρ) S own (keyQ (.keygen ρ) D₀) 0 j = ([], keyQ (.keygen ρ) D₀ j) := by
  obtain ⟨f, k, hf, -, -⟩ := keyQ_fly (.keygen ρ) D₀ j
  simp only [lateAt, hf]; rfl

theorem lhalf_zero_on (N : ℕ) (κ : Party G → PrepResult G) (wd : Party G → Vals) (s : State G)
    (hs : s.runs = ((G.members ρ).sort (· ≤ ·)).map fun j => keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r N) (keepOn ρ T δ r N κ wd j) j) :
    LHalf g (.keygen ρ) (G.members ρ) (keepOn ρ T δ r N κ wd) (fun _ => 0) (D (.keygen ρ) T δ r N) (keyQ (.keygen ρ) (D (.keygen ρ) T δ r N))
      (numbered (Task.keygen ρ : Task G) 0) 0 ∅ s := by
  refine ⟨fun j hj => ?_, fun i _ m hm f k hf hie => ?_, fun i _ m hm key sh h => ?_, fun i _ m hm key h => ?_⟩
  · have hmem : j ∈ (G.members ρ).sort (· ≤ ·) := (mem_sort _).2 hj
    simp only [notMem_empty, if_false, hs, numbered, zero_add, List.getElem?_map]
    rw [show (Task.keygen ρ : Task G).parties = G.members ρ from rfl, List.getElem?_idxOf hmem]
    simp only [Option.map_some, lrun, lq, lq_zero_on]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨f', k', hf', he, -⟩ := keyQ_fly (.keygen ρ) (D (.keygen ρ) T δ r N) i
    simp only [lq, lq_zero_on, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
    rw [he] at hie; simp at hie
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_on] at h
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_on] at h
end MoulinMajority.Witness
