import MoulinHelped.Witness.Packed.KeyNEarly
import MoulinHelped.Witness.Runs.MoreLate
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (LHalf LCalmX NoWave)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)
  (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch)) (old : List (Party G × KeyInfo × MoulinMajority.Vals))

theorem list_storedN (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s → More.OldOrStored g t S own q₀ old s →
    ∃ xs s', PathW g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧
      More.OldOrStored g t S own q₀ old s'
  | [], D', s, _, _, hs, hf => ⟨[], s, PathW.nil g _, by simpa using hs, hf⟩
  | j :: l, D', s, hnd, hl, hs, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hf₁ := More.half_stored g t S own no D₀ q₀ old d hn hcalm hs hj hjD hfix hf
    have hp₁ := PathW.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hf'⟩ := list_storedN d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁ hf₁
    refine ⟨_ ++ xs, s', PathW.append g hp₁ hp, ?_, hf'⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rwa [e]

theorem rounds_storedN (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    More.OldOrStored g t S own q₀ old s →
    ∃ xs s', PathW g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧
      More.OldOrStored g t S own q₀ old s'
  | 0, n, s, _, hs, hf => ⟨[], s, PathW.nil g _, hs, hf⟩
  | k + 1, n, s, hk, hs, hf => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hf₁⟩ := list_storedN g t S own no D₀ q₀ old d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs hf
    have hs₁' := LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs', hf'⟩ := rounds_storedN d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁' hf₁
    exact ⟨_ ++ xs, s', PathW.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hf'⟩
end MoulinHelped.Packed.Wit
