import MoulinMajority.Proof.KemFailTop
import MoulinMajority.Proof.KemSpec
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool)

theorem hybrid_step (n : ℕ) : Game.chance (hybrid k fun l => decide (n ≤ l)) B ≤
    Game.chance (hybrid k fun l => decide (n + 1 ≤ l)) B + ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B) := by
  have o1 : (fun l => decide (n ≤ l)) = ownAt n true := funext fun l => by
    by_cases h1 : n < l <;> by_cases h2 : l = n <;> simp [ownAt, h1, h2] <;> omega
  have o2 : (fun l => decide (n + 1 ≤ l)) = ownAt n false := funext fun l => by simp [ownAt]
  rw [o1, o2, chance_hybrid k n B, chance_hybrid k n B, Fintype.sum_option, Fintype.sum_option, noted_none_eq]
  have hc (h : Party G) : k.K.cca ((toKem k n h).run B) =
      |(noted k n B (ownAt n true) (some h)).toReal - (noted k n B (ownAt n false) (some h)).toReal| := by
    rw [Kem.cca, chance_toKem, chance_toKem]
  have hz : ∀ h ∈ (univ : Finset (Party G)),
      (noted k n B (ownAt n true) (some h)).toReal - (noted k n B (ownAt n false) (some h)).toReal ≠ 0 → k.host h = h :=
    fun h _ hne => by
      by_contra hh
      simp [noted_off k n B _ hh] at hne
  have key : ∑ h, ((noted k n B (ownAt n true) (some h)).toReal - (noted k n B (ownAt n false) (some h)).toReal) ≤
      ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B) := by
    rw [← Finset.sum_filter_of_ne hz]
    exact Finset.sum_le_sum fun h _ => (le_abs_self _).trans_eq (hc h).symm
  rw [Finset.sum_sub_distrib] at key
  linarith

theorem answer_last : (KemCall.answer (Q := Empty) (R := Nothing) k true fun l => decide (k.m ≤ l)) =
    KemCall.answer k true fun _ => false := by
  funext x s
  rcases x with i | ⟨i, ct⟩
  · simp only [KemCall.answer]
    by_cases c : s.2.length < k.m ∧ k.host i = i
    · have : ¬ k.m ≤ s.2.length := by omega
      simp only [if_pos c, this, decide_false]
    · simp only [if_neg c]
  · rfl

theorem hybrid_chain : Game.chance (hybrid k fun _ => true) B ≤
    Game.chance (uniformRing k) B + ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B) := by
  have all (j : ℕ) : Game.chance (hybrid k fun l => decide (0 ≤ l)) B ≤ Game.chance (hybrid k fun l => decide (j ≤ l)) B +
      ∑ n ∈ range j, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ]; linarith [hybrid_step k B j]
  have first : (fun l : ℕ => decide (0 ≤ l)) = fun _ => true := funext fun l => by simp
  have last : Game.chance (hybrid k fun l => decide (k.m ≤ l)) B = Game.chance (uniformRing k) B := by
    rw [hybrid, answer_last]; rfl
  rw [← last]
  simpa [first] using all k.m

theorem ring_hop : Game.chance (kemGame k) B ≤ Game.chance (uniformRing k) B + (k.m * #{h | k.host h = h} * k.K.fail +
    ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B)) := by
  linarith [ring_le (k := k) B, hybrid_chain k B]
end MoulinMajority.KemHyb
