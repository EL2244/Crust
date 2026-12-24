import MoulinHelped.Witness.Runs.Easy
import MoulinHelped.Witness.Runs.Half
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def small' (k : ℕ) : Setup :=
  ⟨2 * k + 1, 1, 1, 0, 0, 0, univ.filter fun j => j.val < k, fun _ => 0, fun j => j.val + 1, fun _ => 2 * k + 1, fun _ => .c32, fun _ => k⟩

theorem mem_small'_C {j : Party (small' 1)} : j ∈ (small' 1).corrupt ↔ j.val < 1 :=
  ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
theorem small'_on_zero : (small' 1).members 0 = univ := by ext j; exact ⟨fun _ => mem_univ _, fun _ => mem_filter.2 ⟨mem_univ _, rfl⟩⟩
theorem small'_ok : (small' 1).Ok := by
  refine ⟨fun j => ⟨by simp [small'], by have := j.2; simp only [small'] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [small']; exact Nat.succ_lt_succ hab
  · calc #((small' 1).members ρ ∩ (small' 1).corrupt) ≤ #(small' 1).corrupt := card_le_card inter_subset_right
      _ = 1 := by decide
      _ = (small' 1).f ρ := rfl
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [small'], by rw [small'_on_zero, Finset.card_fin]; simp [Setup.minBatch, small'], rfl⟩
    · left; ext j; simp only [notMem_empty, iff_false]; intro h; exact hρ (mem_filter.1 h).2.symm
def one' : Party (small' 1) := ⟨1, by simp [small']⟩
theorem small'_make_ok : (Task.keygen 0 : Task (small' 1)).Ok := by
  refine ⟨subset_rfl, ⟨one', by simp [Task.parties, small'_on_zero]⟩, ?_, trivial⟩
  show (small' 1).threshold 0 ≤ #((small' 1).members 0); rw [small'_on_zero, Finset.card_fin]; simp [small']

def g₀ : Oracles := fun z => (Ora.law z).support_nonempty.some

theorem reached_init {G : Setup} (g : Oracles) : Reached g (Play.init : Play G) := ⟨[], .nil _⟩

theorem small_make_ok : (Task.keygen 0 : Task (small 1)).Ok := by
  refine ⟨subset_rfl, ⟨one, by simp [Task.parties, small_on_zero]⟩, ?_, trivial⟩
  show (small 1).threshold 0 ≤ #((small 1).members 0); rw [small_on_zero, small_card_univ]; simp [small]

theorem one_leads : (Task.keygen 0 : Task (small 1)).IsLeader one := by
  show ((small 1).members 0 \ (small 1).corrupt).min = some one
  have hm : one ∈ (small 1).members 0 \ (small 1).corrupt := by rw [small_on_zero, mem_sdiff, mem_small_C]; exact ⟨mem_univ _, by simp [one]⟩
  refine le_antisymm (Finset.min_le hm) (Finset.le_min fun b hb => ?_)
  rw [small_on_zero, mem_sdiff, mem_small_C] at hb
  have : ¬ b.val < 1 := hb.2
  exact WithTop.coe_le_coe.2 (Fin.le_iff_val_le_val.2 (by simp only [one]; omega))

theorem one_mem : one ∈ ((Task.keygen 0 : Task (small 1)).parties ∪ (Task.keygen 0 : Task (small 1)).receivers) \ (small 1).corrupt := by
  rw [mem_sdiff, mem_small_C]; exact ⟨mem_union_left _ (by simp [Task.parties, small_on_zero]), by simp [one]⟩

theorem refused : Refused := by
  refine ⟨⟨small 1, g₀, Play.init, Task.batch ∅ ⟨0, 0, 0, 0, 0⟩ 4, small_ok le_rfl (by norm_num), reached_init _, ?_⟩,
    ⟨small 1, g₀, Play.init, ⟨0, by simp [small]⟩, Task.keygen 0, small_ok le_rfl (by norm_num), reached_init _, small_make_ok,
      by rw [mem_sdiff, mem_small_C]; simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨-, ⟨x, hx⟩, -⟩; simp [Task.parties] at hx
  · obtain ⟨δ, hδ⟩ : ∃ δ : Row → ℕ → Pair, ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support :=
      ⟨fun row => (PMF.support_nonempty _).some, fun row => (PMF.support_nonempty _).some_mem⟩
    obtain ⟨k, hk⟩ := member_first (Task.keygen 0 : Task (small' 1)) one'
    have hj : one' ∈ ((Task.keygen 0 : Task (small' 1)).parties ∪ (Task.keygen 0 : Task (small' 1)).receivers) \ (small' 1).corrupt := by
      rw [mem_sdiff, mem_small'_C]; exact ⟨mem_union_left _ (by simp [Task.parties, small'_on_zero]), by simp [one']⟩
    have hst := start_eq (0 : Table (small' 1)) δ (ρ := Task.plan) (U := later (small' 1) g₀) false World.ideal 0 World.empty
      (GameState.init.2, false) one' (.keygen 0) small'_make_ok hj (by simp [World.empty, small']) rfl
      (fun _ => by simp [World.empty, Task.cap, small']) hk
    exact ⟨small' 1, g₀, _, one', Task.keygen 0, small'_ok, ⟨_, Path.pinned g₀ 0 δ hδ pins hst⟩, small'_make_ok, hj,
      le_of_eq rfl⟩
  · refine ⟨small 1, g₀, Play.init, one, Task.batch univ ⟨0, 0, 0, 0, 0⟩ 4, small_ok le_rfl (by norm_num), reached_init _,
      ⟨by show univ ⊆ (small 1).members 0; rw [small_on_zero], ⟨one, mem_univ _⟩, ?_, ?_⟩,
      by rw [mem_sdiff, mem_small_C]; exact ⟨mem_union_left _ (mem_univ _), by simp [one]⟩,
      by simp [Play.init, World.empty, small], ?_⟩
    · refine ⟨by show (small 1).minBatch 0 ≤ #(univ : Finset (Party (small 1))); rw [small_card_univ]; simp [Setup.minBatch, small], rfl, ?_⟩
      decide
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
    · rfl
  · exact ⟨small 1, g₀, Play.init, one, Task.keygen 0, small_ok le_rfl (by norm_num), reached_init _, small_make_ok, one_mem,
      by simp [Play.init, World.empty, small], rfl, one_leads, by simp [Task.cap, small]⟩
end MoulinHelped.Witness
