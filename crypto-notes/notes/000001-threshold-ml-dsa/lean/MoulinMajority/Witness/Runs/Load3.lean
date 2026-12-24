import MoulinMajority.Witness.Runs.KeyVal
import MoulinMajority.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem batch_values (hS : Shifts) (key : KeyInfo) (hkey : key.committee = 0) (hF : (tb key).plan.Fits (tb key)) (δ : Row → ℕ → Pair) :
    ∃ T : Table (trio 1), ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ)) := by
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  have hok : (tb key).Ok := by
    refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩, ?_, ?_⟩
    · show (trio 1).threshold key.committee ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; rfl
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have hcore : ((tb key).core false).Nonempty := by
    refine ⟨⟨0, by simp [trio]⟩, ?_⟩
    have hold : (tb key).parties = univ := rfl
    simp only [Task.core, Task.holders, Task.dealers, Task.degree, hold, Fin.sort_univ, List.mem_toFinset]
    rw [List.filter_eq_self.2 (fun x _ => by simp only [decide_eq_true_eq]; exact notMem_empty x)]
    refine List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩
    · simp [trio]
    · simp
  obtain ⟨T, hT⟩ := exists_totals hS (trio_ok 1) rfl (tb key) hok hF hcore
    (by intro j _; show j ∈ (trio 1).members key.committee; rw [hon]; exact mem_univ _) δ (fun n => if n < (tb key).plan.signs then 1 else 0)
  have hlen : (tb key).plan.signs + (tb key).plan.masks + 24 ≤ ((tb key).plan.count (tb key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  refine ⟨T, not_bad_of _ hok _ (fun n hn => ?_) (fun c hc => ?_)⟩
  · rw [hT n (by omega), if_pos hn]; exact one_ne_zero
  · rw [hT _ (by omega), if_neg (by omega)]

theorem tb_ok (key : KeyInfo) (hkey : key.committee = 0) : (tb key).Ok := by
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩, ?_, ?_⟩
  · show (trio 1).threshold key.committee ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; rfl
  · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩

def batchReplies : ℕ → Broadcast (trio 1) := fun n =>
  if n = 0 then { nonces := fun j => .inl (3 + j.val) } else if n = 2 then { audited := range 4 } else {}

end MoulinMajority.Witness
