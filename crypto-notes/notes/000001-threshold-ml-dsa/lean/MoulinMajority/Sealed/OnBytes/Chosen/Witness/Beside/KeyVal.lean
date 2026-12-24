import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.RunScriptKey
/-! # The run beside a corrupt member: KeyVal -/
open Moulin MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}
abbrev mk0 : Task (trio 1) := .keygen 0
theorem mk0_ok : mk0.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show ((trio 1).members 0).Nonempty; rw [trio_on_zero]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩
  · show (trio 1).threshold 0 ≤ #((trio 1).members 0); rw [trio_on_zero, Finset.card_fin]; rfl
theorem make_values (hS : Shifts) (hF : mk0.plan.Fits mk0) (δ : Row → ℕ → Pair) (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) :
    ∃ T : Table (trio 1), (∀ j c, c ∈ (trio 1).corrupt → T j c = 0 ∧ T c j = 0) ∧ ¬ Find.Bad mk0 (Find.totals mk0 (own' mk0 T δ)) ∧
      ∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n := by
  obtain ⟨T, zero, -, hT⟩ := exists_totalsC hS (trio_ok 1) mk0 mk0_ok rfl hF δ fun n => if n < mk0.plan.signs then sg n else 0
  have hlen : mk0.plan.signs + mk0.plan.masks + 24 ≤ (mk0.plan.count mk0 false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T', z, -, -, d, e⟩ := exists_seen hS (trio_ok 1) mk0 rfl mk0_ok hF δ T zero sg
    fun n hn => by have : mk0.plan.signs = 30984 := rfl; rw [hT n (by omega), if_pos (by omega)]
  refine ⟨T', z, bad_congr d (not_bad_of _ mk0_ok _ (fun n hn => ?_) fun c hc => ?_), e⟩
  · rw [hT n (by omega), if_pos hn]; exact hsg n
  · rw [hT _ (by omega), if_neg (by omega)]
end MoulinMajority.Witness.Beside
