import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.CalmTop
/-! # The run beside a corrupt member: WalkFirst -/
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}
theorem make_ok : (Task.keygen 0 : Task (trio 1)).Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show ((trio 1).members 0).Nonempty; rw [trio_on_zero]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩
  · show (trio 1).threshold 0 ≤ #((trio 1).members 0); rw [trio_on_zero]; exact (Finset.card_fin 3).symm.le
theorem make_early (planned : Planned) (t : Task (trio 1)) (htm : t = .keygen 0) (T : Table (trio 1)) (δ : Row → ℕ → Pair)
    (r : ℕ → Broadcast (trio 1)) (hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (hnonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) (haud : (r 2).audited = ∅)
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hgood : ProgramSure t (own' t T δ)) (zero : ∀ j c, c ∈ (trio 1).corrupt → T j c = 0 ∧ T c j = 0) :
    ∃ N κ, KeyEarly T δ r N fun _ => κ := by
  have ht : t.Ok := htm ▸ make_ok
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨N, κ, h1, -, hd, hmin⟩ := first_new planned (trio_ok 1) t ht hn T δ r
    (by rw [haud, htr]; exact ⟨rfl, empty_subset _⟩) hb hgood
  subst htm
  have hu : ∀ j : Party (trio 1), j ∈ (Task.keygen 0 : Task (trio 1)).parties := fun j => by
    rw [show (Task.keygen 0 : Task (trio 1)).parties = univ from trio_on_zero]; exact mem_univ _
  exact ⟨N, κ, KeyEarly.of hδ h1 (fun j => hd j (hu j)) (fun n hn j κ' => hmin n hn j (hu j) κ') hnonce zero⟩
end MoulinMajority.Witness.Beside
