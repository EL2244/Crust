import NilasRoot.Statement
import Common.Ladder.Witness.Problems
/-! # The joined game passes each approved request on, and the second term counts unapproved signatures alone -/
noncomputable section
namespace NilasRoot.Desk
open Common Common.Ladder

/-- The approver runs its test. Each request that passes goes to the root, whatever has passed before, and the root's reply shows. -/
theorem approval_passes (Y : Join) (x c a) (u : Desk Y) (h : Y.root.names x = some a) : Prod.fst <$> desk (.approve x c) u =
    ((approves u.input x c a.2).via fun z => call (R := Below Y) (Sum.inl z)) >>= fun t =>
      t.elim (pure none) fun _ => some <$> call (R := Below Y) (Sum.inr (Sum.inl x)) := by
  simp only [desk, h, Option.elim_some, map_bind]
  congr 1; funext t
  cases t <;> rfl
/-- If nothing is unapproved, the certified scheme is never forged. -/
theorem approved_loses (O : Oracles) (L : Leaf O) (h : ∀ c f s σ, ¬ L.unapproved c f s σ) (A) : L.forge A = 0 :=
  Problems.pr_eq_zero _ fun s r hr => by
    obtain ⟨_, -, hr⟩ := mem_bind.1 hr
    obtain ⟨_, -, hr⟩ := mem_bind.1 hr
    obtain ⟨⟨_ | x, _⟩, -, hr⟩ := mem_bind.1 hr
    · obtain rfl := mem_pure.1 hr
      exact id
    · obtain ⟨_, -, hr⟩ := mem_bind.1 hr
      obtain rfl := mem_pure.1 hr
      exact fun w => h _ _ _ _ w.2
end NilasRoot.Desk
