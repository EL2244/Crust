import Ml87.Glaze.Joined.Statement.Extract
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Order` at the constants of ML-DSA-87.
/-! # The session that deals at List keeps one order -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Function Classical

theorem earlyOrder : EarlyOrder := fun Γ => by
  have keep {z : Sid → Option (Coins Γ)} {id} {q : Option (Coins Γ)} (h : ∀ p ∈ z id, q.map (·.order) = some p.order) (id') :
      ∀ B ∈ (z id').map (·.order), (update z id q id').map (·.order) = some B := fun B e => by
    by_cases c : id' = id
    · subst c; obtain ⟨p, m, rfl⟩ := Option.map_eq_some_iff.1 e; rw [update_self]; exact h p m
    · rwa [update_of_ne c]
  have take {bad i id T B z r} (hr : r ∈ ((early Γ).own bad i (.take id T B) z).support) :
      r = (none, z) ∨ ∃ p q, z id = some p ∧ p.order = B ∧ q.order = B ∧ r.2 = update z id (some q) := by
    cases e : z id with
    | none => simp only [e, Option.elim_none] at hr; exact .inl ((PMF.mem_support_pure_iff ..).1 hr)
    | some p =>
      simp only [e, Option.elim_some] at hr
      split at hr
      · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact .inr ⟨p, _, rfl, by tauto, by tauto, rfl⟩
      · exact .inl ((PMF.mem_support_pure_iff ..).1 hr)
  refine ⟨fun z id => (z id).map (·.order), fun bad ⟨id, T, B, last, named⟩ z r hr => ?_, fun bad i x z r hr => ?_, fun bad i id T B z _ r hr ne => ?_⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only; split
    · exact keep fun p m => by simp_all
    · exact fun _ _ h => h
  · cases x with
    | take id T B =>
      obtain rfl | ⟨p, q, e, e₁, e₂, e₃⟩ := take hr
      · exact fun _ _ h => h
      · rw [e₃]; exact keep fun p' m => by obtain rfl := Option.some_inj.1 (e.symm.trans m); simp [e₁, e₂]
    | vouch id v => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact keep fun p m => by rw [Option.mem_def.1 m]; rfl
    | _ => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact fun _ _ h => h
  · obtain rfl | ⟨p, q, e, e₁, e₂, e₃⟩ := take hr
    · exact (ne rfl).elim
    · simp [e₃, e₂]

end Glaze.Game.Joined.Argument
