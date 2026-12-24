import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: what the links carried -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Book)

variable {P : Setup} {X : Fix P}
/-- **The links carried the messages of all earlier rounds.** -/
theorem carSpec : X.CarSpec := by
  intro D z a b s mu y n slots d old old' w w' inbox inbox' out out' R hs
  dsimp only
  intro m hm x x' hx due
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  obtain ⟨ρ, e, rfl, rfl, rfl, rfl, es, rfl, rfl, ev, ew, -, ed, H⟩ := R.prev n rfl
  have k := R.inv.recs _ _ e
  have eT := R.inv.twins.T
  have v₁ : ρ.one.z.views m = w.views m := by rw [ev, update_of_ne hm.ne]
  have v₂ : ρ.two.z.views m = w.views m := by rw [k.views_eq, v₁]
  rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with lt | rfl
  · rw [extend_old (by omega), extend_old (by omega)]
    have u : ρ.slots m x x' = slots m x x' := by rw [es m lt]
    rcases hx with rfl | rfl
    · exact ⟨(k.baseA.gave m lt _ due).congr v₁ u, (k.baseB.gave m lt _ due).congr v₂ u, k.rel.gave m lt.le _ due⟩
    · exact ⟨(k.baseA.took m lt _ due).congr v₁ u, (k.baseB.took m lt _ due).congr v₂ u, k.rel.took m lt _ due⟩
  rcases hx with rfl | rfl
  · rw [extend_gave hm due.ne.symm, extend_gave hm due.ne.symm]
    obtain ⟨c, -, e₁, s₁⟩ := k.baseA.of_due due
    obtain ⟨c', -, e₂, s₂⟩ := k.baseB.of_due due
    have sl := (H.slots x' due.ne.symm).1
    rw [ed, show w.sent = ρ.one.z.sent by rw [ew]] at sl
    rw [v₁] at s₁
    rw [v₂, ← k.sent] at s₂
    exact ⟨e₁ ▸ s₁.car sl, e₂ ▸ s₂.car (eT ▸ sl), k.rel.gave _ le_rfl _ due⟩
  · rw [extend_in, extend_in]
    obtain ⟨⟨p, t⟩, ep⟩ := Option.isSome_iff_exists.1 ((H.due x).2.2 due)
    obtain ⟨c, rfl⟩ : ∃ c, p = .sealed c := by
      by_contra no
      obtain ⟨c, -, u, -⟩ := hs _ x rfl due
      exact no ⟨c, Option.some.inj ((H.clear x p t ep fun c u => no ⟨c, u⟩).1.symm.trans u)⟩
    have sl := (H.slots x due.ne).2
    rw [ed, ep] at sl
    have := H.sealed x c t ep
    split_ifs at this with hJ
    · obtain ⟨v, u, u'⟩ := sl
      have hh : X.Holds ρ.s x ρ.y := holds_iff.2 (.inl hJ)
      rw [this.2, this.1, bodyOf_sealed, Car, Car, if_pos hh, if_pos hh]
      exact ⟨⟨c, t, v, u', u, rfl⟩, ⟨c, t, v, u', eT ▸ u, rfl⟩, .rfl⟩
    · obtain ⟨ρ', e', es', -, ey, en, i₁, i₂⟩ := this
      have k' := R.inv.recs _ _ e'
      have hh := not_holds hJ R.started.honest
      have due' : ρ'.s.Due ρ'.n ρ'.y ρ.y := by rwa [es', ey, en]
      obtain ⟨b₁, -, e₁, c₁, t₁, -, s₁⟩ := k'.baseA.of_due due'
      obtain ⟨b₂, -, e₂, c₂, t₂, -, s₂⟩ := k'.baseB.of_due due'
      have al := k'.rel.gave _ le_rfl _ due'
      rw [k'.views_eq] at s₂
      rw [k'.view] at s₁ s₂
      rw [es', ey, en] at e₁ e₂ s₁ s₂ al
      rw [if_neg hh] at s₁ s₂
      rw [i₁, i₂, bodyOf_sealed, bodyOf_sealed, Car, Car, if_neg hh, if_neg hh]
      exact ⟨⟨b₁, s₁.1, e₁⟩, ⟨b₂, s₂.1, e₂⟩, al⟩
end Stateless.Steps.Ops.Fix
