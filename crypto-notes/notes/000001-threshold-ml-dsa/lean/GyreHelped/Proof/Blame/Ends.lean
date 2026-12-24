import GyreHelped.Proof.Blame.GoodMore
import GyreHelped.Proof.Blame.EndsSign
/-! # Public blame: how an honest signer ends an attempt

An honest signer that has spent an attempt and not dropped its batch waits for a sum, has rejected the attempt, or has taken
all four sums. If the sums that it took are true, its signature then verifies. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common

variable {N r : ℕ}

/-- **On true sums each honest signer ends each attempt well.** -/
theorem ends_of_tookTrue {f : Final N r} (h : Reach f) (ht : f.TookTrue) : f.Ends := by
  intro b a B t hfd i _ hu
  obtain ⟨hb, ha⟩ := find_some hfd
  have hA := (h.real b B hb).att t (List.mem_of_getElem? ha)
  have k := (h.more b B hb).att a t ha
  cases h₁ : t.took i .digits with
  | none => exact Or.inr (Or.inr (Or.inr ⟨.digits, (hA.under i hu).2, h₁⟩))
  | some E =>
  cases h₂ : t.took i .nonce with
  | none => exact Or.inr (Or.inr (Or.inr ⟨.nonce, k.two i (by rw [h₁]; rfl), h₂⟩))
  | some M₂ =>
  obtain ⟨-, k2, k3⟩ := k.three i (by rw [h₂]; rfl)
  obtain ⟨M₃, h₃⟩ := Option.isSome_iff_exists.1 k2
  have hv : t.viewOf f.Γ i = some (f.Γ.view t.d (t.chalOf f.Γ i) E M₂ M₃) := by simp [Attempt.viewOf, h₁, h₂, h₃]
  by_cases hp : Passes t.d f.Γ.t (t.chalOf f.Γ i) (f.Γ.view t.d (t.chalOf f.Γ i) E M₂ M₃)
  swap
  · exact Or.inr (Or.inl ⟨_, hv, hp⟩)
  cases h₄ : t.took i .mask with
  | none => exact Or.inr (Or.inr (Or.inr ⟨.mask, k3 _ hv hp, h₄⟩))
  | some M₄ =>
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨xi, u, e, he, hX⟩ := k.rows
  have tr : ∀ row M, t.took i row = some M →
      M = trueSum (drawnRows f.Γ.a.2 t.d xi u e) (modq f.s.1) row (t.chalOf f.Γ i) := fun row M e => by
    rw [← hX]; exact ht b a B t hfd i row M e
  refine Or.inl ⟨f.Γ.sign β.msg (t.chalOf f.Γ i) (f.Γ.view t.d (t.chalOf f.Γ i) E M₂ M₃) M₄,
    by simp [Attempt.output, hβ, hv, h₄], ?_⟩
  exact verifies_true f.Γ h.key h.t t.d xi u he β (by rw [Attempt.chalOf, hβ, h₁]) (tr _ _ h₁) (tr _ _ h₂) (tr _ _ h₃)
    (tr _ _ h₄) hp

/-- **An honest signer ends badly no more often than one takes a false sum.** -/
theorem ends_le {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r) :
    (W H expandA).Pr (play T F fun f => ¬ f.Ends) ≤ (W H expandA).Pr (play T F fun f => ¬ f.TookTrue) :=
  play_mono T F fun _ _ h hn ht => hn (ends_of_tookTrue h ht)
end GyreHelped.Blame
