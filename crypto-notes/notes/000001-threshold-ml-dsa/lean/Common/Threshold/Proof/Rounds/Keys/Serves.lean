import Common.Threshold.Proof.Rounds.Keys.Life
/-! # The toy of keys meets the positive claim -/
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {s : ℕ} {mobile : Prop} {g : Hash G → F}

theorem facts : Facts s g (model Φ .none mobile) (Inv s) where
  init C := Inv.start (g := g) C _ (by simp)
  session _ _ _ _ t i := (ends (fun _ _ _ _ _ => trivial) i t).mono fun _ _ h =>
    ⟨h.1, fun sf a => ⟨fun f hf => ((h.2 sf (allFair_of a)).1 f hf).1, (h.2 sf (allFair_of a)).2⟩⟩
  made _ _ _ _ i a r hr X D k := by
    obtain ⟨h, e, m, sh, -⟩ := (i.fine r hr).made (fun _ n => auth_of a n) k
    exact ⟨⟨h, e, m⟩, sh.imp (fun q => ⟨_, q⟩) fun ⟨x, q⟩ => ⟨h, x, q⟩⟩
  got m _ _ c i a own h x D li d hd cl := by
    have n := (clean_iff _ _).1 cl
    rw [← i.listed, Option.map_eq_some_iff] at li
    obtain ⟨⟨x', C, D'⟩, e, q⟩ := li
    cases q
    obtain ⟨v, p | ⟨run, _, _, p, ⟨_, _, st⟩, -⟩⟩ := i.core.holder h _ C _ d e hd (auth_of a n) n
    · obtain ⟨y, D', k, C', z, q₁, q₂, q₃, q₄, -, q₅, -⟩ := (i.net.sound d n).held _ _ p
      obtain ⟨_, _, _, _, r₁, r₂, -, r₄, -⟩ := (i.net.sound d n).view _ _ q₃
      obtain rfl := Option.some.inj (q₁.symm.trans r₁)
      obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using q₂.symm.trans r₂
      exact ⟨d, rfl, _, y, plan_shape q₂ fun X hX => q₄ ▸ r₄ X hX, (i.net.sound d n).job _ _ q₁, q₅.1, q₅.2⟩
    · exact absurd (own _ _ _ _ _ st) p
theorem serves : Serves := fun _ _ _ _ _ _ _ _ _ _ _ _ o => by
  refine (fixedAndRandom_ge _ (ε := 0) fun g => ?_).imp fun E h => le_antisymm (Env.pr_le_one _ _) ((sub_zero (1 : ℝ)).ge.trans h)
  rw [sub_zero]; exact (serves_of facts o).ge
end Common.Threshold.Rounds.Keys
