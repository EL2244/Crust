import RimeCapped.Witness.Any.Gather
import RimeCapped.Witness.Any.Zero
/-! # The answers on the path of zeros -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {D : Draws G} {A : Mat}

theorem exists_good {κ : Choice} {ℓ : ℕ} (F : Fit G κ ℓ) (h : κ.δ < 1) : ∃ A, Good G.ρ κ A := by
  by_contra n
  have k := F.row.1.smoothing.2.2.2.2.2
  simp only [ind_pos (not_exists.1 n _), mean_const] at k
  exact absurd (ENNReal.one_le_ofReal.1 k) h.not_ge
/-- H is the constant o, pads, tags and masks are 0, and the coins of the three uses are v₀, v₁ and v₂. -/
def zeroOra (o : Out) (keys : G.ρ.Keys) (v₀ v₁ v₂ : D.Coins) : Ora D where
  H _ := o
  C := fun
    | .token .. | .view .. | .view2 .. | .view3 .. | .tag .. | .mask .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0)
    | .order .. => keys | .draw _ u _ => ![v₀, v₁, v₂] u
  tag := 0
  mask := 0
  dom := .univ
theorem zeroOra_fits (s : D.short = pure false ∧ D.short' = pure false) (o keys) {v₀ v₁ v₂} (m₀ : v₀ ∈ D.coins.support)
    (m₁ : v₁ ∈ D.coins.support) (m₂ : v₂ ∈ D.coins.support) : (zeroOra o keys v₀ v₁ v₂ : Ora D).Fits := fun c => by
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  cases c with
  | low => rw [Cell.law, s.1]; exact pd _
  | high => rw [Cell.law, s.2]; exact pd _
  | draw _ u _ => fin_cases u; exacts [m₀, m₁, m₂]
  | _ => exact PMF.mem_support_uniformOfFintype _
/-- On some answers each Commit passes with nonces 0, and each attempt lives on one set with refinements 0, w₁ = 0 and one challenge. -/
theorem zero_run (Z : ZeroPath D A) (J : 1 ≤ G.ρ.J) : ∃ (O : Ora D) (I₀ : Places G.ρ.m) (c₀ : Challenge), O.Fits ∧ O.dom = .univ ∧ c₀ ∈ Ball ∧
    (∀ mu w, O.ch mu w = c₀) ∧ O.mask = 0 ∧ (∀ i gid tk, O.commit i A gid tk ≠ none) ∧
    ∀ P : Plan G, P.a.2 = A → ∀ B : Begun O P, (∀ n j, B.Y n j = 0) ∧ ∀ j, ∃ e, B.Lives j e I₀ 0 ∧ B.w j e I₀ 0 = 0 ∧
      (∀ e' I r, B.Lives j e' I r → e' = e ∧ I = I₀ ∧ r = 0) ∧
      ∀ mu mute n, P.S.at n ∉ mute → B.ready mu mute n (Key.of 0 0) j = some (B.set mu j e I₀ 0 n) := by
  obtain ⟨v₀, m₀, h₀⟩ := Z.nonce
  obtain ⟨v₁, m₁, h₁⟩ := Z.finer
  obtain ⟨v₂, m₂, h₂⟩ := Z.accept
  obtain ⟨keys, I₀, hI⟩ := Z.sets
  obtain ⟨o, ho⟩ := exists_ball
  have F := zeroOra_fits Z.short o keys m₀ m₁ m₂
  refine ⟨zeroOra o keys v₀ v₁ v₂, I₀, _, F, rfl, ho, fun _ _ => rfl, rfl,
    commit_ne F Z.short fun _ _ => congrArg Option.isSome h₀, fun P hP B => ?_⟩
  subst hP
  have Y n j : B.Y n j = 0 := Option.some.inj ((B.hY n j).symm.trans h₀)
  have sets j e : B.sets j e = some I₀ := by
    rw [Begun.sets, B.low_sum]
    simp only [Y, image_zero, index_zero, low_zero, sum_const_zero]
    exact hI e
  have R {j e I r} (L : B.Lives j e I r) : I = I₀ ∧ r = 0 :=
    ⟨Option.some.inj (L.2.1.symm.trans (sets j e)), funext fun n => Option.some.inj ((L.2.2 n).symm.trans (Y n j ▸ h₁ I))⟩
  refine ⟨Y, fun j => ?_⟩
  obtain ⟨e, I, r, L⟩ := B.lives (j := j) ⟨⟨0, J⟩, by rw [sets]; rfl⟩ fun n I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
  obtain ⟨rfl, rfl⟩ := R L
  refine ⟨e, L, ?_, fun e' I' r L' => ⟨Option.some.inj (L'.1.symm.trans L.1), R L'⟩, fun mu mute n hn => (L.ready hn).trans (if_pos ⟨(Z.admits _ _ ho).1, ?_⟩)⟩
  · simp only [Begun.w, Y, image_zero, index_zero, Pi.zero_apply, steps_zero, sum_const_zero]
    exact highs_zero (congrFun Z.offset e) I
  · rw [rest_zero, show B.y j 0 n = 0 by simp [Begun.y, Y]]
    exact h₂ _ _
end RimeCapped.Any.Wit
