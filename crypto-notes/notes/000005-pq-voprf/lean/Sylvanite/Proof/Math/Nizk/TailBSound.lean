import Sylvanite.Spec.Math.Nizk.TailBSound
import Sylvanite.Proof.Math.Nizk.TailBAlg
import Sylvanite.Proof.Math.Nizk.Prob
/-! Round-by-round knowledge soundness of core and tail B. -/
open Polynomial ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk

/-- `ρ` independent random combinations of a nonzero vector hit fixed values with probability at most `q^-ρ`. -/
theorem batch_le {F ι : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    {e : ι → F} (he : e ≠ 0) (δ : Fin ρ → F) :
    Pr (U (Fin ρ → ι → F)) (fun β => ∀ j, δ j + ∑ u, β j u * e u = 0)
      ≤ ((Fintype.card F : ℝ≥0∞) ^ ρ)⁻¹ := by
  refine (Pr_U_forall_le (E := fun j (b : ι → F) => δ j + ∑ u, b u * e u = 0)
    (ε := (Fintype.card F : ℝ≥0∞)⁻¹) fun j => ?_).trans_eq (by rw [Fintype.card_fin, ENNReal.inv_pow])
  exact le_trans (Pr_mono' _ fun b h => eq_neg_of_add_eq_zero_right h) (Pr_U_linear he (-δ j))

namespace TailB
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Fintype F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq g : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

/-- The extracted mask `T_j`. -/
noncomputable def extT (f : ℕ → Option (Leaf F (Row m ρ nb) η))
    (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) (j : Fin ρ) : F[X] :=
  T.extP f ms xs (.inr j) + T.shifted fun s => T.extP f ms xs (.inl (.inr (j, s)))

/-- The bad challenges: the degree test fails; a table outside the relation projects to a short
vector; false constraints batch to true claims. -/
def bad (Rel : St → (Fin m → Fin k → F) → Prop) (a : ℕ) (st : St)
    (f : ℕ → Option (Leaf F (Row m ρ nb) η)) (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X)
    (x : X) : Prop :=
  match xs.length with
  | 0 => ∃ Γ, T.decΓ x = some Γ ∧ DegBad (2 ^ T.logN) T.pt (k + l) a f Γ
  | 1 => ¬ Rel st (T.extW f ms xs) ∧ T.front.zok st (T.front.proj st x (T.extW f ms xs)) = true
  | _ => ∃ β, T.decβ x = some β ∧
      T.resid st (xs.getD 1 default) (getZ ms) (T.extW f ms xs) ≠ 0 ∧
      ∀ j, T.sumΩ (T.extT f ms xs j) +
        ∑ u, β j u * T.resid st (xs.getD 1 default) (getZ ms) (T.extW f ms xs) u = 0

variable {T} {Rel : St → (Fin m → Fin k → F) → Prop} {εp : ℝ≥0∞} {a : ℕ}

theorem bad_le (wf : T.Wf g) (hs : T.front.Sound Rel εp) (hda : dq ≤ a) (st f)
    (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) :
    Pr (U X) (T.bad Rel a st f ms xs) ≤ T.eps a εp xs.length := by
  unfold bad eps
  split
  · rename_i h
    rw [h]
    exact (wf.uΓ.pr_le _).trans (degBad_le wf.pt_inj (by have := wf.deg_lin; omega) f)
  · rename_i h
    rw [h]
    by_cases hr : Rel st (T.extW f ms xs)
    · simp [hr, Pr]
    · simpa [hr] using hs st _ hr
  · rename_i h0 h1
    split
    · exact absurd ‹_› h0
    · exact absurd ‹_› h1
    by_cases hr : T.resid st (xs.getD 1 default) (getZ ms) (T.extW f ms xs) = 0
    · exact (Pr_eq_zero _ fun x ⟨_, _, h, _⟩ => h hr).trans_le bot_le
    · exact (wf.uβ.pr_le _).trans ((Pr_mono' _ fun β h => h.2).trans
        (batch_le hr fun j => T.sumΩ (T.extT f ms xs j)))

theorem last_le (wf : T.Wf g) (hda : dq ≤ a) (st f) (ms : List (Msg F (k + l) η nz ρ dq))
    (xs : List X) (hm : ms.length = 3) (hx : xs.length = 3) (hc : T.iop.check st ms xs = true)
    (hb : ∀ i x, xs[i]? = some x → ¬ T.bad Rel a st f (ms.take i) (xs.take i) x)
    (hr : ¬ (Rel st (T.extW f ms xs) ∧ T.quad.Holds st (T.extW f ms xs))) :
    (T.iop.agree st f ms xs).card ≤ a := by
  classical
  obtain ⟨m₀, m₁, m₂, rfl⟩ := List.length_eq_three.1 hm
  obtain ⟨x₀, x₁, x₂, rfl⟩ := List.length_eq_three.1 hx
  simp only [Iop.check, iop, List.range_succ, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hok, hfin⟩ := hc
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, T.decΓ x₀ = some Γ := by
    simpa [ok, Option.isSome_iff_exists] using hok 0 (by simp)
  have hz : T.front.zok st (getZ [m₀, m₁, m₂]) = true := by simpa [ok, getZ] using hok 1 (by simp)
  obtain ⟨β, hβ⟩ : ∃ β, T.decβ x₂ = some β := by
    simpa [ok, Option.isSome_iff_exists] using hok 2 (by simp)
  have eΓ : T.chalΓ [x₀, x₁, x₂] = Γ := by simp [chalΓ, hΓ]
  have eβ : T.chalβ [x₀, x₁, x₂] = β := by simp [chalβ, hβ]
  have b0 : ¬ DegBad (2 ^ T.logN) T.pt (k + l) a f Γ := fun h => hb 0 x₀ rfl ⟨Γ, hΓ, h⟩
  have b1 : ¬ (¬ Rel st (T.extW f [m₀, m₁, m₂] [x₀, x₁, x₂]) ∧ T.front.zok st
      (T.front.proj st x₁ (T.extW f [m₀, m₁, m₂] [x₀, x₁, x₂])) = true) := hb 1 x₁ rfl
  have b2 : ¬ (T.resid st x₁ (getZ [m₀, m₁, m₂]) (T.extW f [m₀, m₁, m₂] [x₀, x₁, x₂]) ≠ 0 ∧
      ∀ j, T.sumΩ (T.extT f [m₀, m₁, m₂] [x₀, x₁, x₂] j) + ∑ u, β j u *
        T.resid st x₁ (getZ [m₀, m₁, m₂]) (T.extW f [m₀, m₁, m₂] [x₀, x₁, x₂]) u = 0) :=
    fun h => hb 2 x₂ rfl ⟨β, hβ, h⟩
  have ex : [x₀, x₁, x₂].getD 1 default = x₁ := rfl
  simp only [final, decide_eq_true_eq, eβ, ex] at hfin
  generalize hms : [m₀, m₁, m₂] = ms at *
  generalize hxs : [x₀, x₁, x₂] = xs at *
  by_contra! hlt
  have hne : T.resid st x₁ (getZ ms) (T.extW f ms xs) ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := (T.resid_eq_zero ..).1 h
    exact b1 ⟨fun h => hr ⟨h, h2⟩, h1 ▸ hz⟩
  obtain ⟨j, hj⟩ := not_forall.1 fun h => b2 ⟨hne, h⟩
  have hsub : T.iop.agree st f ms xs ⊆ goodSet (2 ^ T.logN) T.pt f Γ (getC ms) := by
    intro i hi
    simp only [Iop.agree, goodSet, Finset.mem_filter, iop, derive, eΓ] at hi ⊢
    obtain ⟨h1, p, hp⟩ := hi
    exact ⟨h1, _, hp⟩
  have hrow : ∀ i ∈ T.iop.agree st f ms xs, ∀ r, rowVal f r i = (T.extP f ms xs r).eval (T.pt i) := by
    intro i hi r
    by_contra h
    exact b0 ⟨getC ms, hlt.trans_le (Finset.card_le_card hsub), i, hsub hi, r,
      by simpa [extP, eΓ] using h⟩
  have hP (r) : (T.extP f ms xs r).natDegree ≤ k + l := extRows_natDegree_le _
  set Q' := T.extT f ms xs j + T.body st x₁ (β j) fun i => T.extP f ms xs (.inl (.inl i)) with hQ'
  have hdeg : (ofFn _ (getQ ms j) - Q').natDegree ≤ dq := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_ofFn_le _ _) ?_)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (hP _).trans (by have := wf.deg_lin; omega)
    · exact T.natDegree_shifted wf.shift_le fun s => hP _
    · exact T.natDegree_body wf.ω_inj wf.deg_lin wf.deg_quad _ _ _ fun i => hP _
  have hQne : ofFn _ (getQ ms j) - Q' ≠ 0 := fun h => hj (by
    have := hfin j
    rw [sub_eq_zero.1 h, hQ', sumΩ_add, T.sumΩ_body wf.ω_inj st x₁ (β j) (getZ ms)] at this
    unfold extW
    linear_combination this)
  have hinj : Set.InjOn T.pt (T.iop.agree st f ms xs) :=
    wf.pt_inj.mono fun i hi => (Finset.mem_filter.1 hi).1
  refine hQne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((T.iop.agree st f ms xs).image T.pt) ?_ ?_)
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hi).2
    have hv (r) := hrow i hi r
    simp only [rowVal, hp, iop, derive, fillLeaf, eβ, ex] at hv
    have h1 := hv (.inr j)
    have h2 (r) : p r = _ := hv (.inl r)
    simp only [Sum.elim_inr, h2] at h1
    simp only [hQ', extT, eval_sub, eval_add, eval_shifted, eval_body]
    linear_combination h1
  · rw [Finset.card_image_of_injOn hinj]
    omega

/-- Round-by-round knowledge soundness of core and tail B. -/
noncomputable def rbr (wf : T.Wf g) (hs : T.front.Sound Rel εp) (hda : dq ≤ a) :
    Rbr T.iop (fun st W => Rel st W ∧ T.quad.Holds st W) (T.eps a εp) a where
  ext _ := T.extW
  bad := T.bad Rel a
  round st f ms xs _ _ := bad_le wf hs hda st f ms xs
  last := last_le wf hda

end TailB
end Sylvanite.Nizk
