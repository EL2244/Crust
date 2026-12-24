import Sylvanite.Spec.Lemmas.Math.Nizk.TailABasicMore
/-!
Round-by-round knowledge soundness of the core with tail A.
-/
set_option linter.unusedSectionVars false
open Polynomial Finset ENNReal
namespace Sylvanite.Nizk

/-- A wrong claim becomes the right one for at most two challenges. -/
theorem chainStep_le {K : Type} [Field K] [Fintype K] {c c' : K} (h : c ≠ c') (s s' : K × K) :
    Pr (U K) (fun r => chainStep c s r = chainStep c' s' r) ≤ 2 / (Fintype.card K : ℝ≥0∞) := by
  let p : K[X] := C (s.2 - s'.2) * X ^ 2 + C ((c - 2 * s.1 - s.2) - (c' - 2 * s'.1 - s'.2)) * X
    + C (s.1 - s'.1)
  have hp : ∀ r, p.eval r = chainStep c s r - chainStep c' s' r := fun r => by
    simp only [p, chainStep, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hne : p ≠ 0 := fun h0 => h (by
    have h1 := hp 0
    have h2 := hp 1
    simp only [h0, eval_zero, chainStep] at h1 h2
    linear_combination - h1 - h2)
  refine le_trans (Pr_mono' _ fun r hr => ?_) (by
    simpa using Pr_U_root hne (natDegree_quadratic_le (R := K)))
  rw [hp, hr, sub_self]

namespace TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

section
variable (f : ℕ → Option (Leaf F (Row m e) η)) (ms : List (Msg F K (k + l) η nz)) (xs : List X)

/-- The extracted rows. They depend on `Γ` and `C` only. -/
noncomputable def extP : Row m e → F[X] :=
  extRows (2 ^ T.logN) T.pt f (T.chalΓ xs) (getC ms)

/-- The extracted table: the `k` low coefficients of the extracted `W` rows. -/
noncomputable def extW : Fin m → Fin k → F := fun i c => (T.extP f ms xs (.inl (.inl i))).coeff c

/-- The extracted rows on the cube. -/
noncomputable def extTab : ℕ → K[X] :=
  tabW T.μ (fun i => T.extP f ms xs (.inl (.inl i))) (T.unplane fun t => T.extP f ms xs (.inr t))
    (T.unplane fun t => T.extP f ms xs (.inl (.inr t)))

theorem extP_take {i : ℕ} (h : 0 < i) : T.extP f (ms.take i) (xs.take i) = T.extP f ms xs := by
  rw [extP, T.chalΓ_take _ h, getC_take _ h, extP]

theorem extW_take {i : ℕ} (h : 0 < i) : T.extW f (ms.take i) (xs.take i) = T.extW f ms xs := by
  unfold extW; rw [T.extP_take f ms xs h]

theorem extTab_take {i : ℕ} (h : 0 < i) :
    T.extTab f (ms.take i) (xs.take i) = T.extTab f ms xs := by
  unfold extTab; rw [T.extP_take f ms xs h]

end

/-- The bad challenges of each round. -/
def bad (Rel : St → (Fin m → Fin k → F) → Prop) (a : ℕ) (st : St)
    (f : ℕ → Option (Leaf F (Row m e) η)) (ms : List (Msg F K (k + l) η nz)) (xs : List X)
    (x : X) : Prop :=
  let x₁ := xs.getD 1 default
  match xs.length with
  | 0 => ∃ Γ, T.decΓ x = some Γ ∧ DegBad (2 ^ T.logN) T.pt (k + l) a f Γ
  | 1 => ¬ Rel st (T.extW f ms xs) ∧ T.front.zok st (T.front.proj st x (T.extW f ms xs)) = true
  | 2 => ∃ γ, T.decγ x = some γ ∧ getZ ms ≠ T.front.proj st x₁ (T.extW f ms xs) ∧
      T.formT st x₁ γ (getZ ms) = cubeSum T.μ (tabA T.μ (T.formA st x₁ γ)) (T.extTab f ms xs) []
  | j + 3 =>
    let A := tabA T.μ (T.formA st x₁ (T.chalγ xs))
    let c := claim (T.formT st x₁ (T.chalγ xs) (getZ ms)) ms (T.chalr xs) j
    let c' := cubeSum T.μ A (T.extTab f ms xs) (T.chalr xs)
    ∃ r, T.decr x = some r ∧ c ≠ c' ∧
      chainStep c (getS ms j) r = chainStep c' (roundMsg T.μ A (T.extTab f ms xs) (T.chalr xs)) r

variable [Fintype F] [Fintype K] [Fintype X] {g a : ℕ} {εp : ℝ≥0∞}
  {Rel : St → (Fin m → Fin k → F) → Prop}

theorem bad_le (wf : T.Wf g) (hs : T.front.Sound Rel εp) (hda : k + l ≤ a) (st f ms xs) :
    Pr (U X) (T.bad Rel a st f ms xs) ≤ T.eps a εp xs.length := by
  unfold bad
  rcases xs.length with _ | _ | _ | j
  · exact degBad_dec_le wf.uΓ wf.pt_inj hda f
  · by_cases h : Rel st (T.extW f ms xs)
    · exact (Pr_eq_zero _ fun x hx => hx.1 h).le.trans (zero_le)
    · exact (Pr_mono' _ fun x hx => hx.2).trans (hs st _ h)
  · refine (wf.uγ.pr_le _).trans ?_
    by_cases h : getZ ms = T.front.proj st (xs.getD 1 default) (T.extW f ms xs)
    · exact (Pr_eq_zero _ fun x hx => hx.1 h).le.trans (zero_le)
    have hv : (fun r => algebraMap F K
        (getZ ms r - T.front.proj st (xs.getD 1 default) (T.extW f ms xs) r)) ≠ 0 := fun h0 =>
      h (funext fun r => sub_eq_zero.1 ((map_eq_zero (algebraMap F K)).1 (congrFun h0 r)))
    refine le_trans (Pr_mono' _ fun γ hγ => ?_) (Pr_U_linear hv
      ((T.unplane fun t => T.extP f ms xs (.inr t)).coeff 0
        + (T.unplane fun t => T.extP f ms xs (.inl (.inr t))).coeff 1))
    have h2 := hγ.2
    rw [extTab, T.cubeSum_form wf.mu_pos wf.cube wf.cols] at h2
    rw [← sub_eq_iff_eq_add'.2 h2]
    simp only [formT, ← sum_sub_distrib, ← mul_sub, ← map_sub, sub_sub_sub_cancel_right]
    rfl
  · refine (wf.ur.pr_le _).trans ?_
    generalize claim _ ms (T.chalr xs) j = c
    generalize cubeSum T.μ _ (T.extTab f ms xs) (T.chalr xs) = c'
    by_cases h : c = c'
    · exact (Pr_eq_zero _ fun x hx => hx.1 h).le.trans (zero_le)
    · exact (Pr_mono' _ fun r hr => hr.2).trans (chainStep_le h _ _)

theorem agree_le (wf : T.Wf g) (hda : k + l ≤ a) (st f ms xs) (_hm : ms.length = T.μ + 3)
    (hx : xs.length = T.μ + 3) (hc : T.iop.check st ms xs = true)
    (hb : ∀ i x, xs[i]? = some x → ¬ T.bad Rel a st f (ms.take i) (xs.take i) x)
    (hR : ¬ Rel st (T.extW f ms xs)) : (T.iop.agree st f ms xs).card ≤ a := by
  simp only [Iop.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hok, hfin⟩ := hc
  change ∀ i < T.μ + 3, T.ok st (ms.take (i + 1)) (xs.take (i + 1)) = true at hok
  have hb' : ∀ i (h : i < xs.length), ¬ T.bad Rel a st f (ms.take i) (xs.take i) xs[i] :=
    fun i h => hb i _ (List.getElem?_eq_getElem h)
  have hlen : ∀ i ≤ T.μ + 3, (xs.take i).length = i := fun i h => by simp; omega
  have hget : ∀ i (h : i < xs.length), xs.getD i default = xs[i] :=
    fun i h => List.getD_eq_getElem _ _ h
  have hsub : T.iop.agree st f ms xs ⊆ goodSet (2 ^ T.logN) T.pt f (T.chalΓ xs) (getC ms) :=
    agree_subset_goodSet (P := T.iop) fun i p => ⟨_, rfl⟩
  by_cases hE : (goodSet (2 ^ T.logN) T.pt f (T.chalΓ xs) (getC ms)).card ≤ a
  · exact (card_le_card hsub).trans hE
  -- the degree test
  have hdeg : ¬ DegBad (2 ^ T.logN) T.pt (k + l) a f (T.chalΓ xs) := by
    have h0 := hb' 0 (by omega)
    have h1 := hok 0 (by omega)
    simp only [ok, hlen 1 (by omega), getLastD_take (show 0 < xs.length by omega), if_true] at h1
    obtain ⟨Γ, hΓ⟩ := Option.isSome_iff_exists.1 h1
    rw [chalΓ, hget 0 (by omega), hΓ]
    exact fun h => h0 ⟨Γ, hΓ, h⟩
  -- the projection
  have hz : getZ ms ≠ T.front.proj st (xs.getD 1 default) (T.extW f ms xs) := by
    have h0 := hb' 1 (by omega)
    have h1 := hok 1 (by omega)
    simp only [ok, hlen 2 (by omega), getZ_take ms (show 1 < 1 + 1 by omega)] at h1
    simp only [bad, hlen 1 (by omega), T.extW_take f ms xs Nat.one_pos] at h0
    intro h
    rw [h, hget 1 (by omega)] at h1
    exact h0 ⟨hR, by simpa using h1⟩
  have hr : (T.chalr xs).length = T.μ := by rw [length_chalr]; omega
  -- batching and sumcheck
  have key : ∀ j ≤ T.μ, claim (T.formT st (xs.getD 1 default) (T.chalγ xs) (getZ ms)) ms
      (T.chalr xs) j ≠ cubeSum T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs)))
        (T.extTab f ms xs) ((T.chalr xs).take j) := by
    intro j hj
    induction j with
    | zero =>
      have h0 := hb' 2 (by omega)
      have h1 := hok 2 (by omega)
      simp only [ok, hlen 3 (by omega), getLastD_take (show 2 < xs.length by omega)] at h1
      obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.1 (show (T.decγ xs[2]).isSome = true by
        simpa using h1)
      simp only [bad, hlen 2 (by omega), T.extW_take f ms xs Nat.two_pos,
        T.extTab_take f ms xs Nat.two_pos, getZ_take ms Nat.one_lt_two,
        getD_take xs Nat.one_lt_two] at h0
      rw [chalγ, hget 2 (by omega), hγ]
      exact fun h => h0 ⟨γ, hγ, hz, h⟩
    | succ j ih =>
      have h0 := hb' (j + 3) (by omega)
      obtain ⟨r, hr1, -⟩ := T.ok_r (show j + 3 < xs.length by omega) (hok _ (by omega))
      simp only [bad, hlen (j + 3) (by omega), T.extTab_take f ms xs (show 0 < j + 3 by omega),
        getZ_take ms (show 1 < j + 3 by omega), getD_take xs (show 1 < j + 3 by omega),
        T.chalγ_take xs (show 2 < j + 3 by omega), chalr_take,
        getS_take ms (show 2 + j < j + 3 by omega),
        claim_take _ ms _ (show 2 + j ≤ j + 3 by omega) le_rfl] at h0
      rw [claim, take_succ_getD (by omega), ← chainStep_roundMsg (by simp; omega),
        T.chalr_getElem (by omega), hr1]
      exact fun h => h0 ⟨r, hr1, ih (by omega), h⟩
  -- the opened combination
  have hne : ofFn _ (getV T.μ ms) ≠ foldAll T.μ (T.chalr xs) (T.extTab f ms xs) 0 := by
    change T.final st ms xs = true at hfin
    simp only [final, decide_eq_true_eq] at hfin
    have := key _ le_rfl
    rw [List.take_of_length_le hr.le, cubeSum_full hr, ← hfin] at this
    exact fun h => this (by rw [h])
  have hP : ∀ r, (T.extP f ms xs r).natDegree ≤ k + l := fun r => extRows_natDegree_le r
  have h0 := eqv_ne_zero hr (T.chalr_ne (st := st) (ms := fun i => ms.take (i + 1))
    fun i hi => hok i (by omega)) 0
  refine le_trans (card_agree_le (y := fun i => algebraMap F K (T.pt i)) ?_ hne
    (ofFn_natDegree_le _) (T.natDegree_foldAll wf.mu_pos wf.cube hr (fun _ => hP _)
      (T.natDegree_unplane fun _ => hP _) (T.natDegree_unplane fun _ => hP _)) ?_) hda
  · intro i hi j hj h
    exact wf.pt_inj (goodSet_subset (hsub hi)) (goodSet_subset (hsub hj))
      ((algebraMap F K).injective h)
  · intro i hi
    obtain ⟨-, p, hp⟩ := Iop.mem_agree.1 hi
    have hv : ∀ r, (T.extP f ms xs r).eval (T.pt i) = _ := fun r =>
      (rowVal_eq_extRows hdeg (lt_of_not_ge hE) (hsub hi) r).symm.trans (rowVal_fill hp r)
    rw [extTab, T.eval_foldAll wf.mu_pos wf.cube hr, eval_unplane, eval_unplane]
    simp only [hv, Sum.elim_inl, Sum.elim_inr, comb_repr]
    field_simp
    ring

/-- Round-by-round knowledge soundness of tail A, with the errors `T.eps` and threshold `a`. -/
noncomputable def rbr (wf : T.Wf g) (hs : T.front.Sound Rel εp) (hda : k + l ≤ a) :
    Rbr T.iop Rel (T.eps a εp) a where
  ext _ f ms xs := T.extW f ms xs
  bad := T.bad Rel a
  round st f ms xs _ _ := T.bad_le wf hs hda st f ms xs
  last st f ms xs := T.agree_le wf hda st f ms xs

end TailA
end Sylvanite.Nizk
