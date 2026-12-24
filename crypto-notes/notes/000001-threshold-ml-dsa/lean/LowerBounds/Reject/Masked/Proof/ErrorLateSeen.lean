import LowerBounds.Reject.Masked.Proof.View
import LowerBounds.Reject.Masked.Proof.Chain
/-! # What a coalition can compute of the shifted pieces

From its view and from the hidden values off the direction that it lacks, a coalition computes a vector that agrees with
the shifted pieces on all sums over the blocks of its level. -/
noncomputable section
namespace LowerBounds.Reject.Masked.ErrorLate
open MeasureTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec)
open scoped InnerProductSpace

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]

/-- The challenge times the key. -/
def keyShift (S : Model T R n M D) (d : D) (E : Fin M → Vec R n) : Vec R n :=
  fun rk => ∑ k, S.chal d rk.2 k * comb E S.key (rk.1, k)

/-- The known pieces in standard units, with the rest of the shown sum at the signer `i`, plus the chain's shifts. -/
def seen (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (A : Finset (Fin T)) (i : Fin T) (d : D)
    (x : Fin T → Vec R n) (z : Vec R n) (g : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) : Euc (Fin T × (Fin R × Fin n)) :=
  WithLp.toLp 2 (fun q => (if q.1 = i then z q.2 - ∑ h ∈ Aᶜ, x h q.2 - keyShift S d (S.hiddenOf g) q.2
    else if q.1 ∈ A then 0 else x q.1 q.2) / (S.width q.2.1 / √T)) + ((frame S X Ξ).B d).adjoint g

variable {S : Model T R n M D} {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)}

theorem seen_piecewise {A : Finset (Fin T)} (i : Fin T) (d : D) (x y : Fin T → Vec R n) (z : Vec R n)
    (g : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) : seen S X Ξ A i d (A.piecewise y x) z g = seen S X Ξ A i d x z g := by
  unfold seen
  congr 2
  ext q
  rw [sum_congr rfl fun h hh => by rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hh)]]
  by_cases hq : q.1 ∈ A <;> simp [hq]

theorem measurable_seen (hc : ∀ a b, Measurable fun d => S.chal d a b) (A : Finset (Fin T)) (i : Fin T) :
    Measurable fun p : (D × (Fin T → Vec R n) × Vec R n) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) =>
      seen S X Ξ A i p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have h2 : Measurable fun p : (D × (Fin T → Vec R n) × Vec R n) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) =>
      ((frame S X Ξ).B p.1.1).adjoint p.2 := by
    have := (measurable_B S X Ξ hc).2
    exact this.comp (f := fun p : (D × (Fin T → Vec R n) × Vec R n) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) => (p.1.1, p.2))
      (measurable_fst.fst.prodMk measurable_snd)
  unfold seen
  refine Measurable.add (Measurable.comp (WithLp.measurable_toLp 2 _) (measurable_pi_iff.2 fun q => ?_)) h2
  refine Measurable.div_const ?_ _
  split_ifs
  · refine Measurable.sub (by fun_prop) ?_
    simp only [keyShift, comb, Model.hiddenOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun k _ => ((hc _ _).comp measurable_fst.fst).mul (by fun_prop)
  · exact measurable_const
  · fun_prop

theorem slice_apply {κ σ : Type} (c : σ) (g : Euc (κ × σ)) (k : κ) : slice c g k = g (k, c) := rfl

theorem mem_perp {r : Fin (L + 1)} {v : Euc (Fin T × (Fin R × Fin n))}
    (h : ∀ c, ∀ u ∈ X.flat r, ∑ j, u j * v (j, c) = 0) : v ∈ ((frame S X Ξ).V r)ᗮ := by
  change v ∈ (tens _ (X.flat r))ᗮ
  rw [tens_orthogonal, mem_tens]
  refine fun c => (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
  rw [← h c u hu, PiLp.inner_apply]
  exact sum_congr rfl fun j _ => by simp [slice_apply, mul_comm]

/-- The shifts of the chain, summed against `u`, less the key's own shift, do not read the direction that `J` lacks. -/
theorem drift (hw : ∀ r, 0 < S.width r) (hX : X.Ok S.key) (hΞ : X.Shift Ξ) {J : ι} {i : Fin T} (hi : i ∈ X.miss J) (d : D)
    {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} (hg : g - g' ∈ (frame S X Ξ).U J) {u : Euc (Fin T)}
    (hu : u ∈ X.flat (X.level J)) (c : Fin R × Fin n) :
    ∑ j, u j * ((frame S X Ξ).B d).adjoint g (j, c) - u i * (keyShift S d (S.hiddenOf g) c / (S.width c.1 / √T)) =
      ∑ j, u j * ((frame S X Ξ).B d).adjoint g' (j, c) - u i * (keyShift S d (S.hiddenOf g') c / (S.width c.1 / √T)) := by
  let a : Euc (Fin M ⊕ ι) := WithLp.toLp 2 (Sum.elim S.key 0)
  have form : ∀ k : Euc ((Fin M ⊕ ι) × (Fin R × Fin n)),
      ∑ j, u j * ((frame S X Ξ).B d).adjoint k (j, c) - u i * (keyShift S d (S.hiddenOf k) c / (S.width c.1 / √T)) =
        S.spread c.1 * √T / S.width c.1 * ∑ b, S.chal d c.2 b * ⟪∑ j, u j • Ξ j - u i • a, slice (c.1, b) k⟫_ℝ := fun k => by
    have e : ∀ b, comb (S.hiddenOf k) S.key (c.1, b) = S.spread c.1 * ⟪a, slice (c.1, b) k⟫_ℝ := fun b => by
      simp only [comb, Model.hiddenOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, Fintype.sum_sum_type,
        a, slice_apply]
      simp [mul_sum, mul_comm, mul_left_comm, mul_assoc]
    simp only [adjoint_B, keyShift, e, inner_sub_left, sum_inner, real_inner_smul_left, mul_sub, sum_sub_distrib, mul_sum,
      sum_div]
    rw [sum_comm]
    refine congrArg₂ _ (sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring) (sum_congr rfl fun b _ => ?_)
    rw [div_div_eq_mul_div]; ring
  rw [form, form]
  refine congrArg _ (sum_congr rfl fun b _ => congrArg _ ?_)
  rw [← sub_eq_zero, ← inner_sub_right, ← map_sub]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (mem_tens.1 hg (c.1, b))
  have ha : ⟪X.padded J, a⟫_ℝ = 1 := by
    rw [← (hX.1 J).2.2.1]
    simp [Chain.padded, a, PiLp.inner_apply, Fintype.sum_sum_type, dotProduct]
  rw [← ht, real_inner_smul_right, real_inner_comm, inner_sub_right, Chain.shift_inner hX hΞ hu hi, real_inner_smul_right, ha]
  ring

theorem sum_seen {A : Finset (Fin T)} {i : Fin T} (hi : i ∈ A) (d : D) (x : Fin T → Vec R n) (z : Vec R n)
    (g : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) (u : Euc (Fin T)) (c : Fin R × Fin n) :
    ∑ j, u j * seen S X Ξ A i d x z g (j, c) =
      (∑ j ∈ Aᶜ, u j * x j c + u i * (z c - ∑ h ∈ Aᶜ, x h c)) / (S.width c.1 / √T) +
        (∑ j, u j * ((frame S X Ξ).B d).adjoint g (j, c) - u i * (keyShift S d (S.hiddenOf g) c / (S.width c.1 / √T))) := by
  simp only [seen, PiLp.add_apply, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  have e : ∀ w : ℝ, ∑ j, u j * (if j = i then w else if j ∈ A then 0 else x j c) = u i * w + ∑ j ∈ Aᶜ, u j * x j c := fun w => by
    rw [← sum_add_sum_compl A, sum_eq_single_of_mem i hi fun j hj hne => by simp [hj, hne], if_pos rfl]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    have h1 := mem_compl.1 hj
    rw [if_neg (by rintro rfl; exact h1 hi), if_neg h1]
  rw [e]
  ring

/-- Resampling what `J` lacks does not move the sums that it computes. -/
theorem seen_still (hw : ∀ r, 0 < S.width r) (hX : X.Ok S.key) (hΞ : X.Shift Ξ) {J : ι} {i : Fin T} (hi : i ∈ X.miss J)
    (d : D) (x : Fin T → Vec R n) (z : Vec R n) {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))}
    (hg : g - g' ∈ (frame S X Ξ).U J) : seen S X Ξ (X.miss J) i d x z g - seen S X Ξ (X.miss J) i d x z g' ∈
      ((frame S X Ξ).V (X.level J))ᗮ := by
  refine mem_perp fun c u hu => ?_
  simp only [PiLp.sub_apply, mul_sub, sum_sub_distrib]
  rw [sum_seen hi, sum_seen hi, drift hw hX hΞ hi d hg hu, sub_self]

/-- On a true view, the sums that `J` computes are those of the shifted pieces. -/
theorem seen_true (hw : ∀ r, 0 < S.width r) (hX : X.Ok S.key) (hΞ : X.Shift Ξ) {J : ι} {i : Fin T} (hi : i ∈ X.miss J)
    (d : D) (y : Euc (Fin T × (Fin R × Fin n))) {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))}
    (hg : g - g' ∈ (frame S X Ξ).U J) :
    seen S X Ξ (X.miss J) i d (S.piecesOf y) (S.shown d (S.hiddenOf g') (S.piecesOf y)) g -
      (y + ((frame S X Ξ).B d).adjoint g') ∈ ((frame S X Ξ).V (X.level J))ᗮ := by
  refine mem_perp fun c u hu => ?_
  simp only [PiLp.sub_apply, PiLp.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [sum_seen hi, drift hw hX hΞ hi d hg hu]
  have hs : S.width c.1 / √T ≠ 0 := (div_pos (hw _) (sqrt_pos.2 (by exact_mod_cast i.pos))).ne'
  have e1 : S.shown d (S.hiddenOf g') (S.piecesOf y) c =
      S.width c.1 / √T * ∑ j, y (j, c) + keyShift S d (S.hiddenOf g') c := by
    simp only [Model.shown, Pi.add_apply, Finset.sum_apply, Model.piecesOf, mul_sum]; rfl
  have e2 : ∑ j ∈ X.miss J, u j * y (j, c) = u i * ∑ j ∈ X.miss J, y (j, c) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [hu j i ((hX.1 J).2.1 j hj i hi)]
  rw [e1, ← sum_add_sum_compl (X.miss J) fun j => y (j, c), ← sum_add_sum_compl (X.miss J) fun j => u j * y (j, c), e2]
  simp only [Model.piecesOf, mul_left_comm (u _) (S.width c.1 / √T), ← mul_sum]
  generalize S.width c.1 / √T = s at hs
  field_simp
  ring

end LowerBounds.Reject.Masked.ErrorLate
