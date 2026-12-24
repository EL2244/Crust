import KeyMoves.Proof.Through
import KeyMoves.Proof.Members

/-! # Outputs of a dealing, checks, the long opening and pads -/
namespace KeyMoves
open Finset
variable {T : Sorts} {M N : Type} [AddCommGroup M] [Module T.A M] [AddCommGroup N] [Module T.A N] {R : Rings T} {e₁ e₂ e₃ : ℝ}

/-- Any `w` dealers reach all outputs, by a linear map. -/
theorem Rings.Ok.solve (h : R.Ok e₁ e₂ e₃) {Z : Finset ℕ} (hZ : R.Points Z) {w : ℕ} (hw : #Z = w) : ∃ c : (Fin w → M) →ₗ[T.A] ℕ → M,
    (∀ y, ∀ i ∉ Z, c y i = 0) ∧ ∀ y S, Z ⊆ S → R.outputs S w (c y) = y := by
  have coef (i : ℕ) : ∃ l : ℕ → T.A, (i ∉ Z → l = 0) ∧ (i ∈ Z → ∀ x, R.weight Z i x = ∑ a ∈ range w, x ^ a * l a) := by
    by_cases hi : i ∈ Z
    · obtain ⟨l, hl⟩ := deg_iff.1 (R.deg_weight hi)
      have := card_pos.2 ⟨i, hi⟩
      exact ⟨l, fun n => absurd hi n, fun _ x => by rw [hl, show #Z - 1 + 1 = w by omega]; rfl⟩
    · exact ⟨0, fun _ => rfl, fun n => absurd n hi⟩
  choose l l₀ hl using coef
  have key (k a : Fin w) : ∑ i ∈ Z, R.pt i ^ (k : ℕ) * l i a = if k = a then 1 else 0 := by
    have := h.poly_unique hZ (c := (List.range w).map fun a => ∑ i ∈ Z, R.pt i ^ (k : ℕ) * l i a)
      (c' := (List.range w).map fun a => if (k : ℕ) = a then 1 else 0) (by simp) (by simp [hw]) fun j hj => by
        have e := h.through_at hZ (fun i => R.pt i ^ (k : ℕ)) hj
        rw [Rings.through, sum_congr rfl fun i hi => by rw [hl i hi]] at e
        simp only [poly_range, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, k.2, if_true, mul_sum, sum_mul] at e ⊢
        rw [← e, sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simpa [Fin.ext_iff] using List.map_inj_left.1 this a (by simp)
  refine ⟨LinearMap.pi fun i => ∑ a : Fin w, l i a • LinearMap.proj a, fun y i hi => by simp [l₀ i hi], fun y S hS => funext fun k => ?_⟩
  rw [Rings.outputs, ← sum_subset hS fun i _ hi => by simp [l₀ i hi]]
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_sum, smul_smul]
  rw [sum_comm]
  simp [← sum_smul, key]
theorem Rings.outputs_add (R : Rings T) (S : Finset ℕ) (w : ℕ) (x x' : ℕ → M) : R.outputs S w (fun i => x i + x' i) = R.outputs S w x + R.outputs S w x' :=
  funext fun _ => by simp [Rings.outputs, sum_add_distrib]
theorem Rings.outputs_smul (R : Rings T) (S : Finset ℕ) (w : ℕ) (a : T.A) (x : ℕ → M) : R.outputs S w (fun i => a • x i) = a • R.outputs S w x :=
  funext fun _ => by simp only [Rings.outputs, Pi.smul_apply, smul_sum]; exact sum_congr rfl fun _ _ => smul_comm ..
theorem Rings.outputs_congr (R : Rings T) {S : Finset ℕ} (w : ℕ) {x x' : ℕ → M} (h : ∀ i ∈ S, x i = x' i) : R.outputs S w x = R.outputs S w x' :=
  funext fun _ => sum_congr rfl fun i hi => by rw [h i hi]
/-- The outputs as a linear map. -/
def Rings.outputsL (R : Rings T) (S : Finset ℕ) (w : ℕ) : (ℕ → M) →ₗ[T.A] Fin w → M where
  toFun := R.outputs S w
  map_add' := R.outputs_add S w
  map_smul' := R.outputs_smul S w
theorem Rings.deg_outputs (R : Rings T) {P : Type} [AddCommGroup P] [Module T.A P] (S : Finset ℕ) (w : ℕ) (join : (Fin w → M) →ₗ[T.A] P) {d : ℕ}
    {F : ℕ → T.A → M} (h : ∀ i ∈ S, Deg d (F i)) : Deg d fun x => join (R.outputs S w (F · x)) := by
  have : Deg d fun x => ∑ i ∈ S, join (LinearMap.pi (fun a : Fin w => R.pt i ^ (a : ℕ) • LinearMap.id (R := T.A)) (F i x)) :=
    Deg.sum S fun i hi => ((h i hi).map _).map _
  refine this.congr fun x => ?_
  rw [← map_sum]; congr 1; funext a; simp [Rings.outputs]
/-- `Comb` and `spread` as linear maps. -/
def Rings.combL (R : Rings T) (γ : T.B) : Cell T →ₗ[T.A] T.B := LinearMap.snd T.A T.V T.B + (R.comb γ).comp (LinearMap.fst T.A T.V T.B)
theorem Rings.combL_apply (R : Rings T) (γ : T.B) (c : Cell T) : R.combL γ c = R.Comb γ c := rfl
theorem share_nonneg (X : Type) [Fintype X] (p : X → Prop) : 0 ≤ share X p := by unfold share; positivity
theorem Rings.Ok.comb_rare (h : R.Ok e₁ e₂ e₃) (h₁ : 0 ≤ e₁) {y : Cell T} (hy : y ≠ 0) : share T.B (fun γ => R.Comb γ y = 0) ≤ e₁ := by
  by_cases e : y.1 = 0
  · have : y.2 ≠ 0 := fun e' => hy (Prod.ext e e')
    simpa [share, Rings.Comb, e, this] using h₁
  · simpa only [Rings.Comb, add_comm y.2, add_eq_zero_iff_eq_neg] using h.comb y.1 e (-y.2)
theorem Rings.spread_eq (R : Rings T) (w : ℕ) (v : T.V) (j : ℕ) : R.spread w v j = poly (List.ofFn (R.cut w v)) (R.pt j) := (poly_ofFn ..).symm
theorem Rings.spread_linear (R : Rings T) (w j : ℕ) : ∃ f : T.V →ₗ[T.A] T.V, ∀ v, R.spread w v j = f v :=
  ⟨∑ h : Fin w, R.pt j ^ (h : ℕ) • (LinearMap.proj h).comp (R.cut w), fun v => by simp [Rings.spread]⟩
theorem Rings.Ok.nonneg (h : R.Ok e₁ e₂ e₃) (hV : Nontrivial T.V) : 0 ≤ e₁ ∧ 0 ≤ e₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
  exact ⟨(share_nonneg ..).trans (h.comb v hv 0), (share_nonneg ..).trans (h.weigh v hv)⟩
/-- Pads among the members of `H` can take up any amounts that sum to zero. The pad of a pair enters with the sign of `Setup.padding`. -/
theorem pads_absorb (H : Finset ℕ) : ∃ π : (ℕ → M) →+ ℕ → ℕ → M, ∀ z : ℕ → M, ∑ j ∈ H, z j = 0 → ∀ j ∈ H,
    z j + ∑ l ∈ H.erase j, (if j < l then π z (min j l) (max j l) else - π z (min j l) (max j l)) = 0 := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · exact ⟨0, by simp⟩
  obtain ⟨m, hm, least⟩ : ∃ m ∈ H, ∀ l ∈ H, m ≤ l := ⟨_, H.min'_mem hH, H.min'_le⟩
  refine ⟨AddMonoidHom.mk' (fun z a b => if a = m then z b else 0) fun z z' => by funext a b; simp only [Pi.add_apply]; split <;> simp,
    fun z hz j hj => ?_⟩
  simp only [AddMonoidHom.mk'_apply]
  by_cases e : j = m
  · subst e
    rw [← hz, ← add_sum_erase H z hj]
    refine congrArg _ (sum_congr rfl fun l hl => ?_)
    have : j < l := lt_of_le_of_ne (least l (mem_of_mem_erase hl)) (ne_of_mem_erase hl).symm
    simp [this, this.le]
  · have lt : m < j := lt_of_le_of_ne (least j hj) (Ne.symm e)
    rw [sum_eq_single_of_mem m (mem_erase.2 ⟨lt.ne, hm⟩) fun l hl ne => by
      have := least l (mem_of_mem_erase hl)
      rw [if_neg (show ¬ min j l = m by omega)]; simp]
    simp [lt.le, lt.not_gt]

theorem Com.Ok.lines {D : Design T} {K : Com T} (h : K.Ok D) {U : Finset ℕ} (hU : U ⊆ K.all) : (D.rings K.setting.profile).Lines U := fun _ hu =>
  have := mem_Icc.1 (hU hu); ⟨this.1, this.2.trans h.2.2.2.1⟩

end KeyMoves
