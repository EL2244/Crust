import NistP.Formulas.LowerBound.Sums
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic

/-!
# The degree bound, by the growth of dimensions

For a space `V` of known values that holds 1 and has finite dimension, `V ^ D` is the span of all products of `D` of them. A step at most doubles its
dimension: after `k` steps from `V₀` it is at most `2 ^ k` times that of `V₀ ^ D`, for every `D`. This is Strassen's
degree bound for programs without division, in a form that needs neither degrees of varieties nor Bézout's inequality
(Schönhage, Theoret. Comput. Sci. 3, 1976, and Smolensky, Comput. Complexity 6, 1996, gave elementary proofs of the bound).

**The proof.** Let the step be `w ∈ V ^ e`, and `M = V + ⟨T⟩` in `R[T]`. Then `M ^ (D + 1) ≤ V ^ (D + 1) + T M ^ D`; the map
`T ↦ w` takes `M ^ (D + e)` onto `(V + ⟨w⟩) ^ (D + e)`, and its kernel holds `(T - w) M ^ D`.
-/
namespace NistP.LowerBound

open Module Submodule

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- The dimension of the span of all products of `D` members of `V`. -/
noncomputable def growth (V : Submodule K R) (D : ℕ) : ℕ := finrank K (V ^ D : Submodule K R)

theorem finite_pow {V : Submodule K R} (h : V.FG) (D : ℕ) : Module.Finite K (V ^ D : Submodule K R) :=
  Module.Finite.iff_fg.2 (h.pow D)

theorem pow_le_pow_of_one_mem {V : Submodule K R} (h1 : (1 : R) ∈ V) {D E : ℕ} (h : D ≤ E) :
    V ^ D ≤ V ^ E := pow_le_pow_right' (Submodule.one_le.2 h1) h

theorem growth_mono {V W : Submodule K R} (hW : W.FG) (h : V ≤ W) (D : ℕ) :
    growth V D ≤ growth W D :=
  have := finite_pow hW D
  Submodule.finrank_mono (pow_le_pow_left' h D)

theorem growth_mono_right {V : Submodule K R} (hV : V.FG) (h1 : (1 : R) ∈ V) {D E : ℕ} (h : D ≤ E) :
    growth V D ≤ growth V E :=
  have := finite_pow hV E
  Submodule.finrank_mono (pow_le_pow_of_one_mem h1 h)

theorem sup_pow_succ_le (a t : Submodule K R) (n : ℕ) :
    (a ⊔ t) ^ (n + 1) ≤ a ^ (n + 1) ⊔ t * (a ⊔ t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a ⊔ t) (n + 1), Submodule.mul_sup]
    refine sup_le ((mul_le_mul' ih le_rfl).trans ?_) (le_sup_of_le_right (mul_comm _ _).le)
    rw [Submodule.sup_mul, ← pow_succ, mul_assoc, pow_succ (a ⊔ t) n]
    exact sup_le_sup_left (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_sup_left)) _

theorem span_mul_le_map (y : R) (B : Submodule K R) :
    Submodule.span K {y} * B ≤ B.map (LinearMap.mulLeft K y) :=
  Submodule.mul_le.2 fun m hm b hb => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    exact ⟨c • b, B.smul_mem c hb, by simp⟩

theorem finrank_map_add_le {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (f : E →ₗ[K] F) {P N : Submodule K E} [Module.Finite K P] (hP : N ≤ P)
    (hN : N ≤ LinearMap.ker f) : finrank K (P.map f) + finrank K N ≤ finrank K P := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict] at e
  have le : N.comap P.subtype ≤ LinearMap.ker (f.domRestrict P) := fun v hv => hN hv
  have := Submodule.finrank_mono le
  rw [(Submodule.comapSubtypeEquivOfLe hP).finrank_eq] at this
  omega

/-- A new value that is a sum of products of `e` known values multiplies the dimensions by at most `e`. -/
theorem growth_step {V : Submodule K R} (hV : V.FG) (h1 : (1 : R) ∈ V) {e : ℕ} (he : 1 ≤ e) {w : R}
    (hw : w ∈ V ^ e) (D : ℕ) : growth (V ⊔ Submodule.span K {w}) D ≤ e * growth V D := by
  let ι : R →ₐ[K] Polynomial R := Polynomial.CAlgHom
  let a := V.map ι.toLinearMap
  let M := a ⊔ Submodule.span K {(Polynomial.X : Polynomial R)}
  have ha : a.FG := hV.map _
  have hM : M.FG := ha.sup (Submodule.fg_span_singleton _)
  have hM1 : (1 : Polynomial R) ∈ M := Submodule.mem_sup_left ⟨1, h1, by simp⟩
  have ga : ∀ n, growth a n ≤ growth V n := fun n => by
    have := finite_pow hV n
    rw [growth, ← Submodule.map_pow]
    exact Submodule.finrank_map_le _ _
  have one : ∀ n, growth M (n + 1) ≤ growth V (n + 1) + growth M n := fun n => by
    have := finite_pow ha (n + 1)
    have := finite_pow hM n
    have le : M ^ (n + 1) ≤ a ^ (n + 1) ⊔ (M ^ n).map (LinearMap.mulLeft K Polynomial.X) :=
      (sup_pow_succ_le _ _ n).trans (sup_le_sup_left (span_mul_le_map _ _) _)
    exact ((Submodule.finrank_mono le).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans
      (add_le_add (ga _) (Submodule.finrank_map_le _ _))
  have many : ∀ n j, growth M (n + j) ≤ j * growth V (n + j) + growth M n := fun n j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := one (n + j)
      have h₂ := Nat.mul_le_mul_left j (growth_mono_right hV h1 (Nat.le_succ (n + j)))
      rw [← add_assoc, Nat.succ_mul]
      simp only [Nat.succ_eq_add_one] at h₂
      omega
  let ev : Polynomial R →ₐ[K] R := (Polynomial.aeval w).restrictScalars K
  have hev : M.map ev.toLinearMap = V ⊔ Submodule.span K {w} := by
    rw [Submodule.map_sup, Submodule.map_span, ← Submodule.map_comp]
    congr 1
    · convert Submodule.map_id V
      ext r; simp [ev, ι]
    · simp [ev]
  have hmap : ∀ n, (M ^ n).map ev.toLinearMap = (V ⊔ Submodule.span K {w}) ^ n := fun n => by
    rw [Submodule.map_pow, hev]
  rcases Nat.lt_or_ge D e with h | h
  · have := finite_pow hM D
    have h₁ : growth (V ⊔ Submodule.span K {w}) D ≤ growth M D := by
      rw [growth, ← hmap]; exact Submodule.finrank_map_le _ _
    have h₂ := many 0 D
    have h₃ : growth M 0 ≤ growth V D :=
      (show growth M 0 ≤ growth V 0 from (show growth M 0 = growth a 0 by rw [growth, growth, pow_zero M, pow_zero a]) ▸ ga 0).trans
        (growth_mono_right hV h1 (Nat.zero_le D))
    have h₄ := Nat.mul_le_mul_right (growth V D) (Nat.succ_le_of_lt h)
    rw [zero_add] at h₂
    rw [Nat.succ_mul] at h₄
    omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := finite_pow hM (n + e)
    have hq : Polynomial.X - Polynomial.C w ∈ M ^ e := by
      have le : a ^ e ≤ M ^ e := pow_le_pow_left' (show a ≤ M from le_sup_left) e
      refine sub_mem (pow_le_pow_of_one_mem hM1 he ?_) (le ?_)
      · rw [pow_one]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · rw [← Submodule.map_pow]; exact ⟨w, hw, rfl⟩
    have inj : Function.Injective (LinearMap.mulLeft K (Polynomial.X - Polynomial.C w)) :=
      (Polynomial.monic_X_sub_C w).isRegular.left
    have key := finrank_map_add_le ev.toLinearMap (P := M ^ (n + e))
      (N := (M ^ n).map (LinearMap.mulLeft K (Polynomial.X - Polynomial.C w)))
      (by
        rintro _ ⟨p, hp, rfl⟩
        rw [add_comm, pow_add]
        exact Submodule.mul_mem_mul hq hp)
      (by rintro _ ⟨p, -, rfl⟩; simp [ev])
    rw [hmap, ← (Submodule.equivMapOfInjective _ inj _).finrank_eq] at key
    have := many n e
    unfold growth at *
    omega

theorem ReachSum.fg {V₀ V : Submodule K R} {k : ℕ} (h : ReachSum V₀ k V) (h₀ : V₀.FG) : V.FG := by
  induction h with
  | base => exact h₀
  | step _ _ ih => exact ih.sup (Submodule.fg_span_singleton _)

/-- STATUS: After `k` steps, each a sum of products, from a space `V₀` of finite dimension that holds 1, the products of
`D` known values span at most `2 ^ k` times as many dimensions as those of `D` values of `V₀`, for every `D`. -/
theorem ReachSum.growth_le {V₀ V : Submodule K R} {k : ℕ} (h : ReachSum V₀ k V) (h₀ : V₀.FG)
    (h1 : (1 : R) ∈ V₀) (D : ℕ) : growth V D ≤ 2 ^ k * growth V₀ D := by
  induction h with
  | base => simp
  | step h hw ih =>
    refine (growth_step (h.fg h₀) (h.base_le h1) (e := 2) (by omega) (by rwa [pow_two]) D).trans ?_
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left 2 ih

/-- Independent members of `V ^ D` bound its dimension from below. -/
theorem card_le_growth {V : Submodule K R} (hV : V.FG) {D : ℕ} {ι : Type*} [Fintype ι] {f : ι → R}
    (hf : LinearIndependent K f) (hm : ∀ i, f i ∈ V ^ D) : Fintype.card ι ≤ growth V D := by
  have := finite_pow hV D
  have : LinearIndependent K fun i => (⟨f i, hm i⟩ : (V ^ D : Submodule K R)) :=
    LinearIndependent.of_comp (V ^ D).subtype hf
  exact this.fintype_card_le_finrank

/-- A spanning family bounds it from above. -/
theorem growth_le_card {V : Submodule K R} {D : ℕ} {ι : Type*} [Fintype ι] (f : ι → R)
    (h : V ^ D ≤ Submodule.span K (Set.range f)) : growth V D ≤ Fintype.card ι :=
  have : Module.Finite K (Submodule.span K (Set.range f)) :=
    Module.Finite.span_of_finite K (Set.finite_range f)
  (Submodule.finrank_mono h).trans (finrank_range_le_card f)

end NistP.LowerBound
