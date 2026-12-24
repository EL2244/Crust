import Common.Regularity.Proof.MeanIdeal

/-! # Sums of products of envelopes over an ideal

The coefficients fall into m blocks of |J| places. The product of the blocks' factors is at most the mean of their m-th
powers, and each block determines the element. For one root, each pair of coefficients 128 apart has a large member. -/

noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
attribute [local irreducible] ideal

namespace Slots

/-- A product of m numbers is at most the mean of their m-th powers. -/
theorem prod_le_mean_pow {m : ℕ} (hm : 0 < m) (B : Fin m → ℝ) (hB : ∀ b, 0 ≤ B b) :
    ∏ b, B b ≤ (m : ℝ)⁻¹ * ∑ b, B b ^ m := by
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin m => (m : ℝ)⁻¹) (fun b => B b ^ m)
    (fun _ _ => by positivity) (by simp [hm.ne']) fun b _ => pow_nonneg (hB b) m
  simp only [Real.pow_rpow_inv_natCast (hB _) hm.ne'] at h
  rwa [mul_sum]

/-- Leaving out factors in [0, 1] raises a product. -/
theorem prod_le_of_inj {ι κ : Type} [Fintype ι] [Fintype κ] {g : κ → ι} (hg : Function.Injective g) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : ∏ i, f i ≤ ∏ k, f (g k) := by
  rw [← prod_image (s := univ) (f := f) hg.injOn]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun i _ => (hf i).1) fun i _ _ => (hf i).2

/-- If s values determine each member of S, a sum of products over S is at most the sum over all choices of values. -/
theorem sum_le_pow {X F : Type} [Fintype F] {s : ℕ} (S : Finset X) {g : X → Fin s → F} (hg : Set.InjOn g S)
    {φ : F → ℝ} (hφ : ∀ z, 0 ≤ φ z) : ∑ x ∈ S, ∏ t, φ (g x t) ≤ (∑ z, φ z) ^ s := by
  rw [Fintype.sum_pow, ← sum_image (f := fun u : Fin s → F => ∏ t, φ (u t)) hg]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => prod_nonneg fun t _ => hφ _

/-- Place t of block b. -/
def place {m s : ℕ} (h : m * s ≤ 256) (p : Fin m × Fin s) : Fin 256 := Fin.castLE h (finProdFinEquiv p)

theorem place_val {m s : ℕ} (h : m * s ≤ 256) (b : Fin m) (t : Fin s) : (place h (b, t) : ℕ) = t + s * b := rfl

theorem place_injective {m s : ℕ} (h : m * s ≤ 256) : Function.Injective (place h) :=
  (Fin.castLE_injective h).comp finProdFinEquiv.injective

theorem block_injOn {J : Finset (Fin 256)} {m : ℕ} (h : m * #J ≤ 256) (b : Fin m) :
    Set.InjOn (fun (x : Fin 256 → Fq) (t : Fin #J) => x (place h (b, t))) (ideal J) := by
  intro x hx y hy hxy
  have hb : #J * b + #J ≤ 256 := by
    have : #J * (b + 1) ≤ #J * m := Nat.mul_le_mul_left _ b.isLt
    rw [Nat.mul_comm] at h
    rw [Nat.mul_succ] at this
    omega
  refine sub_eq_zero.1 (determined J _ hb _ (sub_mem (mem_coe.1 hx) (mem_coe.1 hy)) fun e h0 h1 => ?_)
  have he : e = place h (b, ⟨e - #J * b, by omega⟩) := Fin.ext (by rw [place_val]; simp only; omega)
  rw [he, Pi.sub_apply, sub_eq_zero]
  exact congrFun hxy _

/-- If a is not zero and a^2 + b^2 = 0, one of the two has size at least 2,047, since 2 x 2,046^2 is below q. -/
theorem large_of_sq {a b : Fq} (ha : a ≠ 0) (h : a ^ 2 + b ^ 2 = 0) :
    2047 ≤ a.valMinAbs.natAbs ∨ 2047 ≤ b.valMinAbs.natAbs := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have h0 : a.valMinAbs ≠ 0 := fun e => ha ((ZMod.valMinAbs_eq_zero a).1 e)
  have h1 : ((a.valMinAbs ^ 2 + b.valMinAbs ^ 2 : ℤ) : Fq) = 0 := by
    push_cast
    exact h
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 h1
  generalize a.valMinAbs = u at *
  generalize b.valMinAbs = w at *
  have hu : u ^ 2 ≤ 2046 ^ 2 := sq_le_sq' (by omega) (by omega)
  have hw : w ^ 2 ≤ 2046 ^ 2 := sq_le_sq' (by omega) (by omega)
  have hp : 0 < u ^ 2 + w ^ 2 := by positivity
  have := Int.le_of_dvd hp h2
  simp only [q, Nat.cast_ofNat] at this
  omega

/-- The two places e and e + 128. -/
def twin (p : Fin 128 × Fin 2) : Fin 256 := ⟨p.1 + 128 * p.2, by omega⟩

theorem twin_injective : Function.Injective twin := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : (a : ℕ) + 128 * b = c + 128 * d := congrArg Fin.val h
  exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

theorem prod_le_one_slot {psi : Fq → ℝ} {δ : ℝ} {i : Fin 256} (hs : Shape psi)
    (hδ : ∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psi x ≤ δ) {x : Fin 256 → Fq} (hx : x ∈ ideal {i}) (h0 : x ≠ 0) :
    ∏ e, psi (x e) ≤ δ ^ 128 := by
  have hne : ∀ e, x e ≠ 0 := fun e he => h0 (determined {i} e (by rw [card_singleton]; omega) x hx fun e' h1 h2 => by
    rw [card_singleton] at h2
    rwa [show e' = e from Fin.ext (by omega)])
  refine (prod_le_of_inj twin_injective fun e => hs.2 (x e)).trans ?_
  rw [Fintype.prod_prod_type]
  refine (prod_le_prod₀ (g := fun _ => δ) (fun e _ => prod_nonneg fun _ _ => (hs.2 _).1) fun e _ => ?_).trans_eq
    (by rw [prod_const, card_univ, Fintype.card_fin])
  rw [Fin.prod_univ_two]
  rcases large_of_sq (hne _) (pair_sq hx (twin (e, 0)) (twin (e, 1)) rfl) with h | h
  · exact (mul_le_of_le_one_right (hs.2 _).1 (hs.2 _).2).trans (hδ _ h)
  · exact (mul_le_of_le_one_left (hs.2 _).1 (hs.2 _).2).trans (hδ _ h)

theorem prod_zero {psi : Fq → ℝ} (hs : Shape psi) {ι : Type} [Fintype ι] : ∏ e : ι, psi ((0 : ι → Fq) e) = 1 :=
  prod_eq_one fun _ _ => hs.1

end Slots
open Slots

theorem blocks : Blocks := by
  intro psi J m hs hm h
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  calc total psi J ≤ ∑ x ∈ ideal J, (m : ℝ)⁻¹ * ∑ b : Fin m, ∏ t : Fin #J, psi (x (place h (b, t))) ^ m := by
        refine sum_le_sum fun x _ => (prod_le_of_inj (place_injective h) fun e => hs.2 (x e)).trans ?_
        rw [Fintype.prod_prod_type]
        simp only [prod_pow]
        exact prod_le_mean_pow hm _ fun b => prod_nonneg fun _ _ => (hs.2 _).1
    _ = (m : ℝ)⁻¹ * ∑ b : Fin m, ∑ x ∈ ideal J, ∏ t : Fin #J, psi (x (place h (b, t))) ^ m := by
        rw [← mul_sum, sum_comm]
    _ ≤ (m : ℝ)⁻¹ * ∑ _b : Fin m, power psi m ^ #J := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (by positivity)
        exact sum_le_pow _ (block_injOn h b) (φ := fun z => psi z ^ m) fun z => pow_nonneg (hs.2 z).1 m
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm']

theorem oneSlot : OneSlot := by
  intro psi δ i hs hδ
  rw [total, ← add_sum_erase _ _ (Slots.zero_mem {i}), prod_zero hs]
  refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ fun x hx =>
    prod_le_one_slot hs hδ (mem_of_mem_erase hx) (ne_of_mem_erase hx)).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_erase_le.trans_eq ?_)) (Even.pow_nonneg (by decide) δ)
  rw [idealCard, card_singleton, pow_one]

end Common.Regularity
