import GyreHelped.Proof.Layer.Fill
import Common.Tools.RingSlots
/-! # Shamir shares of the key

The holders' points are distinct and nonzero. So `T` shares of a polynomial of degree `T - 1` give its constant term by the
Lagrange weights, and at most `T - 1` shares are uniform, whatever the constant term. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common Polynomial
open scoped ENNReal
variable {N k : ℕ}

/-! ## Points -/

theorem point_val (hN : N < q) (j : Fin N) : (point j).val = j.val + 1 :=
  ZMod.val_cast_of_lt (by have := j.2; omega)
theorem point_injective (hN : N < q) : Injective (point : Fin N → Fq) := fun i j h => by
  have := congrArg ZMod.val h
  rw [point_val hN, point_val hN] at this
  exact Fin.ext (by omega)
theorem point_ne_zero (hN : N < q) (j : Fin N) : point j ≠ 0 := fun h => by
  have := point_val hN j
  rw [h, ZMod.val_zero] at this
  omega

/-! ## Lagrange weights -/

/-- Interpolation at zero. -/
theorem sum_weight_eval (hN : N < q) (S : Finset (Fin N)) {P : Fq[X]} (h : P.natDegree < #S) :
    ∑ j ∈ S, weight S j * P.eval (point j) = P.eval 0 := by
  have hinj : Set.InjOn point (S : Set (Fin N)) := (point_injective hN).injOn
  have hP : P = Lagrange.interpolate S point fun a => P.eval (point a) :=
    Lagrange.eq_interpolate hinj (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h))
  conv_rhs => rw [hP]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_mul, eval_C, mul_comm, Lagrange.basis, eval_prod, weight]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hne : point i - point a ≠ 0 := sub_ne_zero.2 fun h => (ne_of_mem_erase hi) (point_injective hN h)
  have hne' : point a - point i ≠ 0 := fun h => hne (by linear_combination -h)
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  field_simp
  ring
theorem sum_weight_pow (hN : N < q) (S : Finset (Fin N)) {e : ℕ} (h : e < #S) :
    ∑ j ∈ S, weight S j * point j ^ e = 0 ^ e := by
  simpa using sum_weight_eval hN S (P := X ^ e) (by simpa using h)

variable {M : Type} [AddCommGroup M] [Module Fq M]
/-- **Lagrange.** The weighted shares of `k + 1` holders sum to the secret. -/
theorem lagrange (hN : N < q) {S : Finset (Fin N)} (hS : #S = k + 1) (secret : M) (coef : Fin k → M) :
    ∑ j ∈ S, weight S j • shamir secret coef j = secret := by
  have h0 : ∑ j ∈ S, weight S j = 1 := by simpa using sum_weight_pow hN S (e := 0) (by omega)
  simp only [shamir, smul_add, sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_smul, h0, one_smul, sum_comm, add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul, sum_weight_pow hN S (by have := i.2; omega), zero_pow (by omega), zero_smul]
/-- The honest signers' weighted shares sum to the secret less the corrupt signers' weighted shares. -/
theorem lagrange_honest (hN : N < q) {S : Finset (Fin N)} (hS : #S = k + 1) (C : Finset (Fin N)) (secret : M)
    (coef : Fin k → M) : ∑ j ∈ S \ C, weight S j • shamir secret coef j =
      secret - ∑ j ∈ S ∩ C, weight S j • shamir secret coef j := by
  rw [eq_sub_iff_add_eq', sum_inter_add_sum_sdiff, lagrange hN hS]
/-- Shares of a vector are vectors of shares. -/
theorem shamir_apply {ι : Type} (secret : ι → M) (coef : Fin k → ι → M) (j : Fin N) (a : ι) :
    shamir secret coef j a = shamir (secret a) (fun i => coef i a) j := by
  simp [shamir, Finset.sum_apply]
/-- The same as `lagrange_honest`, at one coordinate of a vector. -/
theorem lagrange_honest_apply {ι : Type} (hN : N < q) {S : Finset (Fin N)} (hS : #S = k + 1) (C : Finset (Fin N))
    (secret : ι → M) (coef : Fin k → ι → M) (a : ι) : ∑ j ∈ S \ C, weight S j • shamir secret coef j a =
      secret a - ∑ j ∈ S ∩ C, weight S j • shamir secret coef j a := by
  simp only [shamir_apply]; exact lagrange_honest hN hS C _ _

/-! ## Few shares are uniform -/

/-- The shares of the secret zero, at the holders of `C`, as an additive map of the coefficients. -/
def sharesAt (M : Type) [AddCommGroup M] [Module Fq M] (k : ℕ) (C : Finset (Fin N)) : (Fin k → M) →+ (C → M) :=
  .mk' (fun coef j => ∑ i : Fin k, point j.1 ^ (i.val + 1) • coef i) fun c c' => by
    funext j; simp only [Pi.add_apply, smul_add, sum_add_distrib]
theorem sharesAt_surjective (hN : N < q) {C : Finset (Fin N)} (hC : #C ≤ k) : Surjective (sharesAt M k C) := fun y => by
  have hinj : Set.InjOn point (C : Set (Fin N)) := (point_injective hN).injOn
  let B (a : C) : Fq[X] := Lagrange.basis C point a.1
  have hB (a j : C) : ∑ i : Fin k, point j.1 ^ (i.val + 1) * ((point a.1)⁻¹ * (B a).coeff i) = if a = j then 1 else 0 := by
    have hd : (B a).natDegree < k := by
      have := card_pos.2 ⟨a.1, a.2⟩
      rw [Lagrange.natDegree_basis hinj a.2]; omega
    have e : ∑ i : Fin k, point j.1 ^ (i.val + 1) * ((point a.1)⁻¹ * (B a).coeff i) =
        point j.1 * (point a.1)⁻¹ * (B a).eval (point j.1) := by
      rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range (fun i => (B a).coeff i * point j.1 ^ i), mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    split_ifs with h
    · subst h; rw [Lagrange.eval_basis_self hinj a.2, mul_inv_cancel₀ (point_ne_zero hN _), mul_one]
    · rw [Lagrange.eval_basis_of_ne (fun e => h (Subtype.ext e)) j.2, mul_zero]
  refine ⟨fun i => ∑ a : C, ((point a.1)⁻¹ * (B a).coeff i) • y a, funext fun j => ?_⟩
  show ∑ i : Fin k, point j.1 ^ (i.val + 1) • ∑ a : C, ((point a.1)⁻¹ * (B a).coeff i) • y a = y j
  simp only [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul, hB, ite_smul, one_smul, zero_smul]
  simp
/-- **Few shares are uniform.** The shares of at most `k` holders are uniform, whatever the secret. -/
theorem shares_uniform [Fintype M] (hN : N < q) {C : Finset (Fin N)} (hC : #C ≤ k) (secret : M) :
    (unif (Fin k → M)).map (fun coef (j : C) => shamir secret coef j.1) = unif (C → M) := by
  rw [← unif_map_add (α := C → M) fun _ => secret, ← map_unif_onto _ (sharesAt_surjective (M := M) hN hC), PMF.map_comp]
  rfl

/-! ## The shares of the game -/

variable (L : LockField)
/-- The holders' shares of the key, from the secrets and the coefficients that the game draws. -/
def keyShares (s₁ : Vec 5 Fq) (σ : Fin N → Fin 256 → L.F) (c1 : Fin k → Vec 5 Fq) (cσ : Fin N → Fin k → Fin 256 → L.F) :
    Fin N → KeyShare L N := fun j => (shamir s₁ c1 j, fun i => shamir (σ i) (cσ i) j)
/-- The coefficients of the game, as coefficients of one polynomial over key shares. -/
def coefEquiv (N k : ℕ) : (Fin k → Vec 5 Fq) × (Fin N → Fin k → Fin 256 → L.F) ≃ (Fin k → KeyShare L N) where
  toFun c a := (c.1 a, fun i => c.2 i a)
  invFun c := (fun a => (c a).1, fun i a => (c a).2 i)
  left_inv _ := rfl
  right_inv _ := rfl
theorem keyShares_eq (s₁ : Vec 5 Fq) (σ : Fin N → Fin 256 → L.F) (c1 : Fin k → Vec 5 Fq)
    (cσ : Fin N → Fin k → Fin 256 → L.F) (j : Fin N) :
    keyShares L s₁ σ c1 cσ j = shamir ((s₁, σ) : KeyShare L N) (coefEquiv L N k (c1, cσ)) j := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [keyShares, shamir, coefEquiv, Prod.fst_sum]
  · simp [keyShares, shamir, coefEquiv, Prod.snd_sum, Finset.sum_apply]
/-- **The corrupt holders' shares of the key are uniform**, whatever `s₁` and the `σᵢ`. -/
theorem keyShares_uniform (hN : N < q) {C : Finset (Fin N)} (hC : #C ≤ k) (s₁ : Vec 5 Fq) (σ : Fin N → Fin 256 → L.F) :
    ((unif (Fin k → Vec 5 Fq)).bind fun c1 => (unif (Fin N → Fin k → Fin 256 → L.F)).map fun cσ (j : C) =>
      ((shamir s₁ c1 j.1, fun i => shamir (σ i) (cσ i) j.1) : KeyShare L N)) = unif (C → KeyShare L N) := by
  rw [← shares_uniform hN hC ((s₁, σ) : KeyShare L N), ← unif_map_equiv (coefEquiv L N k), unif_prod, PMF.map_bind,
    PMF.map_bind]
  congr 1
  funext c1
  simp only [PMF.map_comp]
  congr 1
  funext cσ j
  exact keyShares_eq L s₁ σ c1 cσ j.1
/-- A test that reads only the corrupt holders' shares has the same mean under the game's shares as under uniform ones. -/
theorem mean_keyShares (hN : N < q) {C : Finset (Fin N)} (hC : #C ≤ k) (s₁ : Vec 5 Fq) (σ : Fin N → Fin 256 → L.F)
    (f : (Fin N → KeyShare L N) → ℝ≥0∞) (hf : ∀ key key', (∀ j ∈ C, key j = key' j) → f key = f key') :
    mean (unif (Fin k → Vec 5 Fq)) (fun c1 => mean (unif (Fin N → Fin k → Fin 256 → L.F)) fun cσ =>
      f fun j => (shamir s₁ c1 j, fun i => shamir (σ i) (cσ i) j)) = mean (unif (Fin N → KeyShare L N)) f := by
  let ext (y : C → KeyShare L N) : Fin N → KeyShare L N := fun j => if h : j ∈ C then y ⟨j, h⟩ else 0
  have he (key : Fin N → KeyShare L N) : f key = f (ext fun j => key j.1) := hf _ _ fun j hj => by simp [ext, hj]
  let res : (Fin N → KeyShare L N) →+ (C → KeyShare L N) := .mk' (fun key j => key j.1) fun _ _ => rfl
  have onto : Surjective res := fun y => ⟨ext y, funext fun j => by simp [res, ext]⟩
  calc _ = mean (unif (C → KeyShare L N)) fun y => f (ext y) := by
        rw [← keyShares_uniform L hN hC s₁ σ, mean_bind]
        simp only [mean_map]
        exact congrArg _ (funext fun c1 => congrArg _ (funext fun cσ => he _))
    _ = _ := by
        rw [← map_unif_onto res onto, mean_map]
        exact congrArg _ (funext fun key => (he key).symm)

end GyreHelped.Layer
