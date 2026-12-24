import LowerBounds.Generic.Statement
/-! # Secrecy of the dealer's sharing: any `T - 1` shares are uniform

The shares of the parties in `C`, with `#C = T - 1`, are an affine image of the dealer's `T - 1` random coefficients. The
polynomial `Σ_d c_d X^(d+1)` of degree at most `T - 1` that vanishes at `0` and at the `T - 1` distinct points of `C` is
zero, so the image is a bijection, and the shares are uniform whatever the key. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common Polynomial
open scoped BigOperators

variable {S : Signer} {K : Type} (ρ : Params S K) {n P : ℕ}

/-- The shares of the parties in `C`, and zero elsewhere. -/
def restrictC (C : Finset (Fin ρ.N)) (sh : Fin ρ.N → Fin n → ZMod P) : Fin ρ.N → Fin n → ZMod P :=
  fun j => if j ∈ C then sh j else 0

theorem map_unif_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y) fun x hx => by rw [if_neg]; intro h; exact hx (by rw [h]; simp)]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem map_unif_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  ext a
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  have : ∀ x : α, (∑ y : β, if a = (x, y).1 then ((Fintype.card α * Fintype.card β : ℕ) : ENNReal)⁻¹ else 0) =
      if a = x then (Fintype.card β : ENNReal) * ((Fintype.card α * Fintype.card β : ℕ) : ENNReal)⁻¹ else 0 := by
    intro x; split_ifs <;> simp_all
  simp only [this, sum_ite_eq, mem_univ, if_true]
  rw [Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, mul_comm (Fintype.card β : ENNReal),
    mul_assoc, ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), mul_one]

/-- The share of party `i` from the key `dk` and the coefficients `c`. -/
def shareOf (dk : Fin n → ZMod P) (c : Fin (ρ.T - 1) → Fin n → ZMod P) (i : Fin ρ.N) : Fin n → ZMod P :=
  fun l => dk l + ∑ j : Fin (ρ.T - 1), c j l * ((i.val + 1 : ℕ) : ZMod P) ^ (j.val + 1)

theorem deal_eq [NeZero P] (dk : Fin n → ZMod P) : deal ρ n P dk = (PMF.uniformOfFintype _).map (shareOf ρ dk) := by
  show (PMF.uniformOfFintype _).bind (fun c => PMF.pure (shareOf ρ dk c)) = _
  exact PMF.bind_pure_comp _ _

/-- The shares of the parties in `C`, as a function on `C`. -/
def Φ (C : Finset (Fin ρ.N)) (dk : Fin n → ZMod P) (c : Fin (ρ.T - 1) → Fin n → ZMod P) : {j // j ∈ C} → Fin n → ZMod P :=
  fun j => shareOf ρ dk c j.1

theorem pt_injective (hN : ρ.N < P) : Function.Injective fun j : Fin ρ.N => ((j.val + 1 : ℕ) : ZMod P) := by
  intro i j h
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext (by omega)

theorem pt_ne_zero (hN : ρ.N < P) (j : Fin ρ.N) : ((j.val + 1 : ℕ) : ZMod P) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem Φ_injective [Fact P.Prime] (C : Finset (Fin ρ.N)) (hC : C.card + 1 = ρ.T) (hN : ρ.N < P) (dk : Fin n → ZMod P) :
    Function.Injective (Φ ρ C dk) := by
  intro c c' h
  funext d l
  let p : (ZMod P)[X] := ∑ d : Fin (ρ.T - 1), Polynomial.C (c d l - c' d l) * X ^ (d.val + 1)
  let A : Finset (ZMod P) := insert 0 (C.image fun j : Fin ρ.N => ((j.val + 1 : ℕ) : ZMod P))
  have hS : A.card = ρ.T := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (pt_injective ρ hN), hC]
    simp only [mem_image, not_exists, not_and]
    exact fun j _ h => pt_ne_zero ρ hN j h
  have hdeg : p.natDegree < A.card := by
    rw [hS]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_) (by omega : ρ.T - 1 < ρ.T)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have heval : ∀ x ∈ A, p.eval x = 0 := by
    intro x hx
    simp only [A, mem_insert, mem_image] at hx
    rcases hx with rfl | ⟨j, hj, rfl⟩
    · simp [p, Polynomial.eval_finsetSum]
    · have := congrFun (congrFun h ⟨j, hj⟩) l
      simp only [Φ, shareOf, add_right_inj] at this
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p A heval hdeg
  have hc := congrArg (fun q => Polynomial.coeff q (d.val + 1)) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun b _ hb => if_neg fun e => hb (Fin.ext (by omega))) (by simp), if_pos rfl] at hc
  exact sub_eq_zero.1 hc

/-- A function on `C`, extended by zero. -/
def extendC (C : Finset (Fin ρ.N)) (g : {j // j ∈ C} → Fin n → ZMod P) : Fin ρ.N → Fin n → ZMod P :=
  fun j => if h : j ∈ C then g ⟨j, h⟩ else 0

theorem Φ_bijective [Fact P.Prime] (C : Finset (Fin ρ.N)) (hC : C.card + 1 = ρ.T) (hN : ρ.N < P) (dk : Fin n → ZMod P) :
    Function.Bijective (Φ ρ C dk) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨Φ_injective ρ C hC hN dk, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  congr 1
  omega

/-- **Shamir's secrecy.** The shares of `T - 1` parties are uniform, whatever the key. -/
theorem deal_restrict [Fact P.Prime] (C : Finset (Fin ρ.N)) (hC : C.card + 1 = ρ.T) (hN : ρ.N < P) (dk : Fin n → ZMod P) :
    (deal ρ n P dk).map (restrictC ρ C) = (PMF.uniformOfFintype (Fin ρ.N → Fin n → ZMod P)).map (restrictC ρ C) := by
  have e1 : restrictC ρ C ∘ shareOf ρ dk = extendC ρ C ∘ Φ ρ C dk := by
    funext c j; simp only [Function.comp, restrictC, extendC, Φ]; split_ifs <;> rfl
  have e2 : restrictC ρ C = extendC ρ C ∘ (Prod.fst ∘ Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => Fin n → ZMod P)) := by
    funext sh j; simp only [Function.comp, restrictC, extendC]; split_ifs <;> rfl
  have hΦ : (PMF.uniformOfFintype (Fin (ρ.T - 1) → Fin n → ZMod P)).map (Φ ρ C dk) = PMF.uniformOfFintype _ :=
    map_unif_equiv (Equiv.ofBijective _ (Φ_bijective ρ C hC hN dk))
  rw [deal_eq, PMF.map_comp, e1, ← PMF.map_comp, hΦ, e2, ← PMF.map_comp, ← PMF.map_comp, map_unif_equiv, map_unif_fst]

end LowerBounds.Generic
