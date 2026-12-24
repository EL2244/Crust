import MoulinMajority.Proof.AllKeys.ClashPickPair
open Moulin
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Shared.Games Common Moulin.Proof
open scoped ENNReal

def rhoNum (ω : Omega) : ℕ := ∑ j : Fin 10, (ω (Fin.castLE (by decide) j)).val * Moulin.P ^ j.val
def digitsOf (ω : Omega) : Fin 10 → Fin Moulin.P := fun j => ⟨(ω (Fin.castLE (by decide) j)).val, ZMod.val_lt _⟩

theorem rhoNum_eq (ω : Omega) : rhoNum ω = finFunctionFinEquiv (digitsOf ω) := by
  rw [finFunctionFinEquiv_apply]; rfl
theorem rhoNum_lt (ω : Omega) : rhoNum ω < Moulin.P ^ 10 := by rw [rhoNum_eq]; exact Fin.isLt _

theorem digit_mod (N i : ℕ) (hi : i < 32) : N % 256 ^ 32 / 256 ^ i % 256 = N / 256 ^ i % 256 := by
  have e : 256 ^ 32 = 256 ^ i * 256 ^ (32 - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 256 (by omega)

theorem rhoOf_eq (ω : Omega) : rhoOf ω = finFunctionFinEquiv.symm ⟨rhoNum ω % 256 ^ 32, Nat.mod_lt _ (by positivity)⟩ := by
  funext i
  apply Fin.ext
  rw [finFunctionFinEquiv_symm_apply_val, digit_mod _ _ i.2]
  rfl

theorem num_of_rho {ω : Omega} {r : Shared.Gauss.Key} (h : rhoOf ω = r) : rhoNum ω % 256 ^ 32 = (finFunctionFinEquiv r : ℕ) := by
  rw [rhoOf_eq] at h
  rw [← h, Equiv.apply_symm_apply]
theorem digits_inj {ω ω' : Omega} (h : rhoNum ω = rhoNum ω') (j : Fin 12) (hj : j.val < 10) : ω j = ω' j := by
  rw [rhoNum_eq, rhoNum_eq] at h
  have d := congrFun (finFunctionFinEquiv.injective (Fin.ext h)) ⟨j.val, hj⟩
  have e : Fin.castLE (by decide : 10 ≤ 12) ⟨j.val, hj⟩ = j := Fin.ext rfl
  have v : (ω (Fin.castLE (by decide : 10 ≤ 12) ⟨j.val, hj⟩)).val = (ω' (Fin.castLE (by decide : 10 ≤ 12) ⟨j.val, hj⟩)).val :=
    congrArg Fin.val d
  rw [e] at v
  exact ZMod.val_injective _ v

theorem card_num (c : ℕ) : Fintype.card {ω : Omega // rhoNum ω % 256 ^ 32 = c} ≤ (Moulin.P ^ 10 / 256 ^ 32 + 1) * (Moulin.P * Moulin.P) := by
  let f : {ω : Omega // rhoNum ω % 256 ^ 32 = c} → Fin (Moulin.P ^ 10 / 256 ^ 32 + 1) × ZMod Moulin.P × ZMod Moulin.P := fun ω =>
    (⟨rhoNum ω.1 / 256 ^ 32, Nat.lt_succ_of_le (Nat.div_le_div_right (rhoNum_lt ω.1).le)⟩, ω.1 10, ω.1 11)
  have inj : Function.Injective f := by
    rintro ⟨ω, hω⟩ ⟨ω', hω'⟩ e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨q, a, b⟩ := e
    have n : rhoNum ω = rhoNum ω' := by rw [← Nat.div_add_mod (rhoNum ω) (256 ^ 32), ← Nat.div_add_mod (rhoNum ω') (256 ^ 32), q, hω, hω']
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j.val < 10
    · exact digits_inj n j hj
    · have : j = 10 ∨ j = 11 := by omega
      rcases this with rfl | rfl
      exacts [a, b]
  have := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_prod, Fintype.card_fin, ZMod.card] using this
theorem count_le : (Moulin.P ^ 10 / 256 ^ 32 + 1) * (Moulin.P * Moulin.P) * 2 ^ 251 ≤ Moulin.P ^ 12 := by
  have a : 2 ^ 256 ≤ Moulin.P ^ 10 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ^ 26 ≤ Moulin.P by norm_num) 10)
  have m : 256 ^ 32 = 2 ^ 256 := by norm_num
  rw [m]
  set b := Moulin.P ^ 10 / 2 ^ 256 with hb
  have b1 : 1 ≤ b := (Nat.one_le_div_iff (by positivity)).2 a
  have b2 : b * 2 ^ 256 ≤ Moulin.P ^ 10 := Nat.div_mul_le_self _ _
  have c : (b + 1) * 2 ^ 251 ≤ Moulin.P ^ 10 := by
    calc (b + 1) * 2 ^ 251 ≤ (b + b) * 2 ^ 251 := by gcongr
      _ = b * 2 ^ 252 := by ring
      _ ≤ b * 2 ^ 256 := by gcongr <;> norm_num
      _ ≤ _ := b2
  calc (b + 1) * (Moulin.P * Moulin.P) * 2 ^ 251 = (b + 1) * 2 ^ 251 * (Moulin.P * Moulin.P) := by ring
    _ ≤ Moulin.P ^ 10 * (Moulin.P * Moulin.P) := by gcongr
    _ = Moulin.P ^ 12 := by ring

theorem rho_mass : RhoMass := by
  intro r
  refine (PMF.toOuterMeasure_mono _ (t := {ω : Omega | rhoNum ω % 256 ^ 32 = finFunctionFinEquiv r})
    fun ω h => num_of_rho h.1).trans ?_
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have k : Fintype.card {ω : Omega | rhoNum ω % 256 ^ 32 = finFunctionFinEquiv r} ≤ (Moulin.P ^ 10 / 256 ^ 32 + 1) * (Moulin.P * Moulin.P) := by
    have := card_num (finFunctionFinEquiv r : ℕ)
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).le.trans this
  have w : Fintype.card Omega = Moulin.P ^ 12 := by simp [Omega, ZMod.card]
  rw [w]
  refine ENNReal.div_le_of_le_mul ?_
  have e : (Fintype.card {ω : Omega | rhoNum ω % 256 ^ 32 = finFunctionFinEquiv r} : ℝ) * 2 ^ 251 ≤ (Moulin.P ^ 12 : ℕ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ k).trans count_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Moulin.P ^ 12), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact e
theorem pairRare : PairRare := pair_rare rho_mass
end MoulinMajority.AllKeys
