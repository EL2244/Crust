import Graupel.Keygen.Joins.Proof.Engine.Plan
import Graupel.Keygen.Whole.Proof.Start.Coin
/-! # Key generation before any later game: the seed of the table as a function of ρ and a uniform string -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Joins
open Checks (P')
open IdealKeygen.Written (bytes number)
open scoped ENNReal
namespace Spreading
theorem bytes_iff (n : ℕ) (ρ : Key) : bytes n = ρ ↔ n % 256 ^ 32 = number ρ := by
  have form : finFunctionFinEquiv.symm (⟨n % 256 ^ 32, Nat.mod_lt _ (by positivity)⟩ : Fin (256 ^ 32)) = bytes n := by
    refine funext fun i => Fin.ext ((finFunctionFinEquiv_symm_apply_val ..).trans ?_)
    show n % 256 ^ 32 / 256 ^ i.val % 256 = n / 256 ^ i.val % 256
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ i.2)]
  rw [← form, Equiv.symm_apply_eq, Fin.ext_iff, show number ρ = (finFunctionFinEquiv ρ : Fin (256 ^ 32)) from (finFunctionFinEquiv_apply ρ).symm]
theorem sum_twelve (b : ℕ) (c : Fin 4 → Fin 3 → ℕ) :
    (∑ k : Fin 4, ∑ a : Fin 3, if 3 * k.val + a < 12 then c k a * b ^ (3 * k.val + a) else 0) =
      (∑ k : Fin 4, ∑ a : Fin 3, if 3 * k.val + a < 10 then c k a * b ^ (3 * k.val + a) else 0) + b ^ 10 * (c 3 1 + b * c 3 2) := by
  simp [Fin.sum_univ_succ]
  ring
theorem two_lt {b x y : ℕ} (hx : x < b) (hy : y < b) : x + b * y < b ^ 2 := by nlinarith
theorem two_inj {b x y x' y' : ℕ} (hx : x < b) (hx' : x' < b) (e : x + b * y = x' + b * y') : x = x' ∧ y = y' := by
  have a := congrArg (· % b) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at a
  exact ⟨a, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hx) (Nat.add_left_cancel (a ▸ e))⟩
variable (ρ s : Key)
/-- The values r that give the seed s. -/
abbrev Fitting := {r : Fin (P' ^ 2) // bytes (number ρ + P' ^ 10 * r.val) = s}
theorem upper : Nat.card {ω : Coin // ω.bytes 10 = ρ ∧ ω.bytes 12 = s} ≤ (P' ^ 10 / 256 ^ 32 + 1) * Nat.card (Fitting ρ s) := by
  have low (ω : Coin) : ω.bytes 10 = bytes (Start.number Start.digit ω).val := by rw [Start.number_val]; rfl
  have high (ω : Coin) : ω.bytes 12 = bytes ((Start.number Start.digit ω).val + P' ^ 10 * ((ω 3 1).val + P' * (ω 3 2).val)) := by
    rw [Start.number_val]; exact congrArg bytes (sum_twelve P' fun k a => (ω k a).val)
  have rest (ω : {ω : Coin // ω.bytes 10 = ρ ∧ ω.bytes 12 = s}) : (Start.number Start.digit ω.1).val % 256 ^ 32 = number ρ :=
    (bytes_iff ..).1 ((low _).symm.trans ω.2.1)
  let f (ω : {ω : Coin // ω.bytes 10 = ρ ∧ ω.bytes 12 = s}) : Fin (P' ^ 10 / 256 ^ 32 + 1) × Fitting ρ s :=
    (⟨(Start.number Start.digit ω.1).val / 256 ^ 32, Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.is_lt _).le)⟩,
      ⟨⟨(ω.1 3 1).val + P' * (ω.1 3 2).val, two_lt (ZMod.val_lt _) (ZMod.val_lt _)⟩, by
        rw [bytes_iff, ← rest ω, Nat.mod_add_mod, ← bytes_iff]; exact (high _).symm.trans ω.2.2⟩)
  refine (Nat.card_le_card_of_injective f fun ω ω' e => Subtype.ext ?_).trans_eq (by rw [Nat.card_prod, Nat.card_fin])
  have top : (Start.number Start.digit ω.1).val / 256 ^ 32 = (Start.number Start.digit ω'.1).val / 256 ^ 32 := congrArg (·.1.val) e
  obtain ⟨a, b⟩ := two_inj (ZMod.val_lt (ω.1 3 1)) (ZMod.val_lt (ω'.1 3 1)) (congrArg (·.2.1.val) e)
  refine Start.number_inj Start.digit (fun _ _ e => ZMod.val_injective _ (congrArg Fin.val e)) _ _ (Fin.ext ?_)
    (Prod.ext (ZMod.val_injective _ a) (ZMod.val_injective _ b))
  rw [← Nat.div_add_mod (Start.number Start.digit ω.1).val (256 ^ 32), top, rest ω, ← rest ω', Nat.div_add_mod]
attribute [local irreducible] bytes number in
theorem lower_of (b : ℕ) (g : ℕ → Key) : Nat.card {r : Fin b // g r.val = s} * (256 ^ 32 / b) ≤ Nat.card {u : Key // g (number u % b) = s} := by
  have back (r : Fin b) (h : Fin (256 ^ 32 / b)) : number (bytes (r.val + b * h.val)) = r.val + b * h.val := by
    have a := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h.2)
    have c := Nat.mul_div_le (256 ^ 32) b
    have d := r.2
    rw [Nat.mul_succ] at a
    exact ((bytes_iff _ _).1 rfl).symm.trans (Nat.mod_eq_of_lt (by omega))
  let f (x : {r : Fin b // g r.val = s} × Fin (256 ^ 32 / b)) : {u : Key // g (number u % b) = s} := ⟨bytes (x.1.1.val + b * x.2.val), by
    rw [back, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.1.2]; exact x.1.2⟩
  refine Eq.trans_le (by rw [Nat.card_prod, Nat.card_fin]) (Nat.card_le_card_of_injective f fun x y e => ?_)
  obtain ⟨a, c⟩ := two_inj x.1.1.2 y.1.1.2 ((back ..).symm.trans ((congrArg (fun u => number u.1) e).trans (back ..)))
  exact Prod.ext (Subtype.ext (Fin.ext a)) (Fin.ext c)
theorem lower : Nat.card (Fitting ρ s) * (256 ^ 32 / P' ^ 2) ≤ Nat.card {u : Key // spread ρ u = s} :=
  lower_of s (P' ^ 2) fun r => bytes (number ρ + P' ^ 10 * r)
theorem unif_event {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) :
    (unif Ω).toOuterMeasure {x | A x} = .ofReal (Nat.card {x // A x} / Fintype.card Ω) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ← Nat.card_eq_fintype_card]
  rfl
theorem ratio (m : ℕ) : (((P' ^ 10 / 256 ^ 32 + 1) * m : ℕ) : ℝ) / (P' ^ 12 : ℕ) ≤
    (1 + 2 ^ (-160 : ℝ)) * (((256 ^ 32 : ℕ) : ℝ)⁻¹ * ((m * (256 ^ 32 / P' ^ 2) : ℕ) / (256 ^ 32 : ℕ))) := by
  have one : (((P' ^ 10 / 256 ^ 32 + 1 : ℕ) : ℝ)) / (P' ^ 12 : ℕ) ≤
      (1 + 2 ^ (-160 : ℝ)) * (((256 ^ 32 : ℕ) : ℝ)⁻¹ * ((256 ^ 32 / P' ^ 2 : ℕ) / (256 ^ 32 : ℕ))) := by
    rw [Real.rpow_neg (by norm_num), show (160 : ℝ) = (160 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [P']
  refine Eq.trans_le ?_ ((mul_le_mul_of_nonneg_left one (Nat.cast_nonneg m)).trans_eq ?_) <;> rw [Nat.cast_mul] <;> ring
/-- The law of ρ and the seed, in the ideal game. -/
def pairs : PMF (Key × Key) := (unif Key).bind fun ρ => (Keygen.Joins.seeds ρ).map (ρ, ·)
theorem mass_le (y : Key × Key) :
    (unif Coin).map (fun ω => (ω.bytes 10, ω.bytes 12)) y ≤ .ofReal (1 + 2 ^ (-160 : ℝ)) * pairs y := by
  obtain ⟨ρ, s⟩ := y
  have c : Fintype.card Coin = P' ^ 12 := by
    rw [Fintype.card_fun, Fintype.card_fun, Start.card_field, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have k : Fintype.card Key = 256 ^ 32 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have e : pairs (ρ, s) = unif Key ρ * Keygen.Joins.seeds ρ s := by
    rw [pairs, PMF.bind_apply, tsum_eq_single ρ fun a n => ?_]
    · exact congrArg _ ((PMF.map_apply ..).trans ((tsum_eq_single s fun b n => if_neg fun e => n (Prod.mk.inj e).2.symm).trans (if_pos rfl)))
    · exact mul_eq_zero_of_right _ ((PMF.map_apply ..).trans (ENNReal.tsum_eq_zero.2 fun b => if_neg fun e => n (Prod.mk.inj e).1.symm))
  rw [e, Keygen.Joins.seeds, Start.map_apply_event, Start.map_apply_event, unif_apply, k, unif_event, unif_event, c, k,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [Prod.mk.injEq]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((ratio (Nat.card (Fitting ρ s))).trans ?_))
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (upper ρ s)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.2 (lower ρ s)) (Nat.cast_nonneg _)) (by positivity)) (by positivity)
end Spreading
open Spreading
theorem spreads : Spreads := fun G => by
  refine (Start.mean_split (unif Coin) (fun ω => (ω.bytes 10, ω.bytes 12)) fun y ω => G y.1 y.2 ω).trans_le
    ((mean_law_le mass_le _).trans_eq (congrArg _ ?_))
  simp only [pairs, mean_bind, mean_map, Prod.mk.injEq]
end Graupel.Keygen.Whole.Joins
