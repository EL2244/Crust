import Signer.Hard
/-! Means over keys, and the small terms. -/
namespace MlDsa.Signer.Hop.Hard
open Skel Skel.Q Skel.Dist Classical
open Problems (Y Env Rho Mat envLaw matLaw keyLaw unifT tOf)

theorem over_mono {F F' : Env → Orc.Pad → Rho → (Nat → Int) → Rat} (h : ∀ E pad ρ s, Problems.Short s → F E pad ρ s ≤ F' E pad ρ s) :
    overKeys F ≤ overKeys F' :=
  E_mono _ fun E => E_mono _ fun pad => E_mono _ fun ρ => E_mono_supp fun s hs => h E pad ρ s (Problems.PF.keyLaw_short hs)
theorem over_add (F F' : Env → Orc.Pad → Rho → (Nat → Int) → Rat) :
    overKeys (fun E pad ρ s => F E pad ρ s + F' E pad ρ s) = overKeys F + overKeys F' := by
  simp only [overKeys, E_add]
theorem over_ite (b : Bool) {F : Env → Orc.Pad → Rho → (Nat → Int) → Rat} {x : Rat} (h : overKeys F ≤ x) :
    overKeys (fun E pad ρ s => if b then F E pad ρ s else 0) ≤ if b then x else 0 := by
  cases b
  · rw [if_neg Bool.false_ne_true]
    exact E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ =>
      E_le_const _ Rat.le_refl fun _ _ => le_of_eq' (if_neg Bool.false_ne_true)
  · rw [if_pos rfl]
    exact Rat.le_trans (over_mono fun _ _ _ _ _ => le_of_eq' (if_pos rfl)) h
theorem over_mat {f : Mat → Rat} (h : ∀ M, 0 ≤ f M) : overKeys (fun E _ ρ _ => f (E.xa ρ)) ≤ matLaw.E f := by
  rw [keys_eq fun _ _ _ M _ => f M]
  exact E_mono _ fun M => E_le_const _ (h M) fun _ _ => E_le_const _ (h M) fun _ _ => Rat.le_refl
theorem ar_mean {e m K D : Rat} (hK : 0 ≤ K) (h : e ≤ D) (hm : m ≤ 1) : (1 + K) * e + m * K ≤ D + (1 + D) * K := by
  have a := Rat.mul_le_mul_of_nonneg_left h (Rat.add_nonneg (show (0 : Rat) ≤ 1 by decide) hK)
  have b := Rat.mul_le_mul_of_nonneg_right hm hK
  rw [show D + (1 + D) * K = (1 + K) * D + 1 * K by grind]
  exact Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 b)
theorem mean_loss {δ : Mat → Rat} {N K D : Rat} (hN : 0 ≤ N) (hK : 0 ≤ K) (hD : matLaw.E δ ≤ D) :
    matLaw.E (fun M => N * (δ M + (1 + δ M) * K)) ≤ N * (D + (1 + D) * K) := by
  rw [E_mul_left, E_congr matLaw (g := fun M => (1 + K) * δ M + K) fun M => by grind, E_add, E_mul_left, E_const]
  exact Rat.mul_le_mul_of_nonneg_left (ar_mean hK hD (mass_le_one _)) hN
theorem ar_small {N K c x y z : Rat} (a : N ≤ c) (b : K ≤ 2 * c) (d : 1 ≤ c) (k0 : 0 ≤ K) (p : x + 2 * y ≤ z) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    N * (x + K * y) ≤ c ^ 2 * z := by
  have c0 : 0 ≤ c := Rat.le_trans (by decide) d
  have h1 := Rat.mul_le_mul_of_nonneg_right b y0
  have h2 := Rat.mul_le_mul_of_nonneg_right d x0
  rw [Rat.one_mul] at h2
  rw [show 2 * c * y = c * (2 * y) by grind] at h1
  have h4 : x + K * y ≤ c * z :=
    Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 h2) (Rat.add_le_add_left.2 h1))
      (Rat.le_trans (le_of_eq' (Rat.mul_add ..).symm) (Rat.mul_le_mul_of_nonneg_left p c0))
  rw [show c ^ 2 * z = c * (c * z) by grind]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (Rat.add_nonneg x0 (Rat.mul_nonneg k0 y0)))
    (Rat.mul_le_mul_of_nonneg_left h4 c0)
theorem tiny : (1 : Rat) / 2 ^ 549 + 2 * ((1 + 1 / 2 ^ 549) * (2 ^ 999 : Rat)⁻¹) ≤ (2 ^ 540 : Rat)⁻¹ ∧ (0 : Rat) ≤ 1 / 2 ^ 549 ∧
    (0 : Rat) ≤ (1 + 1 / 2 ^ 549) * (2 ^ 999 : Rat)⁻¹ ∧ (0 : Rat) ≤ (2 ^ 999 : Rat)⁻¹ := by decide +kernel
theorem small {N K c : Nat} (hN : N ≤ c) (hK : K ≤ 2 * c) (hc : 1 ≤ c) :
    (N : Rat) * (1 / 2 ^ 549 + (1 + 1 / 2 ^ 549) * ((K : Rat) / 2 ^ 999)) ≤ (c : Rat) ^ 2 / 2 ^ 540 := by
  rw [Rat.div_def (K : Rat), Rat.div_def ((c : Rat) ^ 2), ← Rat.mul_assoc, Rat.mul_comm _ (K : Rat), Rat.mul_assoc]
  exact ar_small (Rat.natCast_le_natCast.2 hN) (Rat.le_trans (Rat.natCast_le_natCast.2 hK) (le_of_eq' (Rat.natCast_mul 2 c)))
    (Rat.natCast_le_natCast.2 hc) Rat.natCast_nonneg tiny.1 tiny.2.1 tiny.2.2.1
theorem tiny' : (0 : Rat) + 2 * ((1 + 1 / 2 ^ 424) * (2 ^ 999 : Rat)⁻¹) ≤ (2 ^ 540 : Rat)⁻¹ ∧ (0 : Rat) ≤ (1 + 1 / 2 ^ 424) * (2 ^ 999 : Rat)⁻¹ := by
  decide +kernel
theorem small' {N K c : Nat} (hN : N ≤ c) (hK : K ≤ 2 * c) (hc : 1 ≤ c) :
    (N : Rat) * (1 / 2 ^ 424 + (1 + 1 / 2 ^ 424) * ((K : Rat) / 2 ^ 999)) ≤ (N : Rat) / 2 ^ 424 + (c : Rat) ^ 2 / 2 ^ 540 := by
  have a := ar_small (N := N) (K := K) (c := c) (Rat.natCast_le_natCast.2 hN)
    (Rat.le_trans (Rat.natCast_le_natCast.2 hK) (le_of_eq' (Rat.natCast_mul 2 c)))
    (Rat.natCast_le_natCast.2 hc) Rat.natCast_nonneg tiny'.1 Rat.le_refl tiny'.2
  rw [Rat.div_def (K : Rat), Rat.div_def ((c : Rat) ^ 2), Rat.div_def (N : Rat), ← Rat.mul_assoc, Rat.mul_comm _ (K : Rat), Rat.mul_assoc,
    Rat.mul_add, Rat.div_def 1 (2 ^ 424), Rat.one_mul]
  rw [Rat.zero_add, Rat.div_def 1 (2 ^ 424), Rat.one_mul] at a
  exact Rat.add_le_add_left.2 a
theorem ar_end {r a b c d f g x : Rat} (h : r ≤ a + b + c) (ha : a ≤ f) (hb : b ≤ g) (hc : c ≤ d) (hd : d ≤ x) : r ≤ f + g + x := by
  grind
theorem mean_le {G : Reg XQ Y} {δ : Mat → Rat} (h0 : ∀ M, 0 ≤ δ M) (hm : matLaw.E δ ≤ 1 / 2 ^ 424) (strong : Bool) (A : AdvQ G)
    {N K c : Nat} (hN : N ≤ c) (hK : K ≤ 2 * c) (hc : 1 ≤ c) {F : Env → Orc.Pad → Rho → (Nat → Int) → Rat}
    (h : ∀ E pad ρ s, Problems.Short s → F E pad ρ s ≤
      val uY [] (freeGame E (E.xa ρ) (tOf (E.xa ρ) s) (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)) +
      (if strong then val uY [] (shortGame E (E.xa ρ) (tOf (E.xa ρ) s) (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)) else 0) +
      N * (δ (E.xa ρ) + (1 + δ (E.xa ρ)) * (K : Rat) / 2 ^ 999)) :
    overKeys F ≤ (hardQ A).den.adv strong + (N : Rat) / 2 ^ 424 + (c : Rat) ^ 2 / 2 ^ 540 := by
  have k0 : (0 : Rat) ≤ (K : Rat) / 2 ^ 999 := by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg tiny.2.2.2
  have e : ∀ x : Rat, (1 + x) * (K : Rat) / 2 ^ 999 = (1 + x) * ((K : Rat) / 2 ^ 999) := fun x => by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have a := over_mono h
  rw [over_add, over_add] at a
  simp only [e] at a
  rw [Rat.add_assoc]
  refine ar_end a (free_le A) ?_ (over_mat (f := fun M => N * (δ M + (1 + δ M) * ((K : Rat) / 2 ^ 999))) fun M =>
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (h0 M) (Rat.mul_nonneg (Rat.add_nonneg (by decide) (h0 M)) k0)))
    (Rat.le_trans (mean_loss Rat.natCast_nonneg k0 hm) (small' hN hK hc))
  exact over_ite strong (short_le A)
end MlDsa.Signer.Hop.Hard
