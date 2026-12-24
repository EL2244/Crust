import SelfTarget.RareA
import SelfTarget.Interp
import Model.Skel.Pick
/-! Rare values, for functions of low degree: the value is a polynomial in the density of such values. -/
namespace Threshold.Target
open Skel Skel.Dist Classical
open MM (IsPoly)
variable {T V : Type}

noncomputable def bias (x : Rat) : Dist Bool :=
  if h : 0 ≤ x ∧ x ≤ 1 then ⟨[(true, x), (false, 1 - x)], by simp; grind, by simp; grind⟩ else .pure false
theorem E_bias {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (f : Bool → Rat) : (bias x).E f = x * f true + (1 - x) * f false := by
  unfold bias; rw [dif_pos ⟨h0, h1⟩]; simp [E]
variable (U : List V) (p : V → Bool)
noncomputable def tilt (x : Rat) : Dist V := (bias x).bind fun b => unif (U.filter fun v => if b then p v else !p v)
theorem E_tilt {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (f : V → Rat) :
    (tilt U p x).E f = x * (unif (U.filter p)).E f + (1 - x) * (unif (U.filter fun v => !p v)).E f := by
  unfold tilt; rw [E_bind, E_bias h0 h1]; rfl
theorem tilt_eq (hU : U ≠ []) : Eqv (tilt U p ((unif U).Pr p)) (unif U) := fun f => by
  rw [E_tilt U p (x := (unif U).Pr p) (E_nonneg _ fun _ => ind_nonneg _) (E_test_le_one _ (test_ind _))]
  have sp : ∀ g : V → Rat, lsum U g = lsum (U.filter p) g + lsum (U.filter fun v => !p v) g := fun g => by
    rw [lsum_filter, lsum_filter, ← lsum_add]
    exact lsum_congr fun v _ => by cases p v <;> simp
  have a : (unif U).Pr p = (U.length : Rat)⁻¹ * (U.filter p).length := by
    unfold Pr
    rw [E_unif, ← Rat.mul_one ((U.filter p).length : Rat), ← lsum_const, lsum_filter]
    exact congrArg _ (lsum_congr fun v _ => by cases p v <;> simp)
  have b := sp fun _ => 1
  rw [lsum_const, lsum_const, lsum_const] at b
  have c : (U.length : Rat)⁻¹ * U.length = 1 :=
    Rat.inv_mul_cancel _ fun e => hU (List.length_eq_zero_iff.1 (Rat.natCast_eq_zero_iff.1 e))
  rw [a, E_unif U, sp f, lsum_eq_length_mul_unif, lsum_eq_length_mul_unif]
  generalize (U.length : Rat)⁻¹ = r at *
  have d : 1 - r * ((U.filter p).length : Rat) = r * (U.filter fun v => !p v).length := by rw [← c]; grind
  rw [d]; grind
variable {U p}
theorem tilt_poly (hb : U.filter p ≠ []) (hg : (U.filter fun v => !p v) ≠ []) (v₀ : V) {d : Nat} {f : (T → V) → Rat} (h : Deg d f) :
    ∀ l : List T, ∃ P, IsPoly (d + 1) P ∧ ∀ x, 0 ≤ x → x ≤ 1 → P x = (prodF (fun _ => tilt U p x) (fun _ => v₀) l).E f := by
  refine Deg.ind (P := fun d f => ∀ l : List T, ∃ P, IsPoly (d + 1) P ∧
      ∀ x, 0 ≤ x → x ≤ 1 → P x = (prodF (fun _ => tilt U p x) (fun _ => v₀) l).E f)
    (fun d c l => ⟨_, .const d c, fun x h0 h1 => ?_⟩) (fun d f g a b l => ?_) (fun d f y s a l => ?_) h
  · rw [E_const, prodF_mass _ fun _ => ?_, Rat.one_mul]
    have a := mass_unif hb
    have b := mass_unif hg
    unfold mass at *
    rw [E_tilt U p h0 h1, a, b]; grind
  · obtain ⟨P, a1, a2⟩ := a l
    obtain ⟨Q, b1, b2⟩ := b l
    exact ⟨_, a1.add b1, fun x h0 h1 => by rw [E_add, a2 x h0 h1, b2 x h0 h1]⟩
  · by_cases hy : y ∈ l
    · obtain ⟨P, a1, a2⟩ := a (l.erase y)
      let α := (unif (U.filter p)).E fun v => if v = s then 1 else 0
      let β := (unif (U.filter fun v => !p v)).E fun v => if v = s then 1 else 0
      refine ⟨fun x => (α - β) * (x * P x) + β * P x, (a1.X_mul.smul _).add ((a1.smul _).mono (Nat.le_succ _)), fun x h0 h1 => ?_⟩
      rw [prod_pull _ _ hy, E_congr _ (g := fun v => (if v = s then 1 else 0) * P x) fun v => ?_, E_mul_right, E_tilt U p h0 h1]
      · grind
      · simp only [setAt_self]
        by_cases e : v = s
        · subst e; simp only [if_true, Rat.one_mul, a2 x h0 h1]
        · simp only [if_neg e, E_zero, Rat.zero_mul]
    · obtain ⟨P, a1, a2⟩ := a l
      by_cases e : v₀ = s
      · refine ⟨P, a1.mono (Nat.le_succ _), fun x h0 h1 => ?_⟩
        subst e
        rw [prod_out _ _ hy, a2 x h0 h1]
        simp only [setAt_self, if_true]
      · refine ⟨_, .zero _, fun x h0 h1 => ?_⟩
        rw [prod_out _ _ hy]
        simp only [setAt_self, if_neg e, E_zero]
end Threshold.Target
