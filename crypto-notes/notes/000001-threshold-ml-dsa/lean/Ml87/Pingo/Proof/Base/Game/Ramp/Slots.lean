import Ml87.Glaze.Common.Tools.RingSlots
import Ml87.Pingo.Proof.Base.ContinuousSpec
-- A copy of `Pingo.Game.Ramp.Slots`, cut to what is used here.
/-! Matrices over the ring in its 256 slots: the planted matrix is uniform, and few matrices are singular. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical MeasureTheory ProbabilityTheory Real Function Matrix Common Common.Slots JointTest
open Finset hiding image
open scoped ENNReal
variable {k l n : ℕ}

def slots (k l : ℕ) : (Fin k → Fin l → Fin 256 → Fq) ≃ (Fin 256 → Matrix (Fin k) (Fin l) Fq) where
  toFun A i r c := evE (A r c) i
  invFun M r c := evE.symm fun i => M i r c
  left_inv A := funext₂ fun r c => evE.symm_apply_apply (A r c)
  right_inv M := funext fun i => funext₂ fun r c => congrFun (evE.apply_symm_apply fun i => M i r c) i
def slot (v : Common.Vec n Fq) (i : Fin 256) (j : Fin n) : Fq := ev (rt i) (elt v j)
theorem slot_injective {v w : Common.Vec n Fq} (h : ∀ i, slot v i = slot w i) : v = w := ext_ev fun j i => congrFun (h i) j
theorem slot_surjective (w : Fin n → Fq) : ∃ v : Common.Vec n Fq, ∀ i, slot v i = w := by
  refine ⟨fun c => evE.symm (fun _ => w c.divNat) c.modNat, fun i => funext fun j => ?_⟩
  have : elt (fun c : Fin (n * 256) => evE.symm (fun _ => w c.divNat) c.modNat) j = evE.symm fun _ => w j := by
    funext e; simp only [elt, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  rw [slot, this]; exact congrFun (evE.apply_symm_apply _) i
theorem slots_mulVec (A) (v : Common.Vec l Fq) (i r) : (slots k l A i *ᵥ slot v i) r = ∑ j, ev (rt i) (A r j) * ev (rt i) (elt v j) := by
  simp only [mulVec, dotProduct, slots, evE_apply, slot]
  exact sum_congr rfl fun j _ => rfl
theorem slot_app (A : Mat) (v : Common.Vec 7 Fq) (i) : slot (A.app v) i = slots 8 7 A i *ᵥ slot v i :=
  funext fun r => by rw [slots_mulVec, slot, ev_elt_app (rt_pow i)]
theorem slot_square (A : Square) (v : Common.Vec 7 Fq) (i) : slot (A.app v) i = slots 7 7 A i *ᵥ slot v i := funext fun r => by
  have : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
    funext k; simp only [elt, Square.app, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  rw [slots_mulVec, slot, this, ev_sum]
  exact sum_congr rfl fun j _ => ev_ringMul (rt_pow i) _ v j
theorem slot_neg (v : Common.Vec n Fq) (i) : slot (-v) i = -slot v i := funext fun j => by
  simp [slot, ev, elt]
theorem app_injective {B B' : Mat} (h : ∀ x, B.app x = B'.app x) : B = B' :=
  (slots 8 7).injective (funext fun i => Matrix.ext_of_mulVec_single fun j => by
    obtain ⟨v, hv⟩ := slot_surjective (n := 7) (Pi.single j 1)
    rw [← hv i, ← slot_app, ← slot_app, h])
/-- `-B A₀`. -/
def lower (A : Square) (B : Mat) : Mat := (slots 8 7).symm fun i => -(slots 8 7 B i * slots 7 7 A i)
theorem app_lower (A : Square) (B : Mat) (x) : B.app (A.app x) = -(lower A B).app x := slot_injective fun i => by
  rw [slot_neg, slot_app, slot_app, slot_square, lower, Equiv.apply_symm_apply, neg_mulVec, neg_neg, mulVec_mulVec]
theorem unique {A : Square} (h : Bijective A.app) {B B' : Mat} (e : ∀ x, B.app (A.app x) = B'.app (A.app x)) : B = B' :=
  app_injective fun y => by obtain ⟨x, rfl⟩ := h.2 y; exact e x
theorem lower_bijective {A : Square} (h : Bijective A.app) : Bijective (lower A) :=
  Finite.injective_iff_bijective.1 fun B B' e => unique h fun x => by rw [app_lower, app_lower, e]
theorem normalForm_lower {A : Square} (h : Bijective A.app) (D) (B : Mat) (f b) :
    normalForm D (A, lower A B) f b = D B f (b.2 + B.app b.1) := by
  have e : ∃ B' : Mat, ∀ x, B'.app (A.app x) = -(lower A B).app x := ⟨B, app_lower A B⟩
  rw [normalForm, dif_pos ⟨h, e⟩, unique h fun x => (e.choose_spec x).trans (app_lower A B x).symm]
/-- The chance that the upper matrix is invertible. -/
def regular : ℝ≥0∞ := mean (Common.unif Square) fun A => ind (Bijective A.app)
theorem mean_normalForm (D) (f) (b : Square × Mat → PMF (Common.Vec 7 Fq × Common.Vec 8 Fq)) (g : Mat → ℝ≥0∞)
    (h : ∀ A B, mean (b (A, lower A B)) (fun b => D B f (b.2 + B.app b.1)) = g B) :
    mean (Common.unif (Square × Mat)) (fun A => mean (b A) (normalForm D A f)) = regular * mean (Common.unif Mat) g := by
  rw [mean_unif_prod, regular, ← mean_mul_const]
  refine mean_congr _ fun A _ => ?_
  by_cases r : Bijective A.app
  · rw [ind_pos r, one_mul, ← mean_unif_equiv (.ofBijective _ (lower_bijective r))]
    exact mean_congr _ fun B _ => (mean_congr _ fun x _ => normalForm_lower r D B f x).trans (h A B)
  · rw [ind_neg r, zero_mul]
    refine (mean_congr _ fun B _ => (mean_congr _ fun x _ => ?_).trans (mean_const _ 0)).trans (mean_const _ 0)
    exact dif_neg fun c => r c.1

theorem card_singular {F : Type} [Field F] [Fintype F] {Q : ℕ} (hQ : Fintype.card F = Q) :
    #{M : Matrix (Fin n) (Fin n) F | ¬ IsUnit M} = (Q ^ n) ^ n - ∏ i : Fin n, (Q ^ n - Q ^ (i : ℕ)) ∧
    Fintype.card (Matrix (Fin n) (Fin n) F) = (Q ^ n) ^ n := by
  subst hQ
  have c : #{M : Matrix (Fin n) (Fin n) F | IsUnit M} = _ := Eq.trans (by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun M => M.2.unit, fun u => ⟨u, u.isUnit⟩, fun M => rfl, fun u => Units.ext rfl⟩) (card_GL_field (𝔽 := F) n)
  have all : Fintype.card (Matrix (Fin n) (Fin n) F) = (Fintype.card F ^ n) ^ n := by
    rw [Fintype.card_congr (Matrix.of (m := Fin n) (n := Fin n) (α := F)).symm, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have d := card_filter_add_card_filter_not (s := univ) fun M : Matrix (Fin n) (Fin n) F => IsUnit M
  rw [c, card_univ, all] at d
  exact ⟨by omega, all⟩
theorem mean_singular {F : Type} [Field F] [Fintype F] {Q m : ℕ} (hQ : Fintype.card F = Q) (m0 : m ≠ 0)
    (h : ((Q ^ n) ^ n - ∏ i : Fin n, (Q ^ n - Q ^ (i : ℕ))) * m ≤ (Q ^ n) ^ n) :
    mean (Common.unif (Matrix (Fin n) (Fin n) F)) (fun M => ind (¬ IsUnit M)) ≤ (m : ℝ≥0∞)⁻¹ := by
  have c := card_singular (n := n) hQ
  rw [← c.1, ← c.2] at h
  refine (mean_unif_set {M | ¬ IsUnit M} #{M : Matrix (Fin n) (Fin n) F | ¬ IsUnit M}
    (by rw [← Set.encard_coe_eq_coe_finsetCard]; simp)).trans ?_
  rw [ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp [m0]) (by simp)]
  exact_mod_cast h
theorem singular_slot : mean (Common.unif (Matrix (Fin 7) (Fin 7) Fq)) (fun M => ind (¬ IsUnit M)) ≤ (8380416 : ℝ≥0∞)⁻¹ :=
  (mean_singular (m := 8380416) (ZMod.card q) (by norm_num) (by decide +kernel)).trans_eq (congrArg _ Nat.cast_ofNat)
theorem singular : mean (Common.unif Square) (fun A => ind (¬ Bijective A.app)) ≤ 256 * (8380416 : ℝ≥0∞)⁻¹ := by
  have one (i : Fin 256) : mean (Common.unif Square) (fun A => ind (¬ IsUnit (slots 7 7 A i))) ≤ (8380416 : ℝ≥0∞)⁻¹ := by
    rw [mean_unif_congr (slots 7 7) fun M => ind (¬ IsUnit (M i)), ← mean_unif_congr (Equiv.funSplitAt i _).symm, mean_unif_prod]
    simpa using singular_slot
  refine (mean_ind_mono _ (E' := fun A => ∃ i ∈ univ, ¬ IsUnit (slots 7 7 A i)) fun A _ hA => ?_).trans
    ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq (by simp)))
  by_contra hn
  refine hA (Finite.injective_iff_bijective.1 fun x y e => slot_injective fun i => ?_)
  refine mulVec_injective_iff_isUnit.2 (not_not.1 fun c => hn ⟨i, mem_univ i, c⟩) ?_
  rw [← slot_square, ← slot_square, e]
theorem regular_ge : 1 - 256 / 8380416 ≤ regular.toReal ∧ regular ≤ 1 := by
  have s := mean_ind_add_not (Common.unif Square) fun A => Bijective A.app
  have t := toReal_le_add (mean_ind_ne_top _ _) (by finiteness) (s.ge.trans (add_le_add_right singular _))
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at t
  exact ⟨by rw [regular]; linarith, mean_ind_le_one _ _⟩

end Pingo.Game.Ramp
