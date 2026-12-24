import Ml87.Glaze.Centred.Game.Statement.Continuous
import Ml87.Glaze.Common.Tools.RingSlots
import Ml87.Glaze.Common.Tools.GaussVec
import Common.Laws
-- A copy of `Glaze.Centred.Game.Proof.ContinuousBlock` at the constants of ML-DSA-87.
/-! # The first block: the matrix that cancels the secret, and the chance that the block is singular -/
noncomputable section
namespace Glaze.Game.NormalForm
open Common hiding Vec
open Common.Slots Common.Gauss Classical Function
open Finset hiding image
open scoped ENNReal

theorem ev_symm (f : Fin 256 → Fq) (i : Fin 256) : ev (rt i) (evE.symm f) = f i :=
  (evE_apply _ i).symm.trans (congrFun (evE.apply_symm_apply _) i)
theorem ev_square (i : Fin 256) (B : Square) (v : Common.Vec 7 Fq) (r : Fin 7) :
    ev (rt i) (elt (B.app v) r) = ∑ j, ev (rt i) (B r j) * ev (rt i) (elt v j) := by
  have : elt (B.app v) r = fun k => ∑ j, ringMul (B r j) v j k := by
    funext k; simp only [elt, Square.app, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  rw [this, ev_sum]
  exact sum_congr rfl fun j _ => ev_ringMul (rt_pow i) _ v j
theorem app_inj {A A' : Mat} (h : ∀ v, A.app v = A'.app v) : A = A' := by
  funext r j
  refine ev_injective (funext fun i => ?_)
  let v : Common.Vec 7 Fq := fun c => evE.symm (fun _ => if c.divNat = j then 1 else 0) c.modNat
  have e (l) : ev (rt i) (elt v l) = if l = j then 1 else 0 := by
    rw [← ev_symm (fun _ => if l = j then 1 else 0) i]
    exact congrArg _ (funext fun k => by simp only [elt, v, Negacyclic.divNat_pair, Negacyclic.modNat_pair])
  simpa [ev_elt_app (rt_pow i), e] using congrArg (fun w => ev (rt i) (elt w r)) (h v)

/-- The product `-A B`. -/
def under (B : Square) (A : Mat) : Mat := fun r j => evE.symm fun i => -∑ l, ev (rt i) (A r l) * ev (rt i) (B l j)
theorem under_app (B : Square) (A : Mat) (v : Common.Vec 7 Fq) : A.app (B.app v) = -(under B A).app v := ext_ev fun r i => by
  have neg (w : Common.Vec 8 Fq) : ev (rt i) (elt (-w) r) = -ev (rt i) (elt w r) := by simp [ev, elt]
  simp only [neg, ev_elt_app (rt_pow i), ev_square, under, ev_symm, neg_mul, sum_neg_distrib, neg_neg, sum_mul, mul_sum, mul_assoc]
  exact sum_comm
theorem cancel_unique {B : Square} (h : Injective B.app) {A A' : Mat} (e : ∀ v, A.app (B.app v) = A'.app (B.app v)) : A = A' :=
  app_inj fun w => by obtain ⟨v, rfl⟩ := Finite.injective_iff_surjective.1 h w; exact e v
theorem under_bijective {B : Square} (h : Injective B.app) : Bijective (under B) :=
  Finite.injective_iff_bijective.1 fun A A' e => cancel_unique h fun v => by rw [under_app, under_app, e]
theorem cancel_exists (a : Square × Mat) (h : Injective a.1.app) : ∃ A : Mat, ∀ v, A.app (a.1.app v) = -a.2.app v :=
  let ⟨A, e⟩ := (under_bijective h).2 a.2
  ⟨A, fun v => e ▸ under_app a.1 A v⟩
theorem cancels (a : Square × Mat) (h : Injective a.1.app) (v) : (cancelling a).app (a.1.app v) = -a.2.app v :=
  epsilon_spec (cancel_exists a h) v

/-- The chance that the block is not singular. -/
def regular : ℝ≥0∞ := mean (Common.unif Square) fun B => ind (Injective B.app)
/-- Beside a block that is not singular, the cancelling matrix is uniform. -/
theorem mean_cancelling (G : Mat → ℝ≥0∞) : mean (Common.unif (Square × Mat)) (fun a => ind (Injective a.1.app) * G (cancelling a)) =
    regular * mean (Common.unif Mat) G := by
  rw [mean_unif_prod, regular, ← mean_mul_const]
  refine congrArg _ (funext fun B => ?_)
  by_cases h : Injective B.app
  · rw [← mean_unif_equiv (.ofBijective _ (under_bijective h)), ← mean_mul]
    exact congrArg _ (funext fun A => congrArg (fun A => ind (Injective B.app) * G A)
      (cancel_unique h fun v => (cancels (B, under B A) h v).trans (under_app B A v).symm))
  · simp [ind_neg h]

/-- A block as its 256 matrices over the field. -/
def slots : Square ≃ (Fin 256 → Matrix (Fin 7) (Fin 7) Fq) where
  toFun B i := .of fun r j => ev (rt i) (B r j)
  invFun M r j := evE.symm fun i => M i r j
  left_inv B := funext₂ fun r j => evE.symm_apply_apply (B r j)
  right_inv _ := funext fun i => Matrix.ext fun _ _ => ev_symm _ i
theorem injective_of_slots {B : Square} (h : ∀ i, IsUnit (slots B i)) : Injective B.app := fun u v e => ext_ev fun j i => by
  have s (r l) : slots B i r l = ev (rt i) (B r l) := Matrix.of_apply (fun r j => ev (rt i) (B r j)) r l
  have m (w : Common.Vec 7 Fq) : (slots B i).mulVec (fun l => ev (rt i) (elt w l)) = fun r => ev (rt i) (elt (B.app w) r) :=
    funext fun r => by simp only [ev_square, Matrix.mulVec, dotProduct, s]
  have := m u
  rw [e, ← m v] at this
  exact congrFun (Matrix.mulVec_injective_of_isUnit (h i) this) j
theorem mean_units (F : Type) [Field F] [Fintype F] (n : ℕ) {Q : ℕ} (hQ : Fintype.card F = Q) :
    mean (Common.unif (Matrix (Fin n) (Fin n) F)) (fun M => ind (IsUnit M)) = (∏ i : Fin n, (Q ^ n - Q ^ (i : ℕ)) : ℕ) / (Q ^ (n * n) : ℕ) := by
  have c := (Nat.card_range_of_injective Units.val_injective).trans (Matrix.card_GL_field (𝔽 := F) n)
  rw [mean_unif, ← hQ, ← c, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, ← Fintype.card_congr Matrix.of]
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  exact congrArg (· / _) (sum_congr rfl fun M _ => by unfold ind; congr)
theorem units_field : ENNReal.ofReal (1 - 1 / 8380416) ≤ mean (Common.unif (Matrix (Fin 7) (Fin 7) Fq)) fun M => ind (IsUnit M) := by
  have r : (1 - 1 / 8380416 : ℝ) ≤ (∏ i : Fin 7, (q ^ 7 - q ^ (i : ℕ)) : ℕ) / (q ^ (7 * 7) : ℕ) := by
    rw [Fin.prod_univ_seven]; norm_num [q]
  refine (ENNReal.ofReal_le_ofReal r).trans_eq (.trans ?_ (mean_units Fq 7 (ZMod.card q)).symm)
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (by decide)), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem regular_ge : 1 + 2⁻¹ ^ 97 ≤ (1 + 2⁻¹ ^ 14) * regular.toReal := by
  have e : ENNReal.ofReal (1 - 1 / 8380416) ^ 256 ≤ regular := by
    calc _ ≤ ∏ _ : Fin 256, mean (Common.unif (Matrix (Fin 7) (Fin 7) Fq)) fun M => ind (IsUnit M) := by
          rw [Fin.prod_const]; exact pow_le_pow_left' units_field _
      _ = mean (Common.unif Square) fun B => ∏ i, ind (IsUnit (slots B i)) := by
          rw [← mean_each_prod, ← unif_pi, ← mean_unif_congr slots]
      _ ≤ _ := mean_mono _ fun B _ => by
          by_cases h : ∀ i, IsUnit (slots B i)
          · rw [ind_pos (injective_of_slots h)]; exact prod_le_one' fun i _ => ind_le_one _
          · obtain ⟨i, hi⟩ := not_forall.1 h
            rw [prod_eq_zero (mem_univ i) (ind_neg hi)]; exact zero_le
  have r := ENNReal.toReal_mono (mean_ind_ne_top _ _) e
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at r
  have b := one_add_mul_le_pow (a := (-(1 / 8380416) : ℝ)) (by norm_num) 256
  rw [← sub_eq_add_neg] at b
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (b.trans r) (by positivity))

end Glaze.Game.NormalForm
