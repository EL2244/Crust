import Graupel.Proof.GMixProb
import Graupel.Proof.GPlanHead
import Graupel.Proof.HeadFourMean
import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real
open Graupel.Proof.Plan (residue_eq prob prob_equiv prob_congr prob_eq prob_nonneg chance_unif)
namespace Four

theorem sum_upper {X : Type} {m n : ℕ} (u : Fin m → X) (v : Fin n → X) (g : X → ℤ) :
    ∑ i : Fin (m + n) with m ≤ i.val, g (Fin.append u v i) = ∑ j, g (v j) := by
  rw [sum_filter, Fin.sum_univ_add, sum_eq_zero fun i _ => if_neg (by simp), zero_add]
  exact sum_congr rfl fun j _ => by rw [if_pos (by simp), Fin.append_right]
theorem sum_lower {X : Type} {m n : ℕ} (u : Fin m → X) (v : Fin n → X) (g : X → ℤ) :
    ∑ i : Fin (m + n) with i.val < m, g (Fin.append u v i) = ∑ j, g (u j) := by
  rw [sum_filter, Fin.sum_univ_add, sum_eq_zero (s := univ (α := Fin n)) fun i _ => if_neg (by simp), add_zero]
  exact sum_congr rfl fun j _ => by rw [if_pos (by simp), Fin.append_left]

def glue : UnitDraws 219 × UnitDraws 223 × UnitDraws 123 ≃ (Fin 346 ⊕ Fin 219 → ZP × ZP) :=
  ((Equiv.prodComm _ _).trans (((Equiv.prodComm _ _).trans (Fin.appendEquiv 123 223)).prodCongr (.refl _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
def coin (φ : UnitDraws 223 × UnitDraws 123) : ℤ := 17365 * unitSum φ.1 ^ 2 + 31483 * unitSum φ.2 ^ 2
set_option maxRecDepth 4000 in
theorem head_glue (x : UnitDraws 219 × UnitDraws 223 × UnitDraws 123) :
    noiseOf (fun i => unitValue (glue x i)) = coin x.2 + smooth x.1 := by
  have upper : ∑ i : Fin 346 with 123 ≤ i.val, unitValue (glue x (.inl i)) = unitSum x.2.1 :=
    sum_upper (m := 123) (n := 223) x.2.2 x.2.1 unitValue
  have lower : ∑ i : Fin 346 with i.val < 123, unitValue (glue x (.inl i)) = unitSum x.2.2 :=
    sum_lower (m := 123) (n := 223) x.2.2 x.2.1 unitValue
  have rest (i : Fin 219) : glue x (.inr i) = x.1 i := rfl
  simp only [noiseOf, upper, lower, rest, coin, smooth]
theorem coinLaw_eq (a : ℤ) : coinLaw a = uniformMean fun φ => if coin φ ≡ a [ZMOD P4] then 1 else 0 := rfl

theorem head_blur (a : ℤ) : noiseChance a = blur coinLaw a := by
  have e (x : UnitDraws 219 × UnitDraws 223 × UnitDraws 123) :
      modP4 (noiseOf fun i => unitValue (glue x i)) = modP4 a ↔ coin x.2 ≡ a - smooth x.1 [ZMOD P4] := by
    rw [residue_eq, head_glue]
    show _ ≡ _ [ZMOD P4] ↔ _
    exact ⟨fun h => by simpa only [add_sub_cancel_right] using h.sub_right (smooth x.1),
      fun h => by simpa only [sub_add_cancel] using h.add_right (smooth x.1)⟩
  rw [noiseChance, chance_unif, ENNReal.toReal_ofReal (prob_nonneg _), ← prob_equiv glue]
  refine (prob_congr e).trans ((prob_eq _).trans ?_)
  exact mean_prod fun x : UnitDraws 219 × UnitDraws 223 × UnitDraws 123 => if coin x.2 ≡ a - smooth x.1 [ZMOD P4] then (1 : ℝ) else 0

theorem sum_coinLaw {F : ℤ → ℂ} (hF : ∀ b, F (b + P4) = F b) :
    ∑ b ∈ range P4, coinLaw b * F b = uniformMean fun φ => F (coin φ) := by
  simp only [coinLaw_eq, mean_ofReal, ← mean_mul']
  rw [← mean_sum]
  refine mean_congr fun φ => ?_
  rw [← pick tt_pos hF (coin φ)]
  exact sum_congr rfl fun b _ => by split_ifs <;> simp
end Four
open Graupel.Proof.Head.Four

theorem parts : Parts := by
  refine ⟨head_blur, fun a => mean_congr fun φ => if_congr ?_ rfl rfl,
    fun a => mean_nonneg fun φ => by positivity, ?_, fun k => ?_⟩
  · exact ⟨fun h => h.trans (Int.add_emod_right ..), fun h => h.trans (Int.add_emod_right ..).symm⟩
  · have h := sum_coinLaw (F := fun _ => 1) fun _ => rfl
    simp only [mul_one, mean_one] at h
    exact_mod_cast h
  · have h := sum_coinLaw (F := fun b => cis (ang P4 k * b)) (cis_per tt_pos k)
    simp only [Int.cast_natCast] at h
    refine h.trans ?_
    rw [mean_prod, coinTransform, squareTransform, squareTransform, ← mean_mul']
    refine mean_congr fun φ => ?_
    rw [← mean_mul]
    refine mean_congr fun ψ => ?_
    rw [← cis_add, Head.Four.coin, th_eq]
    push_cast
    rw [mul_add]
end Graupel.Proof.Head
