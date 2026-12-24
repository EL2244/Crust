import Graupel.Proof.RangeBase
import Graupel.Proof.Ring
import Graupel.Reshare.Statement.Sharing
open Common
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range Module
open Common (unif)

theorem elt_add (v w : Coefficients) : RingOk.element (v + w) = RingOk.element v + RingOk.element w := by simp only [← RingOk.elementL_apply, map_add]
theorem elt_zero : RingOk.element 0 = 0 := by rw [← RingOk.elementL_apply, map_zero]
theorem elt_single (k : Fin 15360) : RingOk.element (Pi.single k 1) = RingOk.basis k := by
  rw [RingOk.element, sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp), Pi.single_eq_same, one_smul]

theorem red_add (v w : Coefficients) : ringElement (v + w) = ringElement v + ringElement w := by rw [ringElement, elt_add, map_add]; rfl
theorem red_sub (v w : Coefficients) : ringElement (v - w) = ringElement v - ringElement w := by rw [ringElement, RingOk.element_sub, map_sub]; rfl
theorem red_smul (c : ℤ) (v : Coefficients) : ringElement (c • v) = c * ringElement v := by rw [ringElement, RingOk.element_smul, map_mul, map_intCast]; rfl
theorem red_zero : ringElement 0 = 0 := by rw [ringElement, elt_zero, map_zero]
theorem coefs_ofCoefs (c : Fin 15360 → ZMod Q) : coefs (RQ.ofCoefficients c) = c := Function.leftInverse_invFun ofCoefficients_bijective.1 c
theorem ofCoefs_coefs (x : RQ) : RQ.ofCoefficients (coefs x) = x := Function.rightInverse_invFun ofCoefficients_bijective.2 x
theorem coefs_red (v : Coefficients) (k : Fin 15360) : coefs (ringElement v) k = v k := by rw [← ofCoefficients_cast, coefs_ofCoefs]
theorem coefs_injective : Function.Injective coefs := Function.LeftInverse.injective ofCoefs_coefs
theorem coefs_zero : coefs 0 = 0 := funext fun k => by rw [← red_zero, coefs_red]; simp
theorem coefs_mul (d : ℕ) (x : RQ) (k : Fin 15360) : coefs (d * x) k = d * coefs x k := by
  obtain ⟨v, rfl⟩ := ringElement_surjective x
  rw [← Int.cast_natCast (R := RQ) d, ← red_smul, coefs_red, coefs_red]; simp
theorem small_iff {B : ℕ} {x : RQ} : Small B x ↔ ∃ v : Coefficients, (∀ k, |v k| < B) ∧ ringElement v = x := by
  refine ⟨fun h => ?_, fun ⟨v, hv, e⟩ k => under_iff.2 ⟨v k, hv k, by rw [← e, coefs_red]⟩⟩
  choose v hv he using fun k => under_iff.1 (h k)
  exact ⟨v, hv, coefs_injective (funext fun k => by rw [coefs_red, he])⟩
theorem card_RQ : Fintype.card RQ = Q ^ 15360 := by
  rw [← Fintype.card_congr coefficientEquiv, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin]
theorem half_eq : half = unif RQ :=
  ext_mean fun g => by rw [half, mean_map']; exact mean_unif_congr coefficientEquiv g

end Graupel.Proof.Bind
