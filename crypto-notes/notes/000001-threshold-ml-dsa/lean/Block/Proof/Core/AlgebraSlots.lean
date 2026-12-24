import Block.Proof.Core.AlgebraGroup
import Common.Tools.Ring
/-! # Slots modulo `P`: products become products, and the slots fix the vector -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Finset Classical Function
open Negacyclic (divNat_pair modNat_pair pair_div_mod shift_pow)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {n : ℕ}

/-- Root `k` of `X^256 + 1` modulo `P`. -/
def slotRoot (k : Fin 256) : Fp := ((7 : Fp) ^ ((Moulin.P - 1) / 512)) ^ (2 * k.val + 1)
theorem psi_pow : ((7 : Fp) ^ ((Moulin.P - 1) / 512)) ^ 256 = -1 := by
  rw [← pow_mul]
  show (7 : ZMod 16476570255361) ^ 8238285127680 = -1
  reduce_mod_char
theorem slotRoot_pow (k : Fin 256) : slotRoot k ^ 256 = -1 := by
  rw [slotRoot, ← pow_mul, mul_comm, pow_mul, psi_pow]
  exact Odd.neg_one_pow ⟨k, rfl⟩
theorem root_injective {ψ : Fp} (hψ : ψ ^ 256 = -1) : Injective fun k : Fin 256 => ψ ^ (2 * k.val + 1) := fun i j h => by
  have o := orderOf_eq_prime_pow (p := 2) (n := 8) (x := ψ)
    (by rw [show 2 ^ 8 = 256 from rfl, hψ]; decide +kernel)
    (by rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, hψ]; simp)
  have hp : IsPrimitiveRoot ψ (2 ^ (8 + 1)) := o ▸ IsPrimitiveRoot.orderOf ψ
  have := hp.pow_inj (i := 2 * (i : ℕ) + 1) (j := 2 * (j : ℕ) + 1) (by omega) (by omega) h
  exact Fin.ext (by omega)
theorem slotRoot_injective : Injective slotRoot := root_injective psi_pow
theorem slot_eq (a : Fin 256 → Fp) (k : Fin 256) : slot a k = ∑ i, a i * slotRoot k ^ (i : ℕ) :=
  sum_congr rfl fun i _ => by rw [pow_mul, mul_comm]; rfl
theorem slot_add (a b : Fin 256 → Fp) (k : Fin 256) : slot (fun i => a i + b i) k = slot a k + slot b k := by
  simp only [slot_eq, add_mul, sum_add_distrib]
theorem slot_sum {ι : Type} (s : Finset ι) (f : ι → Fin 256 → Fp) (k : Fin 256) :
    slot (fun i => ∑ j ∈ s, f j i) k = ∑ j ∈ s, slot (f j) k := by
  simp only [slot_eq, sum_mul]; exact sum_comm
theorem slot_ringMul (a : Fin 256 → Fp) (v : Vec n Fp) (j : Fin n) (k : Fin 256) :
    slot (fun i => ringMul a v j i) k = slot a k * slotOf v j k := by
  simp only [slotOf, slot_eq, ringMul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 =>
    a m * slotRoot k ^ (m : ℕ) * (v (finProdFinEquiv (j, e)) * slotRoot k ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_right_comm, shift_pow (slotRoot_pow k)]
  ring
theorem slot_injective : Injective slot := fun a b h => by
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero slotRoot_injective fun i => ?_
  have hi := congrFun h i
  simp only [slot_eq] at hi
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.2 hi
theorem slotsAt_injective : Injective slotsAt := fun t t' h => funext fun c => by
  obtain ⟨⟨j, e⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 256)).surjective c
  obtain ⟨⟨g, a⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 3)).surjective j
  refine congrFun (slot_injective (a₁ := fun i => t (finProdFinEquiv (finProdFinEquiv (g, a), i)))
    (a₂ := fun i => t' (finProdFinEquiv (finProdFinEquiv (g, a), i))) (funext fun k => ?_)) e
  exact congrFun (coords.symm.injective (congrFun h (k, g))) a
theorem slotsAt_eq_iff {t t' : Vec 6 Fp} : (∀ g, slotsAt t g - slotsAt t' g = 0) ↔ t = t' :=
  ⟨fun h => slotsAt_injective (funext fun g => sub_eq_zero.1 (h g)), fun h g => by rw [h, sub_self]⟩
/-- A slot of the masked `t`, from the slots of its parts. -/
theorem slotOf_maskedImage (A : Mat) (s : Pair) (κ : QuotientMask) (j : Fin 6) (k : Fin 256) :
    slotOf (maskedImage A s κ) j k = ∑ c, slot (fun i => ((A j c i).valMinAbs : ℤ)) k * slotOf (modP s).1 c k +
      slotOf (n := 6) (fun k => (modP s).2 k + q * (κ k).val) j k := by
  simp only [← slot_ringMul]
  rw [← slot_sum, slotOf, slotOf, ← slot_add]
  refine congrArg (slot · k) (funext fun i => ?_)
  simp only [maskedImage, divNat_pair, modNat_pair, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, cast_ringMul,
    add_assoc]
  rfl
/-- The rows for `t~` open its slots. -/
theorem sum_slots (u : Fin 5 → Fin 3 → Fp) (x : Fin 5 → Fp) (y : Fin 3 → Fp) :
    ∑ k, Sum.elim (fun c => coords.symm (u c)) basis k * (el ∘ Sum.elim x y) k = coords.symm fun a => ∑ c, u c a * x c + y a :=
  coords.injective (funext fun a => by
    rw [LinearEquiv.apply_symm_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, mul_el, map_add, map_sum, map_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, LinearEquiv.apply_symm_apply, coords_basis, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
    simp only [mul_comm])
theorem sum_tilde (A : Mat) (s : Pair) (κ : QuotientMask) (t : Vec 6 Fp) (g : Fin 256 × Fin 2) :
    ∑ k, (tildeClaim A t g).a k * (el ∘ Sum.elim (slotOf (modP s).1 · g.1) fun a =>
      slotOf (n := 6) (fun k => (modP s).2 k + q * (κ k).val) (finProdFinEquiv (g.2, a)) g.1) k =
      slotsAt (maskedImage A s κ) g := by
  rw [slotsAt, tildeClaim, sum_slots]
  simp only [slotOf_maskedImage]
end Block
