import Sylvanite.Spec.Lemmas.Math.Ring.Params
import Sylvanite.Proof.Math.Ring.Basic
import Sylvanite.Spec.Protocol
import Sylvanite.Proof.Math.Privacy.Defs
/-! Facts about `t`, `π` and `χ` for any parameter set. -/
namespace Sylvanite.Params
variable (P : Params)

theorem l_mul_g : P.l * P.g = P.p - 1 := by have := P.hlg; omega

theorem g_ne_zero : P.g ≠ 0 := right_ne_zero_of_mul P.l_mul_g_ne_zero
/-- `χ` as a homomorphism. -/
def chiHom : P.F →*₀ P.F := powMonoidWithZeroHom P.g_ne_zero

theorem chi_eq_chiHom (z : P.F) : P.chi z = P.chiHom z := rfl

@[simp] theorem chi_zero : P.chi 0 = 0 := map_zero P.chiHom
@[simp] theorem chi_one : P.chi 1 = 1 := map_one P.chiHom
theorem chi_mul (a b : P.F) : P.chi (a * b) = P.chi a * P.chi b := map_mul P.chiHom a b
theorem chi_div (a b : P.F) : P.chi (a / b) = P.chi a / P.chi b := map_div₀ P.chiHom a b
theorem chi_pow (a : P.F) (n : ℕ) : P.chi (a ^ n) = P.chi a ^ n := map_pow P.chiHom a n
theorem chi_prod {ι : Type} (s : Finset ι) (f : ι → P.F) :
    P.chi (∏ i ∈ s, f i) = ∏ i ∈ s, P.chi (f i) := map_prod P.chiHom f s

@[simp] theorem chi_eq_zero_iff (z : P.F) : P.chi z = 0 ↔ z = 0 := pow_eq_zero_iff P.g_ne_zero

theorem chi_fold (z : Fin P.nChk → P.F) (γ : Fin P.nGrp) :
    P.chi (P.fold z γ) = P.fold (fun j => P.chi (z j)) γ := by
  simp only [fold, chi_prod, chi_pow]

theorem fold_mul (a b : Fin P.nChk → P.F) (γ : Fin P.nGrp) :
    P.fold (fun j => a j * b j) γ = P.fold a γ * P.fold b γ := by
  simp only [fold, mul_pow, Finset.prod_mul_distrib]

theorem chi_pow_l {z : P.F} (hz : z ≠ 0) : P.chi z ^ P.l = 1 := by
  rw [chi, ← pow_mul, mul_comm, l_mul_g]; exact ZMod.pow_card_sub_one_eq_one hz

theorem ne_zero_of_pow_l {y : P.F} (hy : y ^ P.l = 1) : y ≠ 0 := fun h => by
  simp [h, P.l_ne_zero] at hy

/-- There are `l` roots of unity of order dividing `l`. -/
theorem card_rootsOfUnity : Nat.card (rootsOfUnity P.l P.F) = P.l := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_monoid_generator (α := P.Fˣ)
  have ho : orderOf ζ = P.l * P.g := by
    rw [orderOf_eq_card_of_forall_mem_powers hζ, Nat.card_eq_fintype_card, ZMod.card_units,
      l_mul_g]
  have h : IsPrimitiveRoot (ζ ^ P.g) P.l :=
    (IsPrimitiveRoot.orderOf ζ).pow (ho ▸ Nat.pos_of_ne_zero P.l_mul_g_ne_zero)
      (by rw [ho, mul_comm])
  exact h.card_rootsOfUnity'

/-! ### Slots -/

theorem slots_add (a b : Fin P.G → Fin P.m → P.Rz) (j : P.Slot) :
    P.slots (fun γ i => a γ i + b γ i) j = P.slots a j + P.slots b j := by
  simp only [slots, Neg.slot_add, map_add]

theorem slots_incl_mul (c : P.Rd) (a : Fin P.G → Fin P.m → P.Rz) (j : P.Slot) :
    P.slots (fun γ i => P.incl c * a γ i) j = P.pi c * P.slots a j := by
  simp only [slots, incl, Neg.slot_incl_mul, map_mul]

theorem slots_tz_mul (a : Fin P.G → Fin P.m → P.Rz) (j : P.Slot) :
    P.slots (fun γ i => P.tz * a γ i) j = 0 := by
  simp only [tz, slots_incl_mul, pi_t, zero_mul]

end Sylvanite.Params
