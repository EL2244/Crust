import Graupel.Proof.BindRoots
import Graupel.Proof.RangeNum
import Graupel.Reshare.Statement.Sharing
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range Polynomial

instance (i : Fin 6) : Fact (primes i).Prime := ⟨primes_prime i⟩
instance (i : Fin 6) : NeZero ((39424 : ℕ) : ZMod (primes i)) :=
  ⟨fun h => absurd ((ZMod.natCast_eq_zero_iff _ _).1 h) ((by decide +kernel : ∀ i, ¬ primes i ∣ 39424) i)⟩
theorem exists_root (i : Fin 6) : ∃ r : ZMod (primes i), IsPrimitiveRoot r 39424 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (primes i))ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨c, hc⟩ := (by decide +kernel : ∀ i, 39424 ∣ primes i - 1) i
  have h1 : IsPrimitiveRoot (g : ZMod (primes i)) (primes i - 1) := IsPrimitiveRoot.coe_units_iff.2 (hg ▸ IsPrimitiveRoot.orderOf g)
  exact ⟨_, h1.pow (by have := (primes_prime i).two_le; omega) (hc.trans (mul_comm _ _))⟩
theorem Q6_cast (i : Fin 6) : (Q : ZMod (primes i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem _ (mem_univ i))
def slotEquiv (i : Fin 6) : Slot i ≃ (RingOk →+* ZMod (primes i)) where
  toFun φ := φ.comp (Ideal.Quotient.mk _)
  invFun ψ := Ideal.Quotient.lift _ ψ fun a ha => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, Q6_cast, zero_mul]
  left_inv _ := Ideal.Quotient.ringHom_ext rfl
  right_inv _ := rfl
instance (i : Fin 6) : Fintype (Slot i) := Fintype.ofEquiv _ (slotEquiv i).symm
theorem card_slot (i : Fin 6) : Fintype.card (Slot i) = 15360 := by
  obtain ⟨r, hr⟩ := exists_root i
  rw [Fintype.card_congr (slotEquiv i), card_hom hr]
theorem mem_of_homs (i : Fin 6) (y : RingOk) (h : ∀ ψ : RingOk →+* ZMod (primes i), ψ y = 0) : y ∈ Ideal.span {(primes i : RingOk)} := by
  obtain ⟨f, hf, rfl⟩ := RingOk.power.exists_eq_aeval y
  obtain ⟨r, hr⟩ := exists_root i
  have h0 : f.map (Int.castRingHom (ZMod (primes i))) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (primitiveRoots 39424 (ZMod (primes i))) (fun x hx => ?_) ?_
    · have := h (homEquiv.symm ⟨x, hx⟩)
      have e : (homEquiv.symm ⟨x, hx⟩ : RingOk →+* ZMod (primes i)) RingOk.power.gen = x := by
        rw [RingOk.power_gen, ← homEquiv_apply, Equiv.apply_symm_apply]
      rw [aeval_def, hom_eval₂, e] at this
      rw [eval_map, ← this]
      exact congrArg (eval₂ · x f) (RingHom.ext_int _ _)
    · rw [hr.card_primitiveRoots, RingOk.totient_eq, ← RingOk.power_dim]; exact lt_of_le_of_lt natDegree_map_le hf
  obtain ⟨g, rfl⟩ : C (primes i : ℤ) ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun k =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congrArg (coeff · k) h0)
  rw [map_mul, aeval_C, map_natCast]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
theorem eq_zero_of_slots (x : RQ) (h : ∀ i (φ : Slot i), φ x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := ringElement_surjective x
  refine Ideal.Quotient.eq_zero_iff_mem.2 ((RingOk.element_mem_span _ _).2 fun k => ?_)
  rw [Q, Nat.cast_prod]
  refine Fintype.prod_dvd_of_coprime (fun i j hij => Nat.isCoprime_iff_coprime.2
    ((Nat.coprime_primes (primes_prime i) (primes_prime j)).2 fun e => hij (modulus.2.2.2.1 e))) fun i => ?_
  exact (RingOk.element_mem_span _ _).1 (mem_of_homs i _ fun ψ => h i ((slotEquiv i).symm ψ)) k
theorem isUnit_iff_slots (x : RQ) : IsUnit x ↔ ∀ i (φ : Slot i), φ x ≠ 0 := by
  refine ⟨fun h i φ => (h.map φ).ne_zero, fun h => isUnit_iff_mem_nonZeroDivisors_of_finite.2 ?_⟩
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => eq_zero_of_slots y fun i φ => ?_
  have := congrArg φ hy
  rw [map_mul, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (h i φ)
theorem isUnit_nat {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 64) : IsUnit (d : RQ) := (isUnit_iff_slots _).2 fun i φ h => by
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd h1 h
  have := (by decide +kernel : ∀ i, 256 < primes i) i
  omega

end Graupel.Proof.Bind
