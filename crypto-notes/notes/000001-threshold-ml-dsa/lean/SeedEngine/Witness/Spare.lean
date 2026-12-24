import SeedEngine.Proof.Spare
import SeedEngine.Witness.Covers
import SeedEngine.Witness.Slots

/-! # Reduced covers and weights across slots: the premises can be met, and controls -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Polynomial Points Proof

/-- A family of keys with the points and slots of `t`, for 25 preparers and nine slots. -/
def wideOn {R : Type} [CommRing R] (t : Spots (Fin 25) (Fin 9) R) (C : Finset (Fin 25)) : Covering (Fin 25) R (Fin 9) :=
  { wideCover C with pts := t.points, slots := t.slots }

/-- **Reduced covers at size.** A Galois ring of characteristic 16 and degree 8 holds points for 25 preparers and nine slots. For
each `n`, its quotient by `2ⁿ` meets the premises on reduced covers with any eight or fewer corrupt preparers, and `2ⁿ` is
zero in it. For `n ≥ 1` the quotient is not the zero ring. -/
theorem reduced_met : ∃ (G : Galois 8) (t : Spots (Fin 25) (Fin 9) G.R), ∀ n : ℕ,
    let ρ := Ideal.Quotient.mk (Ideal.span {(2 : G.R) ^ n})
    Surjective ρ ∧ ρ (2 ^ n) = 0 ∧ (1 ≤ n → ρ 1 ≠ 0) ∧ ∀ C : Finset (Fin 25), #C ≤ 8 → (wideOn (t.map ρ) C).Ok 8 ∧
      (∀ j, ρ (t.points.x j) = (wideOn (t.map ρ) C).pts.x j) ∧ ∀ s, ρ (t.slots.a s) = (wideOn (t.map ρ) C).slots.a s := by
  obtain ⟨s, -⟩ := exists_spots (H := Fin 25) (GaloisField 2 8) (by rw [GaloisField.card 2 8 (by norm_num)]; simp) (0 : Fin 9)
  obtain ⟨G⟩ := exists_galois 8
  refine ⟨G, s.lift G, fun n => ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    fun hn e => ?_, fun C hC => ⟨wide_ok C hC, fun _ => rfl, fun _ => rfl⟩⟩⟩
  have := (G.ker 1).2 ((dvd_pow_self 2 (by omega)).trans (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 e)))
  simp at this

/-- **Control: a slot that is not reduced shows more.** For a hidden piece `z` and a mask `m` below 4, the value `z - m = 3` modulo
16 fixes `z`. Modulo 4 each value fits each `z`. -/
theorem unreduced_shows : (∀ z m : Fin 4, (z.val : ZMod 16) - m.val = 3 → z = 3) ∧
    ∀ (y : ZMod 4) (z : Fin 4), ∃ m : Fin 4, (z.val : ZMod 4) - m.val = y := by decide

variable {H R : Type} [CommRing R] {π : Points H R}

/-- **Control: one weight for two slots.** In each ring other than zero, some errors other than zero in two slots fit degree
`f - 1` at `f + 1` holders for all weights, if both slots take the same weight. -/
theorem one_weight_fits [Nontrivial R] (S : Slots π Bool) {f : ℕ} (T : Finset H) (hT : #T = f + 1) :
    ∃ (p : Bool → H → R) (δ : Bool → R), (∀ s, π.Shares (S.a s) T f (p s) (δ s)) ∧ (∀ s, δ s ≠ 0) ∧
      ∀ χ : R, ∃ g : R[X], g.natDegree ≤ f - 1 ∧ ∀ j ∈ T, g.eval (π.x j) = ∑ s, χ * p s j * Ring.inverse (π.x j - S.a s) := by
  obtain ⟨l, hl⟩ : T.Nonempty := card_pos.1 (by omega)
  have hc : #(T.erase l) = f := by rw [card_erase_of_mem hl]; omega
  let u (z : R) : R := π.phi (π.x l) (T.erase l) z
  let c (s : Bool) : R := (if s then 1 else -1) * (π.x l - S.a s)
  refine ⟨fun s j => c s * u (π.x j), fun s => c s * u (S.a s), fun s => (hc ▸ Shares.phi π _ _ _ _).const_mul _, fun s => ?_,
    fun χ => ⟨0, by simp, fun j hj => ?_⟩⟩
  · refine (IsUnit.mul (IsUnit.mul (by cases s <;> simp) ((S.slot s).symm l)) (IsUnit.prod_iff.2 fun k hk => ?_)).ne_zero
    exact (S.slot s k).mul (π.apart _ _ (mem_erase.1 hk).1.symm).ringInverse
  · by_cases e : j = l
    · subst e
      simp only [Fintype.sum_bool, c, u, π.phi_self (notMem_erase j T), eval_zero, mul_one, mul_assoc,
        Ring.mul_inverse_cancel _ ((S.slot _).symm j)]
      simp
    · simp [u, π.phi_mem _ (mem_erase.2 ⟨e, hj⟩)]

end SeedEngine.Witness
