import Pingo.Seeds.Proof.Sharing

/-! # Shared values: the numbers of the design, and what fails with `T = 2 f` -/
noncomputable section
namespace Pingo.Seeds.Witness
open Finset Function Classical Common Pingo Pingo.Seeds

/-- The places of the design: the signer of rank `j`, counted from 0, has the point `j + 1` modulo the prime. -/
def places (T : ℕ) (h : T < prime) : Places T (ZMod prime) where
  x j := (j.val + 1 : ℕ)
  inj a b e := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  ne j e := absurd (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)

/-- The places of the largest row, 17 signers. -/
def seventeen : Places 17 (ZMod prime) := places 17 (by norm_num)

/-- **The largest row.** With 17 signers and `f = 8` a value known to a signer has 12,870 pieces. One of them is hidden from eight
corrupt signers, and nine from seven. -/
theorem row_counts (i : Fin 17) : #{U : Sets 17 8 | i ∉ U.1} = 12870 ∧
    (∀ C : Finset (Fin 17), #C = 8 → i ∉ C → #{U : Sets 17 8 | Hidden C U ∧ i ∉ U.1} = 1) ∧
    ∀ C : Finset (Fin 17), #C = 7 → i ∉ C → #{U : Sets 17 8 | Hidden C U ∧ i ∉ U.1} = 9 := by
  refine ⟨(Proof.hiddenCount 17 8 i).1.trans (by decide), fun C h hi => ?_, fun C h hi => ?_⟩
  · rw [Proof.card_hidden C h.le hi, h]; decide
  · rw [Proof.card_hidden C (by omega) hi, h]; decide

variable {T f : ℕ} {F : Type} [Field F]

/-- A finite field with more than `T` elements has places for `T` signers. -/
theorem places_exist [Fintype F] (h : T < Fintype.card F) : Nonempty (Places T F) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin T) (β := {x : F // x ≠ 0})
    (by rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
  exact ⟨⟨fun j => e j, Subtype.val_injective.comp e.injective, fun j => (e j).2⟩⟩

/-- The field of 256 elements has places for 17 signers. -/
theorem places_byte : Nonempty (Places 17 (GaloisField 2 8)) := by
  letI := Fintype.ofFinite (GaloisField 2 8)
  exact places_exist (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]; norm_num)

/-- **Control: with `d` points or fewer a sharing of degree `d` is void.** Any points share any value. -/
theorem shares_void (π : Places T F) (S : Finset (Fin T)) (d : ℕ) (h : #S ≤ d) (y : Fin T → F) (v : F) :
    π.Shares S d y v := by
  have inj : Set.InjOn (fun o : Option (Fin T) => o.elim 0 π.x) (insertNone S) := by
    rintro (_ | a) - (_ | b) - e
    · rfl
    · exact absurd e.symm (π.ne b)
    · exact absurd e (π.ne a)
    · exact congrArg some (π.inj e)
  refine ⟨Lagrange.interpolate (insertNone S) (fun o => o.elim 0 π.x) fun o => o.elim v y, ?_,
    Lagrange.eval_interpolate_at_node _ inj none_mem_insertNone,
    fun j hj => Lagrange.eval_interpolate_at_node _ inj (some_mem_insertNone.2 hj)⟩
  refine (Lagrange.degree_interpolate_le _ inj).trans ?_
  rw [card_insertNone]
  exact_mod_cast h

lemma point_single (π : Places T F) {U : Sets T f} {j : Fin T} (h : j ∈ U.1) : π.point (Pi.single U 1) j = 0 := by
  rw [Proof.point_congr π (p' := 0) fun U' hU => Pi.single_eq_of_ne (by rintro rfl; exact hU h) _]
  simp [Places.point]

lemma value_single (U : Sets T f) : value (Pi.single U (1 : F)) = 1 := by simp [value]

/-- **Control: products fail with `T = 2 f`**, in each field and at any places. Two values from seeds are both 1, and the
weighted products of their points sum to 0. -/
theorem products_fail (π : Places (2 * f) F) : ∃ p p' : Sets (2 * f) f → F,
    value p = 1 ∧ value p' = 1 ∧ ∑ j, π.weight j * (π.point p j * π.point p' j) = 0 := by
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * f)))) (n := f) (by simp; omega)
  have hc : #Uᶜ = f := by rw [card_compl, Fintype.card_fin]; omega
  refine ⟨Pi.single ⟨U, hU⟩ 1, Pi.single ⟨Uᶜ, hc⟩ 1, value_single _, value_single _, sum_eq_zero fun j _ => ?_⟩
  by_cases h : j ∈ U
  · rw [point_single π (U := ⟨U, hU⟩) h, zero_mul, mul_zero]
  · rw [point_single π (U := ⟨Uᶜ, hc⟩) (mem_compl.2 h), mul_zero, mul_zero]

/-- **Control: the parts miss the key with `T = 2 f`.** The check value is 1 and the blind is 1, and yet the parts of all signers
sum to the bare key, whatever it is, so a false score passes. -/
theorem parts_fail (π : Places (2 * f) F) (hf : 0 < f) : ∃ (blind : Sets (2 * f) f → F) (d : Fin (2 * f) → F),
    value blind = 1 ∧ π.Shares univ f d 1 ∧ ∀ i key pad, ∑ j, part π i key blind pad j (d j) = value (without i key) := by
  obtain ⟨p, p', a, b, c⟩ := products_fail π
  refine ⟨p, π.point p', a, b ▸ Proof.shares_point π p', fun i key pad => ?_⟩
  simp only [part, mul_add, sum_add_distrib, Proof.sum_pads, c, add_zero]
  exact Proof.shares_weight (Proof.shares_point π _) (by omega)

/-- **Control: with `T = 2 f` some set seed has corrupt holders only.** -/
theorem holders_fail (f : ℕ) : ∃ (C : Finset (Fin (2 * f))) (U : Sets (2 * f) f), #C = f ∧ group (.refl _) U ⊆ C := by
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * f)))) (n := f) (by simp; omega)
  exact ⟨Uᶜ, ⟨U, hU⟩, by rw [card_compl, Fintype.card_fin]; omega, by simp [group]⟩

/-- **Control: `f` points do not fix the polynomial.** False coefficients pass at all places of any set of `f` signers. -/
theorem fixes_fail (π : Places T F) (p : Sets T f → F) (U : Sets T f) :
    ∃ a, a ≠ coeffs π p ∧ ∀ j ∈ U.1, Passes π a j (π.point p j) := by
  refine ⟨coeffs π (update p U (p U + 1)), fun e => ?_, fun j hj => ?_⟩
  · have := congrFun e 0
    rw [Proof.coeffs_zero, Proof.coeffs_zero, Proof.value_update] at this
    conv_rhs at this => rw [← update_eq_self U p, Proof.value_update]
    simpa using add_left_cancel this
  · rw [← Proof.point_update π p (p U + 1) hj]
    exact (Proof.fixes T f F π _).1 j

end Pingo.Seeds.Witness
