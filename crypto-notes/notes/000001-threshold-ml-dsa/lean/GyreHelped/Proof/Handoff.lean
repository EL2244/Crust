import GyreHelped.Proof.HandoffTools
/-! # The packed hand-off: Correct, Packed and Levels

**Correct** is Lagrange interpolation: the sum of the coordinator's share and the signers' shares is the interpolation of the
senders' points, since each stream is subtracted in a message and added in a signer's share. **Packed** and **Levels** say
that a map of a uniform draw is uniform; each shift of the values at the helpers is met by adding a polynomial that takes
those values there (and zero at the lanes, for Packed), which exists since the points are distinct and few enough. -/
noncomputable section
namespace GyreHelped.Handoff
open Classical Finset Function Common
open scoped BigOperators ENNReal Polynomial

/-- The coordinator's share and the signers' shares add up to the value of the polynomial at the lane, for a polynomial of
degree below the number of senders. -/
theorem shares_sum {m k T n : ℕ} (P : Points m k) (H' : Finset (Fin m)) (c : Fin n → Fq) (r : Fin m → Fin T → Fq)
    (hn : n ≤ H'.card) (s : Fin k) :
    coordShare P H' (message (fun a => evalAt c (P.helper a)) r) s + ∑ j, signerShare P H' r j s =
      evalAt c (P.lane s) := by
  have hp : (toPoly c).degree < H'.card := lt_of_lt_of_le (degree_toPoly_lt c) (by exact_mod_cast hn)
  simp only [coordShare, signerShare, message]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have e : ∀ a ∈ H', lagrange P H' s a * (evalAt c (P.helper a) - ∑ j, r a j) + ∑ j, lagrange P H' s a * r a j =
      lagrange P H' s a * (toPoly c).eval (P.helper a) := by
    intro a _
    rw [← Finset.mul_sum, evalAt_eq_eval]
    ring
  rw [Finset.sum_congr rfl e, lagrange_sum P H' _ hp s, evalAt_eq_eval]

/-- **Correct** (the claim of `GyreHelped.Handoff.Correct`). -/
theorem correct : Correct := fun _ _ _ _ P H' c r hn s => shares_sum P H' c r hn s

/-- **Levels.** A key shared as `K + Z r`, with `r` uniform of degree below `h`, is uniform at `h` helper points or fewer. -/
theorem levels : Levels := by
  intro m h n helper Z K Hc hinj hZ hcard
  apply map_unif_eq_unif
  intro t
  have hx : Injective (fun a : Hc => helper a) := fun a b e => Subtype.ext (hinj e)
  obtain ⟨r0, hr0⟩ := exists_coeffs (n := h) (fun a : Hc => helper a) hx (by simpa using hcard)
    (fun a => t a / evalAt Z (helper a))
  refine ⟨Equiv.addRight r0, fun r => ?_⟩
  funext a
  have hz := hZ a
  simp only [Equiv.coe_addRight, Pi.add_apply, evalAt_add, hr0]
  field_simp
  ring

/-- **Packed.** A uniform polynomial through given lane values is uniform at `d + 1 - k` helper points or fewer. -/
theorem packed_law : Packed := by
  intro m k d P Hc ℓ hcard
  let pts : Fin k ⊕ Hc → Fq := Sum.elim P.lane (fun a => P.helper a)
  have hpts : Injective pts := by
    rintro (s | a) (s' | a') h <;> simp only [pts, Sum.elim_inl, Sum.elim_inr] at h
    · rw [P.lane_inj h]
    · exact absurd h.symm (P.apart _ _)
    · exact absurd h (P.apart _ _)
    · exact congrArg Sum.inr (Subtype.ext (P.helper_inj h))
  have hι : Fintype.card (Fin k ⊕ Hc) ≤ d + 1 := by simp; omega
  have : Nonempty {c : Fin (d + 1) → Fq // ∀ s, evalAt c (P.lane s) = ℓ s} := by
    obtain ⟨c, hc⟩ := exists_coeffs pts hpts hι (Sum.elim ℓ 0)
    exact ⟨⟨c, fun s => by simpa [pts] using hc (Sum.inl s)⟩⟩
  rw [packed, given_unif_eq, PMF.map_comp, PMF.map_comp]
  apply map_unif_eq_unif
  intro t
  obtain ⟨c0, hc0⟩ := exists_coeffs pts hpts hι (Sum.elim 0 t)
  have hl : ∀ s, evalAt c0 (P.lane s) = 0 := fun s => by simpa [pts] using hc0 (Sum.inl s)
  have hh : ∀ a : Hc, evalAt c0 (P.helper a) = t a := fun a => by simpa [pts] using hc0 (Sum.inr a)
  refine ⟨⟨fun c => ⟨c.1 + c0, fun s => by rw [evalAt_add, c.2, hl, add_zero]⟩,
    fun c => ⟨c.1 - c0, fun s => by rw [evalAt_sub, c.2, hl, sub_zero]⟩,
    fun c => Subtype.ext (add_sub_cancel_right _ _), fun c => Subtype.ext (sub_add_cancel _ _)⟩, fun c => ?_⟩
  funext a
  simp [Function.comp, evalAt_add, hh]

/-- **Levels, all at once.** Each level has its own uniform `r`, so every shift of the values at the corrupt helpers, level by
level, is met by adding to each `r` a polynomial that takes the needed values there. -/
theorem levels_all : LevelsAll := by
  intro M h n ι _ helper Z K Hc hinj hZ hcard
  apply map_unif_eq_unif
  intro t
  have hx : Injective (fun a : Hc => helper a) := fun a b e => Subtype.ext (hinj e)
  have ex : ∀ l, ∃ c : Fin h → Fq, ∀ a : Hc, evalAt c (helper a) = t (l, a) / evalAt (Z l) (helper a) :=
    fun l => exists_coeffs (n := h) (fun a : Hc => helper a) hx (by simpa using hcard) _
  choose r0 hr0 using ex
  refine ⟨Equiv.addRight r0, fun r => ?_⟩
  funext p
  have hz := hZ p.1 p.2
  simp only [Equiv.coe_addRight, Pi.add_apply, evalAt_add, hr0]
  field_simp
  ring

/-- **Overlap.** Two sets of senders of more than `(M + h)/2` members each meet in more than `h` helpers, so not all of
them are corrupt. -/
theorem overlap : Overlap := by
  intro M h H₁ H₂ Hc hc h₁ h₂
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hsub : H₁ ∩ H₂ ⊆ Hc := fun a ha => hno a ha
  have hle := Finset.card_le_card hsub
  have hu := Finset.card_union_add_card_inter H₁ H₂
  have hM : (H₁ ∪ H₂).card ≤ M := by simpa using Finset.card_le_univ (H₁ ∪ H₂)
  omega

end GyreHelped.Handoff
