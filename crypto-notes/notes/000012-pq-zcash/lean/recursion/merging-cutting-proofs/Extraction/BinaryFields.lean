import MainLines.SlotSoundness
/-! The binary fields K ⊇ K' meet the hypotheses on bin and the dual basis; the error locator. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace TapeTheorems.NodeRounds
variable {B K' K : Type} [Field B] [Field K'] [Field K] [Fintype K'] [Fintype K] [Algebra (ZMod 2) K]
open IntermediateField in
/-- For θ in K minus K', every γ is the value at θ of a binary polynomial of degree below 128. -/
theorem bin_exists (hK : Module.finrank (ZMod 2) K = 128) (hK' : Fintype.card K' = 2 ^ 64) (φ : K' →+* K) {θ : K}
    (hθ : θ ∉ Set.range φ) (γ : K) : ∃ p : (ZMod 2)[X], p.natDegree ≤ 127 ∧ aeval θ p = γ := by
  have int : IsIntegral (ZMod 2) θ := Algebra.IsIntegral.isIntegral θ
  have ne : θ ^ 2 ^ 64 ≠ θ := fun e => hθ (by
    have p0 := FiniteField.X_pow_card_sub_X_ne_zero K (p := 2 ^ 64) (by norm_num)
    have := eq_of_subset_of_card_le (s := univ.image φ) (t := (X ^ 2 ^ 64 - X : K[X]).roots.toFinset) (fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots p0, IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, ← hK', FiniteField.pow_card, sub_self])
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (by
        rw [FiniteField.X_pow_card_sub_X_natDegree_eq K (by norm_num), card_image_of_injective _ φ.injective, card_univ, hK'])))
    obtain ⟨a, -, ha⟩ := mem_image.mp (this.ge (show θ ∈ _ by
      rw [Multiset.mem_toFinset, mem_roots p0, IsRoot, eval_sub, eval_pow, eval_X, e, sub_self]))
    exact ⟨a, ha⟩)
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 7)).mp (hK ▸ minpoly.degree_dvd int : _ ∣ 128)
  have d : (minpoly (ZMod 2) θ).natDegree = 128 := by
    refine (Nat.lt_or_eq_of_le hi).elim (fun lt => absurd ?_ ne) fun h => by rw [e, h]; norm_num
    haveI : Fintype (ZMod 2)⟮θ⟯ := Fintype.ofFinite _
    have := congrArg Subtype.val (FiniteField.pow_card_pow (2 ^ (6 - i)) (AdjoinSimple.gen (ZMod 2) θ))
    rwa [Module.card_eq_pow_finrank (K := ZMod 2), adjoin.finrank int, e, ZMod.card, ← pow_mul, ← pow_add,
      show i + (6 - i) = 6 by omega] at this
  obtain ⟨p, h1, h2⟩ := (adjoin.powerBasis int).exists_eq_aeval
    ⟨γ, ((Field.primitive_element_iff_minpoly_natDegree_eq _ θ).mpr (d.trans hK.symm)).ge mem_top⟩
  exact ⟨p, by rw [adjoin.powerBasis_dim, d] at h1; omega, (AdjoinSimple.coe_aeval_gen_apply _ θ p).symm.trans
    (congrArg Subtype.val h2).symm⟩
theorem dual_exists {F J : Type} [Field F] [Algebra F B] [Fintype J] [FiniteDimensional F B] [Algebra.IsSeparable F B]
    (β : Module.Basis J F B) (j j' : J) : Algebra.trace F B (β.traceDual j * β j') = if j' = j then 1 else 0 := by
  simp [Module.Basis.trace_traceDual_mul]

variable {I ι : Type}
/-- D u_i = P_i at the points z p, p in S, with degrees raised to d. -/
def Sol (k d : ℕ) (z : ι → B) (u : I → ι → B) (S : Finset ι) (D : B[X]) (P : I → B[X]) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ d ∧ ∀ i, (P i).natDegree < k + d ∧ ∀ p ∈ S, D.eval (z p) * u i p = (P i).eval (z p)
/-- The pairs on G are clean, at most e others, and G has k + 2r + e points (v - e, for 2e ≤ v - k - 2r): the raised
system has a solution, and every solution gives the same fractions. -/
theorem locator {k r e : ℕ} {z : ι → B} (hz : Function.Injective z) {u : I → ι → B} {G V : Finset ι} {D : B[X]}
    {P : I → B[X]} (h : Sol k r z u G D P) (sub : G ⊆ V) (few : #V ≤ #G + e) (room : k + 2 * r + e ≤ #G) :
    (∃ D' P', Sol k (r + e) z u V D' P') ∧ ∀ D' P', Sol k (r + e) z u V D' P' → ∀ i, D * P' i = D' * P i := by
  obtain ⟨h0, h1, h2⟩ := h
  replace few : #(V \ G) ≤ e := by have := card_sdiff_add_card_eq_card sub; omega
  have hd : (∏ x ∈ V \ G, (X - C (z x) : B[X])).natDegree ≤ e := (natDegree_prod_le _ _).trans (by simpa using few)
  refine ⟨⟨D * ∏ x ∈ V \ G, (X - C (z x)), fun i => P i * ∏ x ∈ V \ G, (X - C (z x)), mul_ne_zero h0 (monic_prod_of_monic _ _
    fun x _ => monic_X_sub_C _).ne_zero, natDegree_mul_le.trans (add_le_add h1 hd), fun i => ⟨natDegree_mul_le.trans_lt (by
      have := (h2 i).1; omega), fun x hx => ?_⟩⟩, fun D' P' h' i => eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun p : G => z p) (hz.comp Subtype.val_injective) (fun x => ?_) ?_⟩
  · by_cases g : x ∈ G
    · simp only [eval_mul, ← (h2 i).2 x g]; ring
    · rw [eval_mul, eval_mul, eval_prod, prod_eq_zero (mem_sdiff.mpr ⟨hx, g⟩) (by simp), mul_zero, zero_mul, mul_zero]
  · simp only [eval_mul, ← (h2 i).2 x x.2, ← (h'.2.2 i).2 x (sub x.2)]; ring
  · have := (h2 i).1; have := (h'.2.2 i).1; have := h'.2.1
    rw [Fintype.card_coe]
    exact max_lt (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega))
end TapeTheorems.NodeRounds
