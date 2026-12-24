import Stateless.Statement.Sessions
import Common.Tools.Ring
import Common.Tools.RingSlots
import Common.Tools.Mean
/-! # Tags: how a check splits, and why a false value rarely passes it

A tag on a set of polynomials adds, for each polynomial `p`, a secret linear map `χ_p` of the claimed value and two masks.
Three facts about tags serve the proof that sessions show true values alone.

* The tag that the verifier expects on any value is the tag that the prover can form from the tags that it stores (the
  item tags and the key tags), plus `χ` applied to the error: the claimed value less the true one.
* If the error is not zero on the tagged polynomials, a uniform `χ` sends it to a given tag with chance `q^-9`.
* For fixed key pieces and item values, the map from the tag keys to `χ`, the key tags and the item tags is a bijection.
  So uniform tag keys give uniform and independent `χ`, key tags and item tags. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-! ## Linearity -/

/-- A product with a ring element is the sum of its coefficients times the products with the monomials. -/
theorem scale_eq_sum_single {S : Type} [CommRing S] {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n S) :
    scale c v = ∑ k, (c k : S) • scale (Pi.single k 1) v := by
  funext i
  simp only [scale, ringMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ≤ i.modNat
  · simp only [he, if_true, Pi.single_apply]
    rw [Finset.sum_eq_single (i.modNat - e)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp only [he, if_false, Pi.single_apply]
    rw [Finset.sum_eq_single (i.modNat - e)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- `χ_p` is additive. -/
theorem applyChi_add (κ : TagKey) (p : Poly) (v w : Fin 256 → Fq) :
    applyChi κ p (v + w) = applyChi κ p v + applyChi κ p w := by
  funext r; simp only [applyChi, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem applyChi_sub (κ : TagKey) (p : Poly) (v w : Fin 256 → Fq) :
    applyChi κ p (v - w) = applyChi κ p v - applyChi κ p w := by
  funext r; simp only [applyChi, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem applyChi_smul (κ : TagKey) (p : Poly) (a : Fq) (v : Fin 256 → Fq) :
    applyChi κ p (a • v) = a • applyChi κ p v := by
  funext r; simp only [applyChi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem applyChi_sum {ι : Type} (s : Finset ι) (κ : TagKey) (p : Poly) (v : ι → Fin 256 → Fq) :
    applyChi κ p (∑ j ∈ s, v j) = ∑ j ∈ s, applyChi κ p (v j) := by
  funext r; simp only [applyChi, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- `polys` of sums with coefficients. -/
theorem sum_smul_polys (a : Fin 256 → Fq) (x : Fin 256 → Vec 5 Fq) (y : Fin 256 → Vec 6 Fq) :
    ∑ k, a k • polys (x k) (y k) = polys (∑ k, a k • x k) (∑ k, a k • y k) := by
  funext p r
  cases p <;> simp [polys, Finset.sum_apply, Pi.smul_apply]

/-- The key part of a challenge is the sum over its coefficients of the key parts of the monomials. -/
theorem keyPart_sum_single (c : Fin 256 → ℤ) (sv : KeyPiece) :
    ∑ k, (c k : Fq) • keyPart (Pi.single k 1) sv = keyPart c sv := by
  unfold keyPart
  rw [sum_smul_polys]
  refine congrArg₂ polys ?_ ?_
  · rw [scale_eq_sum_single c sv.1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  · rw [scale_eq_sum_single c sv.2, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_neg, smul_comm]

/-- The sum over the coefficients of a challenge of the key tags. -/
theorem sum_keyTags (κ : TagKey) (sv : KeyPiece) (c : Fin 256 → ℤ) (p : Poly) :
    ∑ k, (c k : Fq) • keyTags κ sv p k = applyChi κ p (keyPart c sv p) + ∑ k, (c k : Fq) • κ.2.1 p k := by
  simp only [keyTags, smul_add, Finset.sum_add_distrib]
  refine congrArg (fun z => z + ∑ k, (c k : Fq) • κ.2.1 p k) ?_
  rw [← keyPart_sum_single c sv, Finset.sum_apply, applyChi_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, applyChi_smul]

/-- **The expected tag splits.** On any value `v`, the tag that the verifier expects is the tag that the prover forms from
its stored item tags and key tags, plus `χ` of the error `v - (ξ + key part)`. -/
theorem expectedTag_split (κ : TagKey) (l : Dig) (i : Item) (c : Fin 256 → ℤ) (ps : Finset Poly) (v ξ : Polys)
    (sv : KeyPiece) :
    expectedTag κ l i c ps v = ∑ p ∈ ps, (itemTags κ l i ξ p + ∑ k, (c k : Fq) • keyTags κ sv p k) +
      ∑ p ∈ ps, applyChi κ p (v p - (ξ p + keyPart c sv p)) := by
  rw [← Finset.sum_add_distrib]
  unfold expectedTag
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_keyTags, applyChi_sub, applyChi_add]
  simp only [itemTags]
  abel

/-- On the true value, the expected tag is the one that the prover forms from its stored tags. -/
theorem expectedTag_true (κ : TagKey) (l : Dig) (i : Item) (c : Fin 256 → ℤ) (ps : Finset Poly) (v ξ : Polys)
    (sv : KeyPiece) (hv : ∀ p ∈ ps, v p = ξ p + keyPart c sv p) :
    expectedTag κ l i c ps v = ∑ p ∈ ps, (itemTags κ l i ξ p + ∑ k, (c k : Fq) • keyTags κ sv p k) := by
  have h0 : ∑ p ∈ ps, applyChi κ p (v p - (ξ p + keyPart c sv p)) = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [hv p hp, sub_self]; funext r; simp [applyChi]
  rw [expectedTag_split κ l i c ps v ξ sv, h0, add_zero]

/-! ## One false value -/

/-- A tag has `q^9` values. -/
theorem card_tag : Fintype.card Tag = q ^ 9 := by simp [Tag]

/-- **A false value passes rarely.** If the error `e` is not zero on some tagged polynomial, a uniform `χ` sends it to a
given tag `d` with chance at most `q^-9`. -/
theorem false_passes_rarely (ps : Finset Poly) (e : Polys) (he : ∃ p ∈ ps, e p ≠ 0) (d : Tag) :
    mean (unif (Poly → Fin 9 → Fin 256 → Fq)) (fun χ => ind ((∑ p ∈ ps, fun r : Fin 9 => ∑ k, χ p r k * e p k) = d))
      ≤ ((q : ℝ≥0∞) ^ 9)⁻¹ := by
  obtain ⟨p0, hp0, hne⟩ := he
  obtain ⟨k0, hk0⟩ : ∃ k0, e p0 k0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  let S : (Poly → Fin 9 → Fin 256 → Fq) → Tag := fun χ => ∑ p ∈ ps, fun r : Fin 9 => ∑ k, χ p r k * e p k
  let sh : Tag → (Poly → Fin 9 → Fin 256 → Fq) := fun t p r k => if p = p0 ∧ k = k0 then t r else 0
  have hsh : ∀ t, S (sh t) = fun r => t r * e p0 k0 := by
    intro t; funext r
    simp only [S, sh, Finset.sum_apply]
    rw [Finset.sum_eq_single p0]
    · rw [Finset.sum_eq_single k0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun k _ => by simp [hb]
    · intro h; exact absurd hp0 h
  have hS : ∀ χ t, S (χ + sh t) = S χ + S (sh t) := by
    intro χ t; funext r
    simp only [S, Finset.sum_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have step1 : mean (unif (Poly → Fin 9 → Fin 256 → Fq)) (fun χ => ind (S χ = d)) =
      mean (unif Tag) fun t => mean (unif (Poly → Fin 9 → Fin 256 → Fq)) fun χ => ind (S (χ + sh t) = d) := by
    rw [show (fun t => mean (unif (Poly → Fin 9 → Fin 256 → Fq)) fun χ => ind (S (χ + sh t) = d)) =
        fun _ => mean (unif (Poly → Fin 9 → Fin 256 → Fq)) fun χ => ind (S χ = d) from
      funext fun t => mean_unif_equiv (Equiv.addRight (sh t)) (fun χ => ind (S χ = d))]
    rw [mean_const]
  have step2 : ∀ χ, mean (unif Tag) (fun t => ind (S (χ + sh t) = d)) = ((q : ℝ≥0∞) ^ 9)⁻¹ := by
    intro χ
    have e1 : ∀ t, ind (S (χ + sh t) = d) = ind (t = fun r => (d r - S χ r) * (e p0 k0)⁻¹) := by
      intro t
      refine ind_congr ⟨fun h => ?_, fun h => ?_⟩
      · funext r
        have := congrFun h r
        rw [hS, hsh] at this
        simp only [Pi.add_apply] at this
        rw [eq_mul_inv_iff_mul_eq₀ hk0]
        exact eq_sub_of_add_eq' this
      · subst h
        rw [hS, hsh]; funext r
        simp only [Pi.add_apply]
        rw [mul_assoc, inv_mul_cancel₀ hk0, mul_one]
        ring
    simp only [e1]
    rw [mean_ind_eq, PMF.uniformOfFintype_apply, card_tag]
    push_cast; rfl
  show mean (unif (Poly → Fin 9 → Fin 256 → Fq)) (fun χ => ind (S χ = d)) ≤ _
  rw [step1, mean_comm]
  simp only [step2, mean_const]
  exact le_rfl

/-! ## Change of variables -/

/-- The tag of `ξ_p` under the mask of item `i` itself. The item tag that a prover stores for item `i` on `p` is this tag at
`maskAt i p`. -/
def rawTag (κ : TagKey) (l : Dig) (i : Item) (ξ : Polys) : Poly → Tag := fun p => applyChi κ p (ξ p) + κ.2.2 l i p

theorem itemTags_eq_raw (κ : TagKey) (l : Dig) (i : Item) (ξ : Polys) (p : Poly) :
    itemTags κ l i ξ p = rawTag κ l (maskAt i p) ξ p := rfl

/-- The tag keys of one prover, seen through the values that it stores: `χ` for each verifier, the key tags of each
verifier's key piece, and the tags under the mask of each label, verifier, item and polynomial, among them the item tags. For
fixed key pieces `kp` and item values `ξ` this is a bijection, since each of these tags is its mask plus a term that `χ`
fixes. -/
def tagEquiv (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys) :
    (Party → TagKey) ≃
      (Party → Poly → Fin 9 → Fin 256 → Fq) × (Party → Poly → Fin 256 → Tag) × (Dig → Party → Item → Poly → Tag) where
  toFun κ := (fun W => (κ W).1, fun W p k => keyTags (κ W) (kp W) p k, fun l W i p => rawTag (κ W) l i (ξ l W i) p)
  invFun y := fun W => (y.1 W, fun p k => y.2.1 W p k - applyChi (y.1 W, 0, 0) p (keyPart (Pi.single k 1) (kp W) p),
    fun l i p => y.2.2 l W i p - applyChi (y.1 W, 0, 0) p (ξ l W i p))
  left_inv κ := by
    funext W
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext p k
      show applyChi (κ W) p _ + (κ W).2.1 p k - applyChi ((κ W).1, 0, 0) p _ = (κ W).2.1 p k
      exact add_sub_cancel_left _ _
    · funext l i p
      show applyChi (κ W) p _ + (κ W).2.2 l i p - applyChi ((κ W).1, 0, 0) p _ = (κ W).2.2 l i p
      exact add_sub_cancel_left _ _
  right_inv y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext W p k
      show applyChi (y.1 W, 0, 0) p _ + (y.2.1 W p k - applyChi (y.1 W, 0, 0) p _) = y.2.1 W p k
      exact add_sub_cancel _ _
    · funext l W i p
      show applyChi (y.1 W, 0, 0) p _ + (y.2.2 l W i p - applyChi (y.1 W, 0, 0) p _) = y.2.2 l W i p
      exact add_sub_cancel _ _

@[simp] theorem tagEquiv_apply (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys) (κ : Party → TagKey) :
    tagEquiv kp ξ κ =
      (fun W => (κ W).1, fun W p k => keyTags (κ W) (kp W) p k, fun l W i p => rawTag (κ W) l i (ξ l W i) p) := rfl

theorem tagEquiv_fst (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys) (κ : Party → TagKey) :
    (tagEquiv kp ξ κ).1 = fun W => (κ W).1 := rfl
theorem tagEquiv_keyTags (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys) (κ : Party → TagKey) :
    (tagEquiv kp ξ κ).2.1 = fun W p k => keyTags (κ W) (kp W) p k := rfl
theorem tagEquiv_rawTag (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys) (κ : Party → TagKey) :
    (tagEquiv kp ξ κ).2.2 = fun l W i p => rawTag (κ W) l i (ξ l W i) p := rfl

set_option synthInstance.maxSize 2048 in
/-- Uniform tag keys give uniform `χ`, key tags and item tags. -/
theorem unif_map_tagEquiv (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys) :
    (unif (Party → TagKey)).map (tagEquiv kp ξ) = unif _ := unif_map_equiv _

set_option synthInstance.maxSize 2048 in
/-- The same as means: `χ`, the key tags and the item tags are uniform and independent. -/
theorem mean_tagEquiv (kp : Party → KeyPiece) (ξ : Dig → Party → Item → Polys)
    (g : (Party → Poly → Fin 9 → Fin 256 → Fq) × (Party → Poly → Fin 256 → Tag) × (Dig → Party → Item → Poly → Tag) →
      ℝ≥0∞) :
    mean (unif (Party → TagKey)) (fun κ => g (tagEquiv kp ξ κ)) =
      mean (unif _) fun χ => mean (unif _) fun U => mean (unif _) fun Hd => g (χ, U, Hd) := by
  rw [mean_unif_congr (tagEquiv kp ξ) g, mean_unif_prod]
  exact congrArg (mean (unif _)) (funext fun χ => mean_unif_prod fun b => g (χ, b))
end Stateless.Sessions
