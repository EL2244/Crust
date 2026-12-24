import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
Counting and polynomial lemmas for the zero knowledge of tail B.
-/
open Polynomial ENNReal
namespace Sylvanite.Nizk.TailBZk

theorem Pr_U_card {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) :
    Pr (U α) p = (Nat.card {a // p a} : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, Nat.card_eq_fintype_card]
  congr!

/-- If the maps `Φ u` send `A` injectively into disjoint parts of `B`, then `A` is at least
`|I|` times rarer than `B`. -/
theorem Pr_le_of_copies {α I : Type} [Fintype α] [Nonempty α] [Fintype I] [Nonempty I]
    {A B : α → Prop} (Φ : I → α → α) (hinj : ∀ u, Function.Injective (Φ u))
    (hB : ∀ u a, A a → B (Φ u a))
    (hsep : ∀ u u' a a', A a → A a' → Φ u a = Φ u' a' → u = u') :
    Pr (U α) A ≤ (Fintype.card I : ℝ≥0∞)⁻¹ * Pr (U α) B := by
  have h : Nat.card (I × {a // A a}) ≤ Nat.card {a // B a} := by
    refine Nat.card_le_card_of_injective (fun x => ⟨Φ x.1 x.2.1, hB _ _ x.2.2⟩) ?_
    rintro ⟨u, a, ha⟩ ⟨u', a', ha'⟩ h
    have h := congrArg Subtype.val h
    obtain rfl := hsep _ _ _ _ ha ha' h
    obtain rfl := hinj _ h
    rfl
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := I)] at h
  rw [Pr_U_card, Pr_U_card, ← mul_div_assoc]
  gcongr
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact_mod_cast h

theorem map_U_of_inj {α β : Type} [Fintype α] [Nonempty α] {f g : α → β} (Φ : α → α)
    (hinj : Function.Injective Φ) (h : ∀ a, g (Φ a) = f a) : (U α).map f = (U α).map g := by
  classical
  have e : (U α).map Φ = U α := by
    ext b
    obtain ⟨a, rfl⟩ := Finite.injective_iff_surjective.1 hinj b
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; rw [if_neg fun h => ha' (hinj h).symm]
  conv_rhs => rw [← e, PMF.map_comp]
  congr 1; funext a; exact (h a).symm

variable {F : Type} [Field F] {nb k : ℕ}

/-- Shifted blocks of degree at most `e ≥ k` cover all degrees up to the last block. -/
theorem cover_nat (sh : Fin nb → ℕ)
    (hp : ∀ s, sh s ≤ k ∨ ∃ s', sh s' < sh s ∧ sh s ≤ sh s' + k) {e : ℕ} (he : k ≤ e) (s : Fin nb)
    (n : ℕ) (hn : n ≤ sh s + e) : n ≤ e ∨ ∃ s, sh s ≤ n ∧ n ≤ sh s + e := by
  induction h : sh s using Nat.strong_induction_on generalizing s with
  | _ v ih =>
    by_cases h1 : sh s ≤ n
    · exact .inr ⟨s, h1, hn⟩
    · rcases hp s with h2 | ⟨s', h2, h3⟩
      · left; omega
      · exact ih _ (h ▸ h2) s' (by omega) rfl

theorem cover (sh : Fin nb → ℕ)
    (hp : ∀ s, sh s ≤ k ∨ ∃ s', sh s' < sh s ∧ sh s ≤ sh s' + k) {e : ℕ} (he : k ≤ e) (s : Fin nb)
    (E : F[X]) (hE : E.natDegree ≤ sh s + e) :
    ∃ (E₀ : F[X]) (Es : Fin nb → F[X]), E₀.natDegree ≤ e ∧ (∀ s, (Es s).natDegree ≤ e) ∧
      E = E₀ + ∑ s, X ^ sh s * Es s := by
  classical
  refine Polynomial.induction_with_natDegree_le
    (fun E => ∃ (E₀ : F[X]) (Es : Fin nb → F[X]), E₀.natDegree ≤ e ∧
      (∀ s, (Es s).natDegree ≤ e) ∧ E = E₀ + ∑ s, X ^ sh s * Es s) (sh s + e) ?_ ?_ ?_ E hE
  · exact ⟨0, 0, by simp, by simp, by simp⟩
  · intro n r _ hn
    rcases cover_nat sh hp he s n hn with h | ⟨s', h1, h2⟩
    · exact ⟨C r * X ^ n, 0, (natDegree_C_mul_X_pow_le _ _).trans h, by simp, by simp⟩
    · refine ⟨0, Pi.single s' (C r * X ^ (n - sh s')), by simp, fun t => ?_, ?_⟩
      · by_cases h : t = s'
        · subst h; rw [Pi.single_eq_same]; exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
        · simp [h]
      · rw [Finset.sum_eq_single s' (by intro t _ h; simp [h]) (by simp), Pi.single_eq_same,
          zero_add, mul_left_comm, ← pow_add, Nat.add_sub_cancel' h1]
  · rintro f g - - ⟨a, as, h1, h2, rfl⟩ ⟨b, bs, h3, h4, rfl⟩
    refine ⟨a + b, as + bs, (natDegree_add_le _ _).trans (max_le h1 h3),
      fun t => (natDegree_add_le _ _).trans (max_le (h2 t) (h4 t)), ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- A polynomial that vanishes on a set of at most `l` points splits into shifted blocks of degree at most
`k + l` that vanish there too. -/
theorem split {l dq : ℕ} (sh : Fin nb → ℕ)
    (hp : ∀ s, sh s ≤ k ∨ ∃ s', sh s' < sh s ∧ sh s ≤ sh s' + k)
    (ht : ∃ s, sh s + (k + l) = dq) (S : Finset ℕ) (pt : ℕ → F) (hinj : Set.InjOn pt S)
    (hS : S.card ≤ l) (D : F[X]) (hD : D.natDegree ≤ dq) (h0 : ∀ i ∈ S, D.eval (pt i) = 0) :
    ∃ (A : F[X]) (B : Fin nb → F[X]), A.natDegree ≤ k + l ∧ (∀ s, (B s).natDegree ≤ k + l) ∧
      (∀ i ∈ S, A.eval (pt i) = 0) ∧ (∀ s, ∀ i ∈ S, (B s).eval (pt i) = 0) ∧
      D = A + ∑ s, X ^ sh s * B s := by
  have hdvd : Lagrange.nodal S pt ∣ D := by
    rw [Lagrange.nodal_eq]
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun i hi => dvd_iff_isRoot.2 (h0 i hi)
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h => hij (hinj hi hj h)).isUnit
  have hZ : (Lagrange.nodal S pt).natDegree = S.card := Lagrange.natDegree_nodal
  have hZ0 : ∀ i ∈ S, (Lagrange.nodal S pt).eval (pt i) = 0 := fun i hi =>
    Lagrange.eval_nodal_at_node hi
  have hne : Lagrange.nodal S pt ≠ 0 := Lagrange.nodal_ne_zero
  generalize Lagrange.nodal S pt = Z at *
  obtain ⟨E, rfl⟩ := hdvd
  obtain ⟨s, hs⟩ := ht
  have hE : E.natDegree ≤ sh s + (k + l - S.card) := by
    by_cases hE : E = 0
    · simp [hE]
    · rw [natDegree_mul hne hE, hZ] at hD; omega
  obtain ⟨a, bs, h1, h2, hE'⟩ := cover sh hp (e := k + l - S.card) (by omega) s E hE
  have hd : ∀ p : F[X], p.natDegree ≤ k + l - S.card → (Z * p).natDegree ≤ k + l := fun p h =>
    natDegree_mul_le.trans (by omega)
  refine ⟨Z * a, fun s => Z * bs s, hd _ h1, fun t => hd _ (h2 t),
    fun i hi => by rw [eval_mul, hZ0 i hi, zero_mul],
    fun t i hi => by rw [eval_mul, hZ0 i hi, zero_mul], ?_⟩
  rw [hE', mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun t _ => mul_left_comm ..)

end Sylvanite.Nizk.TailBZk
