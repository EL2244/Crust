import Glaze.Links.Proof.Weights

/-! # Lost marks: a union over verifiers, lists of digits and families of columns -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

/-- A family of columns for each prover, placed at the named lists. -/
def place {ι Pair : Type} {n : ℕ} (e : ι → Pair) (J : ι → Finset (Fin n)) : Pair → Finset (Fin n) := Function.extend e J fun _ => ∅

theorem place_apply {ι Pair : Type} {n : ℕ} {e : ι → Pair} (he : Function.Injective e) (J : ι → Finset (Fin n)) (j : ι) :
    place e J (e j) = J j := he.extend_apply _ _ j

theorem place_out {ι Pair : Type} {n : ℕ} (e : ι → Pair) (J : ι → Finset (Fin n)) {p : Pair} (h : p ∉ Set.range e) :
    place e J p = ∅ := Function.extend_apply' _ _ _ h

theorem prod_place {ι Pair : Type} [Fintype ι] [Fintype Pair] {n : ℕ} {e : ι → Pair} (he : Function.Injective e)
    (J : ι → Finset (Fin n)) (g : Pair → Finset (Fin n) → ℝ) (hg : ∀ p, g p ∅ = 1) :
    ∏ p, g p (place e J p) = ∏ j, g (e j) (J j) :=
  (Fintype.prod_of_injective e he _ _ (fun p h => by rw [place_out e J h, hg]) fun j => by rw [place_apply he]).symm

theorem forall_place {ι Pair : Type} {n : ℕ} {e : ι → Pair} (he : Function.Injective e) {J : ι → Finset (Fin n)}
    {E : Pair → Finset (Fin n) → Prop} (h : ∀ j, J j ≠ ∅ → E (e j) (J j)) (p : Pair) (hp : place e J p ≠ ∅) : E p (place e J p) := by
  obtain ⟨j, rfl⟩ : p ∈ Set.range e := by_contra fun h' => hp (place_out e J h')
  rw [place_apply he] at hp ⊢
  exact h j hp

theorem sum_families (n b F : ℕ) : ∑ J : Finset (Fin n), (1 / 2 ^ b : ℝ) ^ J.card * (F + J.card).choose J.card = psi n b F := by
  rw [← powerset_univ, sum_powerset_apply_card fun g => (1 / 2 ^ b : ℝ) ^ g * (F + g).choose g, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun g _ => ?_
  rw [nsmul_eq_mul, mul_comm g, pow_mul, one_div_pow]
  ring

theorem one_le_psi (n b F : ℕ) : 1 ≤ psi n b F := by
  rw [← sum_families]
  exact le_trans (by simp) (single_le_sum (f := fun J : Finset (Fin n) => (1 / 2 ^ b : ℝ) ^ J.card * (F + J.card).choose J.card)
    (fun _ _ => by positivity) (mem_univ ∅))

/-- From sums over digits and fresh values to the chance. -/
theorem chance_le {Ω Fresh : Type} [Fintype Ω] [Nonempty Ω] [Fintype Fresh] {E : Ω × Fresh → Prop} {φ ε : ℝ} (hφ : 0 ≤ φ) (hε : 0 ≤ ε)
    (h : Nonempty Fresh → ∑ Δ, ∑ x, ind (E (Δ, x)) ≤ Fintype.card Ω * (ε * Fintype.card Fresh * φ)) : chance E ≤ φ * ε := by
  rcases isEmpty_or_nonempty Fresh with hF | hF
  · rw [chance, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    exact mul_nonneg hφ hε
  have hF' : (0 : ℝ) < Fintype.card Fresh := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [chance_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hC hF')]
  exact (h hF).trans_eq (by ring)

theorem sum_le_of_chance {Fresh : Type} [Fintype Fresh] [Nonempty Fresh] {E : Fresh → Prop} {ε : ℝ} (h : chance E ≤ ε) :
    ∑ x, ind (E x) ≤ ε * Fintype.card Fresh := by
  rwa [chance_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h

theorem lostRowsClaim : LostRowsClaim := by
  intro V f q n b F Fresh _ ε σ t₀ v S pin B τ hB
  have hε : 0 ≤ ε := le_trans (by unfold chance; positivity) (hB [] fun _ => ∅)
  have hψ := one_le_psi n b F
  have one : 1 ≤ (1 + q * (psi n b F - 1)) ^ f := one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) (by linarith)))
  refine chance_le (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg V) (by linarith))) hε fun _ => ?_
  set ε' := ε * Fintype.card Fresh
  have hB' : ∀ h J, ∑ x, ind (B h J x) ≤ ε' := fun h J => sum_le_of_chance (hB h J)
  have ε0 : 0 ≤ ε' := by positivity
  let a := fun J : Finset (Fin n) => (1 / 2 ^ b : ℝ) ^ J.card * (F + J.card).choose J.card
  let T := fun j : Fin f => insert (pin [] j, ∅) ((univ : Finset (Fin q)) ×ˢ (univ : Finset (Finset (Fin n))).erase ∅)
  let fam := (Fintype.piFinset T).erase fun j => (pin [] j, ∅)
  let e := fun (u : Fin V) (y : Fin f → Fin q × Finset (Fin n)) (j : Fin f) => ((u, j, (y j).1) : Link V f q)
  have he : ∀ u y, Function.Injective (e u y) := fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
  let U := fun u y => place (e u y) fun j => (y j).2
  let g := fun u y (Δ : Digits V f q n b) (s : Book (Link V f q) (Fin (2 ^ b)) n) => ∑ x, ind (B s.view (fun j => (y j).2) x) *
    ind (∃ t, ∀ p, U u y p ≠ ∅ → (Book.play F (τ x) Δ s t).fails p ≤ F ∧ U u y p ⊆ (Book.play F (τ x) Δ s t).known p)
  have each : ∀ u y, ∑ Δ, g u y Δ (Book.play F σ Δ Book.start t₀) ≤ Fintype.card (Digits V f q n b) * (ε' * ∏ j, a (y j).2) :=
    fun u y => by
      have h1 : Under (U u y) (needAll F (U u y) ε') (g u y) := fun s D hD => by
        have p0 : 0 ≤ needAll F (U u y) 1 s.fails s.known := (weight_need (Digit := Unit) F _ zero_le_one 0).nonneg _ _
        rw [sum_comm]
        refine (sum_le_sum fun x _ => (mul_sum ..).symm.trans_le
          (mul_le_mul_of_nonneg_left (under_family F (U u y) (τ x) s D hD) (ind_nonneg _))).trans ?_
        rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (hB' _ _) p0).trans_eq ?_
        simp only [needAll, one_mul]
      have h2 : ∀ Δ s, g u y Δ s ≤ ε' := fun Δ s => le_trans (sum_le_sum fun x _ =>
        mul_le_of_le_one_right (ind_nonneg _) (ind_le zero_le_one fun _ => le_rfl)) (hB' _ _)
      refine (h1.play σ (weight_need F _ ε0 ε') h2 t₀).all.trans ?_
      rw [mul_assoc, needAll, mul_left_comm _ ε', ← prod_mul_distrib, card_digit]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ε0) (Nat.cast_nonneg _)
      rw [← prod_place (he u y) (fun j => (y j).2) (fun _ J => a J) fun _ => by simp [a]]
      exact prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity) (need_nonneg ..)) fun p _ =>
        mul_le_mul_of_nonneg_left (need_le ..) (by positivity)
  have total : ∑ y ∈ fam, ∏ j, a (y j).2 = (1 + q * (psi n b F - 1)) ^ f - 1 := by
    have e1 : ∀ j, ∑ z ∈ T j, a z.2 = 1 + q * (psi n b F - 1) := fun j => by
      rw [sum_insert (by simp), sum_product, sum_congr rfl fun l _ => sum_erase_eq_sub (f := a) (mem_univ ∅), sum_families]
      simp [a, mul_sub]
    rw [sum_erase_eq_sub (Fintype.mem_piFinset.2 fun j => mem_insert_self _ _), ← prod_univ_sum T fun _ z => a z.2]
    simp only [e1]
    simp [a]
  have g0 : ∀ u y Δ s, 0 ≤ g u y Δ s := fun _ _ _ _ => sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  calc _ ≤ ∑ Δ : Digits V f q n b, (ε' + ∑ u, ∑ y ∈ fam, g u y Δ (Book.play F σ Δ Book.start t₀)) := sum_le_sum fun Δ _ => by
        dsimp only
        generalize Book.play F σ Δ Book.start t₀ = s
        refine le_trans ?_ (add_le_add_left (hB' s.view fun _ => ∅) _)
        simp only [g]
        rw [sum_congr rfl fun u _ => sum_comm, sum_comm (s := univ) (t := univ), ← sum_add_distrib]
        refine sum_le_sum fun x _ => ind_le (add_nonneg (ind_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          mul_nonneg (ind_nonneg _) (ind_nonneg _))) fun ⟨t, J, h1, h2, h3⟩ => ?_
        by_cases hJ : J = fun _ => ∅
        · exact (ind_pos (hJ ▸ h3)).ge.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            mul_nonneg (ind_nonneg _) (ind_nonneg _)))
        let y := fun j => if J j = ∅ then (pin [] j, (∅ : Finset (Fin n))) else (pin s.view j, J j)
        have ey : ∀ j, (y j).2 = J j := fun j => by simp only [y]; split_ifs with h; exacts [h.symm, rfl]
        have hy : y ∈ fam := mem_erase.2 ⟨fun h => hJ (funext fun j => (ey j).symm.trans (congrArg Prod.snd (congrFun h j))),
          Fintype.mem_piFinset.2 fun j => by by_cases h : J j = ∅ <;> simp [y, T, h]⟩
        refine le_add_of_nonneg_of_le (ind_nonneg _) (le_trans ?_ (single_le_sum (fun u _ => sum_nonneg fun _ _ =>
          mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ (v s.view))))
        refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) hy)
        have hU := forall_place (he (v s.view) y) (J := fun j => (y j).2)
          (E := fun p Y => (Book.play F (τ x) Δ s t).fails p ≤ F ∧ Y ⊆ (Book.play F (τ x) Δ s t).known p) fun j hj => by
            rw [ey] at hj ⊢
            have := h1 j (by_contra fun h => hj (h2 j h))
            simpa only [e, y, if_neg hj] using this
        rw [ind_pos (by simpa only [ey] using h3), ind_pos ⟨t, hU⟩, mul_one]
    _ ≤ _ := by
        rw [sum_add_distrib, sum_comm, sum_congr rfl fun u _ => sum_comm]
        have := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin V))) => sum_le_sum fun y (_ : y ∈ fam) => each u y
        simp only [← mul_sum, total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this ⊢
        linarith

end Glaze.Links

end
