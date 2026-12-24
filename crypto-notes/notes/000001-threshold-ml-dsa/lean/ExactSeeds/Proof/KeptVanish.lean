import ExactSeeds.Proof.KeptReach
/-! # Three polynomials seldom vanish together at four slots

A polynomial that vanishes at four given slots is fixed by its coefficients from place four on. So it vanishes there with
chance at most 2^-80, three independent ones do with chance at most 2^-240, and there are under 2^28 sets of four slots. -/
noncomputable section
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] zeros

/-- One coefficient modulo q. -/
def digit (a : Digit) : Fq := ((-524287 + a.val : ℤ) : Fq)

theorem digit_injective : Function.Injective digit := fun a b h => by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 h
  have ha := a.isLt
  have hb := b.isLt
  simp only [q, Nat.cast_ofNat] at hk
  exact Fin.ext (by omega)

/-- A vector of ring elements, element by element, for any type of coefficients. -/
def parts {n : ℕ} {S : Type} : Vec n S ≃ (Fin n → Fin 256 → S) where
  toFun v j := elt v j
  invFun w c := w c.divNat c.modNat
  left_inv v := by funext c; simp only [elt, pair_div_mod]
  right_inv w := by funext j e; simp only [elt, divNat_pair, modNat_pair]

theorem elt_glue_left {α : Type} (k : Vec 3 α) (f : Vec 2 α) (j : Fin 3) :
    elt (glue k f) (Fin.castLE (by norm_num) j) = elt k j := by
  funext e
  have h : (finProdFinEquiv ((Fin.castLE (by norm_num) j : Fin 5), e) : Fin (5 * 256)).val < 768 :=
    (finProdFinEquiv (j, e) : Fin (3 * 256)).isLt
  rw [elt, glue, dif_pos h]
  rfl

/-- The polynomial vanishes at the slots in J. -/
def Dies (J : Finset (Fin 256)) (p : Fin 256 → Digit) : Prop := ∀ i ∈ J, ev (rt i) (fun e => digit (p e)) = 0

/-- A share of a set of functions that are fixed by some of their values. -/
theorem share_le {D : Type} [Fintype D] [Nonempty D] {a b : ℕ} (P : (Fin (a + b) → D) → Prop)
    (g : (Fin (a + b) → D) → Fin b → D) (hg : ∀ p p', P p → P p' → g p = g p' → p = p') :
    (𝔼 p, if P p then 1 else 0 : ℝ) ≤ 1 / Fintype.card D ^ a := by
  have D0 : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have h : #{p | P p} ≤ #(univ : Finset (Fin b → D)) :=
    card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp p' hp' e =>
      hg p p' (mem_filter.1 (mem_coe.1 hp)).2 (mem_filter.1 (mem_coe.1 hp')).2 e
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

theorem dies_le {J : Finset (Fin 256)} (hJ : #J = 4) :
    (𝔼 p : Fin 256 → Digit, if Dies J p then 1 else 0 : ℝ) ≤ 1 / 2 ^ 80 := by
  have h := share_le (D := Digit) (a := 4) (b := 252) (Dies J) (fun p k => p (Fin.natAdd 4 k)) fun p p' hp hp' e => by
    have z := low_zero J ((fun e => digit (p e)) - fun e => digit (p' e)) (fun k hk => by
      have := congrFun e ⟨k - 4, by have := k.isLt; omega⟩
      rw [show Fin.natAdd 4 (⟨k - 4, by have := k.isLt; omega⟩ : Fin 252) = k from
        Fin.ext (by simp only [Fin.natAdd]; omega)] at this
      rw [Pi.sub_apply, this, sub_self]) fun i hi => by rw [ev_sub, hp i hi, hp' i hi, sub_self]
    exact funext fun k => digit_injective (congrFun (sub_eq_zero.1 z) k)
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by norm_num))
  congr

theorem dies_of_zeros {y : Vec 3 Digit} {J : Finset (Fin 256)} (hJ : J ⊆ zeros (glue (coeff y) 0)) (j : Fin 3) :
    Dies J (parts y j) := fun i hi => by
  have := mem_zeros.1 (hJ hi) (Fin.castLE (by norm_num) j)
  rw [elt_glue_left] at this
  exact this

/-- The union bound for events that are conjunctions. -/
theorem ite_le_sum {ι κ : Type} [Fintype κ] (S : Finset ι) (P : ι → κ → Prop) (E : Prop) [Decidable E]
    (h : E → ∃ J ∈ S, ∀ j, P J j) : (if E then 1 else 0 : ℝ) ≤ ∑ J ∈ S, ∏ j, if P J j then 1 else 0 := by
  have n0 (J : ι) : (0 : ℝ) ≤ ∏ j, if P J j then 1 else 0 := prod_nonneg fun _ _ => by split_ifs <;> norm_num
  split_ifs with e
  · obtain ⟨J, hJ, p⟩ := h e
    exact (prod_eq_one fun j _ => if_pos (p j)).ge.trans
      (single_le_sum (f := fun J => ∏ j, if P J j then (1 : ℝ) else 0) (fun J _ => n0 J) hJ)
  · exact sum_nonneg fun J _ => n0 J

theorem four_le (S : Finset (Finset (Fin 256))) (hS : ∀ J, #J = 4 → J ∈ S) (y : Vec 3 Digit) :
    (if 4 ≤ #(zeros (glue (coeff y) 0)) then 1 else 0 : ℝ) ≤ ∑ J ∈ S, ∏ j, if Dies J (parts y j) then 1 else 0 :=
  ite_le_sum S (fun J j => Dies J (parts y j)) _ fun h =>
    (exists_subset_card_eq h).elim fun J hJ => ⟨J, hS J hJ.2, dies_of_zeros hJ.1⟩

theorem vanish : Vanish := by
  refine (expect_le_expect fun y _ => four_le (powersetCard 4 univ)
    (fun J c => mem_powersetCard.2 ⟨subset_univ J, c⟩) y).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul _ _ ((1 / 2 ^ 80) ^ 3) fun J hJ => ?_).trans ?_
  · rw [expect_parts parts fun p => if Dies J p then (1 : ℝ) else 0]
    exact pow_le_pow_left₀ (expect_nonneg fun _ _ => by split_ifs <;> norm_num) (dies_le (mem_powersetCard.1 hJ).2) 3
  · have c : (Nat.choose 256 4 : ℝ) ≤ (256 : ℕ) ^ 4 / (4 : ℕ).factorial := Nat.choose_le_pow_div 4 256
    rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num [Nat.factorial])

end ExactSeeds.Proof.Kept
