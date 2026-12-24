import LowerBounds.CoinStores.Statement.Marks

/-! # One column, and the upper bound under a stop

The bound goes by induction on the sessions left. A pass on new columns fixes their digits, and a refusal spends one of
the refusals left, which is Pascal's rule. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset
open scoped Classical

theorem agrees_iff {F D : Type} [Field F] [Fintype D] (ι r : D → F) (u t : F) (Δ : D) :
    Agrees ι r u t Δ ↔ ι Δ * (u - ∑ x, r x) = t - ∑ x, ι x * r x := by
  have : ∑ x ∈ univ.erase Δ, (ι Δ - ι x) * r x = ι Δ * ∑ x, r x - ∑ x, ι x * r x := by
    rw [sum_erase _ (by simp), mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  unfold Agrees
  rw [this]
  constructor <;> intro h <;> linear_combination h

theorem columnClaim : ColumnClaim := by
  intro F D _ _ ι r hι
  refine ⟨fun Δ => by simp [agrees_iff], fun u t Δ Δ' hu h h' => ?_, fun u Δ => by simp [agrees_iff], fun g ρ Δ => ?_⟩
  · rw [agrees_iff] at h h'
    exact hι (mul_right_cancel₀ (sub_ne_zero.2 hu) (h.trans h'.symm))
  · have e : ∀ c : D → F, ∑ x, c x * Function.update r g ρ x - ∑ x, c x * r x = c g * (ρ - r g) := fun c => by
      rw [← sum_sub_distrib, sum_eq_single g (fun x _ hx => by rw [Function.update_of_ne hx, sub_self]) (by simp),
        Function.update_self, mul_sub]
    have e1 := e fun _ => 1
    simp only [one_mul] at e1
    rw [agrees_iff, e1, e, ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero, hι.eq_iff]

section
variable {Col : Type} [Fintype Col] {K : ℕ} (σ : Prover Col K) (d : ℕ)

/-- From the verdicts `h` and the passed columns `A`, with `f` refusals to spare, `d` columns pass within `n` sessions. -/
def Wins (Δ : Col → Fin K) : ℕ → List Bool → Finset Col → ℕ → Prop
  | 0, _, A, _ => d ≤ A.card
  | n + 1, h, A, f => d ≤ A.card ∨ ((σ h).Passes Δ ∧ Wins Δ n (true :: h) (A ∪ (σ h).altered) f) ∨
      (¬ (σ h).Passes Δ ∧ ∃ f', f = f' + 1 ∧ Wins Δ n (false :: h) A f')

theorem Wins.succ {Δ : Col → Fin K} {n : ℕ} {h : List Bool} {A : Finset Col} {f : ℕ} (hw : Wins σ d Δ n h A f) :
    Wins σ d Δ (n + 1) h A f := by
  induction n generalizing h A f with
  | zero => exact .inl hw
  | succ n ih =>
    rcases hw with hw | ⟨hp, hw⟩ | ⟨hp, f', rfl, hw⟩
    · exact .inl hw
    · exact .inr (.inl ⟨hp, ih hw⟩)
    · exact .inr (.inr ⟨hp, f', rfl, ih hw⟩)

theorem Wins.mono {Δ : Col → Fin K} {n m : ℕ} {h : List Bool} {A : Finset Col} {f : ℕ} (hn : n ≤ m)
    (hw : Wins σ d Δ n h A f) : Wins σ d Δ m h A f := by
  induction m, hn using Nat.le_induction with
  | base => exact hw
  | succ m _ ih => exact ih.succ

theorem count_mono (Δ : Col → Fin K) (m n : ℕ) : (verdicts σ Δ m).count false ≤ (verdicts σ Δ (m + n)).count false := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans List.count_le_count_cons

theorem wins_of_passed (Δ : Col → Fin K) (n m f : ℕ)
    (hc : (verdicts σ Δ (m + n)).count false ≤ (verdicts σ Δ m).count false + f) (hd : d ≤ (passed σ Δ (m + n)).card) :
    Wins σ d Δ n (verdicts σ Δ m) (passed σ Δ m) f := by
  induction n generalizing m f with
  | zero => exact hd
  | succ n ih =>
    rw [show m + (n + 1) = m + 1 + n by omega] at hc hd
    by_cases hp : (σ (verdicts σ Δ m)).Passes Δ
    · have := ih (m + 1) f (by simpa [verdicts, hp] using hc) hd
      exact .inr (.inl ⟨hp, by simpa [verdicts, passed, hp] using this⟩)
    · have h1 := count_mono σ Δ (m + 1) n
      have h2 : (verdicts σ Δ (m + 1)).count false = (verdicts σ Δ m).count false + 1 := by simp [verdicts, hp]
      have := ih (m + 1) (f - 1) (by omega) hd
      exact .inr (.inr ⟨hp, f - 1, by omega, by simpa [verdicts, passed, hp] using this⟩)

/-- The digits that equal `κ` on `A`. -/
def fixed (A : Finset Col) (κ : Col → Fin K) : Finset (Col → Fin K) := univ.filter fun Δ => ∀ c ∈ A, Δ c = κ c

theorem card_fixed (A : Finset Col) (κ : Col → Fin K) : (fixed A κ).card = K ^ Aᶜ.card := by
  rw [show fixed A κ = Fintype.piFinset fun c => if c ∈ A then {κ c} else univ from ?_, Fintype.card_piFinset,
    ← prod_mul_prod_compl A, prod_eq_one fun c hc => by simp [hc], one_mul,
    prod_congr rfl (g := fun _ => K) fun c hc => by simp [mem_compl.1 hc], prod_const]
  ext Δ
  simp only [fixed, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun c => ?_
  by_cases hc : c ∈ A <;> simp [hc]

theorem card_wins (hK : 1 ≤ K) (n : ℕ) (h : List Bool) (A : Finset Col) (f : ℕ) (κ : Col → Fin K) :
    ((fixed A κ).filter fun Δ => Wins σ d Δ n h A f).card * K ^ (d - A.card) ≤
      (f + (d - A.card)).choose f * K ^ Aᶜ.card := by
  have done : ∀ (E : (Col → Fin K) → Prop) (A : Finset Col) (f : ℕ) (κ : Col → Fin K), d ≤ A.card →
      ((fixed A κ).filter E).card * K ^ (d - A.card) ≤ (f + (d - A.card)).choose f * K ^ Aᶜ.card := fun E A f κ hd => by
    rw [Nat.sub_eq_zero_of_le hd, pow_zero, mul_one, add_zero, Nat.choose_self, one_mul, ← card_fixed A κ]
    exact card_filter_le _ _
  induction n generalizing h A f κ with
  | zero =>
    by_cases hd : d ≤ A.card
    · exact done _ A f κ hd
    · rw [show ((fixed A κ).filter fun Δ => Wins σ d Δ 0 h A f) = ∅ from filter_eq_empty_iff.2 fun Δ _ => hd, card_empty,
        zero_mul]
      exact Nat.zero_le _
  | succ n ih =>
    by_cases hd : d ≤ A.card
    · exact done _ A f κ hd
    obtain ⟨j, hj⟩ : ∃ j, d - A.card = j + 1 := ⟨d - A.card - 1, by omega⟩
    let P := (fixed A κ).filter fun Δ => (σ h).Passes Δ ∧ Wins σ d Δ n (true :: h) (A ∪ (σ h).altered) f
    let Q := (fixed A κ).filter fun Δ => ¬ (σ h).Passes Δ ∧ ∃ f', f = f' + 1 ∧ Wins σ d Δ n (false :: h) A f'
    have split : ((fixed A κ).filter fun Δ => Wins σ d Δ (n + 1) h A f).card ≤ P.card + Q.card :=
      (card_le_card fun Δ hΔ => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hΔ
        exact mem_union.2 ((h2.resolve_left hd).imp (fun e => mem_filter.2 ⟨h1, e⟩) fun e => mem_filter.2 ⟨h1, e⟩)).trans
        (card_union_le P Q)
    have hQ : Q.card * K ^ (j + 1) + (f + j).choose f * K ^ Aᶜ.card ≤ (f + (j + 1)).choose f * K ^ Aᶜ.card := by
      cases f with
      | zero => rw [show Q = ∅ from filter_eq_empty_iff.2 fun Δ _ e => by simp at e]; simp
      | succ f =>
        have h1 : Q.card ≤ ((fixed A κ).filter fun Δ => Wins σ d Δ n (false :: h) A f).card :=
          card_le_card fun Δ hΔ => by
            obtain ⟨h1, -, f', e, h2⟩ := mem_filter.1 hΔ
            obtain rfl : f = f' := by omega
            exact mem_filter.2 ⟨h1, h2⟩
        have h2 := (Nat.mul_le_mul_right _ h1).trans (ih (false :: h) A f κ)
        rw [hj] at h2
        rw [show f + 1 + (j + 1) = (f + 1 + j) + 1 by omega, Nat.choose_succ_succ', add_mul,
          show f + 1 + j = f + (j + 1) by omega]
        omega
    rw [hj]
    refine (Nat.mul_le_mul_right _ split).trans ?_
    rcases P.eq_empty_or_nonempty with hP | ⟨Δ₀, h₀⟩
    · rw [hP, card_empty, zero_add]; omega
    obtain ⟨h₀, hp₀, -⟩ := mem_filter.1 h₀
    have h₀' := (mem_filter.1 h₀).2
    have hP : P.card ≤ ((fixed (A ∪ (σ h).altered) Δ₀).filter fun Δ =>
        Wins σ d Δ n (true :: h) (A ∪ (σ h).altered) f).card := card_le_card fun Δ hΔ => by
      obtain ⟨h1, hp, hw⟩ := mem_filter.1 hΔ
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun c hc => (mem_union.1 hc).elim (fun hc => ?_) fun hc => ?_⟩, hw⟩
      · rw [(mem_filter.1 h1).2 c hc, h₀' c hc]
      · exact Option.some.inj ((hp c hc).symm.trans (hp₀ c hc))
    have hP' := (Nat.mul_le_mul_right _ hP).trans (ih (true :: h) (A ∪ (σ h).altered) f Δ₀)
    by_cases hs : (σ h).altered ⊆ A
    · rw [show Q = ∅ from filter_eq_empty_iff.2 fun Δ hΔ e => e.1 fun c hc => by
        rw [hp₀ c hc, h₀' c (hs hc), (mem_filter.1 hΔ).2 c (hs hc)], card_empty, add_zero]
      rwa [union_eq_left.2 hs, hj] at hP'
    · have lt : A.card < (A ∪ (σ h).altered).card :=
        card_lt_card ⟨subset_union_left, fun e => hs (subset_union_right.trans e)⟩
      have c1 := card_add_card_compl A
      have c2 := card_add_card_compl (A ∪ (σ h).altered)
      set a' := (A ∪ (σ h).altered).card
      have : P.card * K ^ (j + 1) ≤ (f + j).choose f * K ^ Aᶜ.card :=
        calc P.card * K ^ (j + 1) ≤ P.card * K ^ (d - a') * K ^ (a' - A.card) := by
              rw [mul_assoc, ← pow_add]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (by omega))
          _ ≤ (f + (d - a')).choose f * K ^ (A ∪ (σ h).altered)ᶜ.card * K ^ (a' - A.card) := Nat.mul_le_mul_right _ hP'
          _ ≤ _ := by
              rw [mul_assoc, ← pow_add, show (A ∪ (σ h).altered)ᶜ.card + (a' - A.card) = Aᶜ.card by omega]
              exact Nat.mul_le_mul_right _ (Nat.choose_le_choose f (by omega))
      rw [add_mul]
      omega

theorem inAll_of_atOnce {F : ℕ} (Δ : Col → Fin K) (h : PassesAtOnce σ Δ d F) : PassesInAll σ Δ d F := by
  obtain ⟨n, h1, h2, h3⟩ := h
  refine ⟨n + 1, by simpa [verdicts, h3] using h1, h2.trans (card_le_card ?_)⟩
  simp [passed, h3]

theorem chance_inAll_le {F : ℕ} (hK : 1 ≤ K) (hF : 1 ≤ F) :
    chance (fun Δ => PassesInAll σ Δ d F) ≤ (F - 1 + d).choose d / (K : ℝ) ^ d := by
  have : ∀ Δ : Col → Fin K, ∃ n, PassesInAll σ Δ d F → Wins σ d Δ n [] ∅ (F - 1) := fun Δ => by
    by_cases h : PassesInAll σ Δ d F
    · obtain ⟨n, h1, h2⟩ := h
      exact ⟨n, fun _ => wins_of_passed σ d Δ n 0 (F - 1) (by rw [zero_add]; omega) (by rwa [zero_add])⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose n hn using this
  have h1 : (univ.filter fun Δ => PassesInAll σ Δ d F).card ≤ ((fixed ∅ fun _ => ⟨0, hK⟩).filter fun Δ =>
      Wins σ d Δ (univ.sup n) [] ∅ (F - 1)).card := card_le_card fun Δ hΔ =>
    mem_filter.2 ⟨by simp [fixed], (hn Δ (mem_filter.1 hΔ).2).mono σ d (le_sup (mem_univ Δ))⟩
  have h2 := (Nat.mul_le_mul_right _ h1).trans (card_wins σ d hK (univ.sup n) [] ∅ (F - 1) fun _ => ⟨0, hK⟩)
  rw [card_empty, Nat.sub_zero, compl_empty, card_univ, Nat.choose_symm_add] at h2
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold chance
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_le_div_iff₀ (pow_pos hK' _) (pow_pos hK' _)]
  exact_mod_cast h2

end

end LowerBounds.CoinStores

end
