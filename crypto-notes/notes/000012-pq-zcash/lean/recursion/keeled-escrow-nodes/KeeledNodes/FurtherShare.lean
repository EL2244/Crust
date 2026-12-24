import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Lemma 4 and step 7 of Theorem 1 in keeled-escrow-nodes. -/
namespace HashProofs.KeeledNodes
open Finset

variable {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]

/-- The oracle's values g at the points of the polynomial and the challenge I are uniform. S is the set of points
already in the log, where g may be anything. The pairs (I, g) for which the log has no point outside I, and the tags
at the other points of I match the table. -/
def lucky (τ : ℕ) (S : Finset P) (tg : P → B) : Finset (Finset P × (P → B)) :=
  {x ∈ powersetCard τ univ ×ˢ univ | S ⊆ x.1 ∧ ∀ c ∈ x.1 \ S, x.2 c = tg c}

theorem card_match (J : Finset P) (tg : P → B) :
    #{g : P → B | ∀ c ∈ J, g c = tg c} * Fintype.card B ^ #J = Fintype.card B ^ Fintype.card P := by
  have : ({g : P → B | ∀ c ∈ J, g c = tg c} : Finset _) = Fintype.piFinset fun c => if c ∈ J then {tg c} else univ := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun c => by split_ifs with h <;> simp [h]
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite card, card_singleton, card_univ, prod_ite, prod_const_one, one_mul, prod_const]
  rw [← pow_add]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset P)) (· ∈ J)
  simp only [filter_univ_mem, card_univ] at this
  omega

theorem card_super (τ : ℕ) (S : Finset P) (h : #S ≤ τ) :
    #{I ∈ powersetCard τ (univ : Finset P) | S ⊆ I} = (Fintype.card P - #S).choose (τ - #S) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_bij' (fun I _ => I \ S) (fun J _ => J ∪ S) (fun I hI => ?_) (fun J hJ => ?_) (fun I hI => ?_) fun J hJ => ?_
  · simp only [mem_filter, mem_powersetCard] at hI ⊢
    exact ⟨fun x hx => by simp_all, by rw [card_sdiff_of_subset hI.2, hI.1.2]⟩
  · simp only [mem_filter, mem_powersetCard] at hJ ⊢
    have : Disjoint J S := disjoint_left.2 fun x hx => mem_compl.1 (hJ.1 hx)
    exact ⟨⟨subset_univ _, by rw [card_union_of_disjoint this]; omega⟩, subset_union_right⟩
  · exact sdiff_union_of_subset (mem_filter.1 hI).2
  · exact union_sdiff_cancel_right (disjoint_left.2 fun x hx => mem_compl.1 ((mem_powersetCard.1 hJ).1 hx))

/-- Lemma 4: with j = τ - |S|, the lucky pairs are exactly a fraction C(n - τ + j, j) |B|^(-j) / C(n, τ) of all
C(n, τ) |B|^n pairs -/
theorem further_share (τ : ℕ) (S : Finset P) (tg : P → B) (h : #S ≤ τ) :
    #(lucky τ S tg) * Fintype.card B ^ (τ - #S)
      = (Fintype.card P - #S).choose (τ - #S) * Fintype.card B ^ Fintype.card P := by
  have : #(lucky τ S tg) = ∑ I ∈ {I ∈ powersetCard τ (univ : Finset P) | S ⊆ I},
      #{g : P → B | ∀ c ∈ I \ S, g c = tg c} := by
    rw [lucky, card_filter, sum_product, sum_filter]
    exact sum_congr rfl fun I _ => by split_ifs with h <;> simp only [h, true_and, false_and, card_filter, if_false,
      sum_const_zero]
  rw [this, sum_mul, ← card_super τ S h, ← smul_eq_mul]
  refine sum_eq_card_nsmul fun I hI => ?_
  simp only [mem_filter, mem_powersetCard] at hI
  rw [← hI.1.2, ← card_sdiff_of_subset hI.2, card_match]

/-- more than τ points in the log: no pair is lucky -/
theorem further_share_many (τ : ℕ) (S : Finset P) (tg : P → B) (h : τ < #S) : lucky τ S tg = ∅ := by
  refine filter_eq_empty_iff.2 fun x hx hs => ?_
  have := card_le_card hs.1
  simp only [mem_product, mem_powersetCard] at hx
  omega

/-- if there are no more points than tags, the fraction is at most 1 / C(n, τ) -/
theorem further_share_short (τ : ℕ) (S : Finset P) (tg : P → B) [Nonempty B] (hB : Fintype.card P ≤ Fintype.card B) :
    #(lucky τ S tg) ≤ Fintype.card B ^ Fintype.card P := by
  rcases le_or_gt (#S) τ with h | h
  · refine Nat.le_of_mul_le_mul_right ((further_share τ S tg h).le.trans ?_) (pow_pos Fintype.card_pos (τ - #S))
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
  · simp [further_share_many τ S tg h]

/-- at the default parameters, fewer than a fraction 2^-100 of all pairs are lucky -/
theorem default_tags (hP : Fintype.card P = 49 * 3 ^ 10) (hB : Fintype.card B = 2 ^ 22) (S : Finset P) (tg : P → B) :
    2 ^ 100 * #(lucky 5 S tg) < #(powersetCard 5 (univ : Finset P) ×ˢ (univ : Finset (P → B))) := by
  have : Nonempty B := Fintype.card_pos_iff.1 (by rw [hB]; norm_num)
  have h : 2 ^ 100 < (Fintype.card P).choose 5 := by
    rw [hP, Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [card_product, card_powersetCard, card_univ, card_univ, Fintype.card_fun]
  exact (Nat.mul_le_mul_left _ (further_share_short 5 S tg (by rw [hP, hB]; norm_num))).trans_lt
    (Nat.mul_lt_mul_of_pos_right h (pow_pos Fintype.card_pos _))

/-- Step 7 of Theorem 1: bounds of the form δ q + c / δ, for all δ in (0, 1], add up to a bound that does not mention q -/
theorem self_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) (q p rest : ℝ) (hp : 0 < p)
    (hr : 0 ≤ rest)
    (h : ∀ δ : ι → ℝ, (∀ i ∈ s, 0 < δ i ∧ δ i ≤ 1) → q ≤ rest + ∑ i ∈ s, (δ i * q + c i / δ i))
    (hB : rest + ∑ i ∈ s, √(4 * p * c i) < p) : q ≤ rest + ∑ i ∈ s, √(4 * p * c i) := by
  set δ : ι → ℝ := fun i => √(c i / p)
  have pos : ∀ i ∈ s, 0 < δ i := fun i hi => Real.sqrt_pos.2 (div_pos (hc i hi) hp)
  have sq : ∀ i ∈ s, δ i * δ i * p = c i := fun i hi => by
    rw [Real.mul_self_sqrt (div_pos (hc i hi) hp).le]; field_simp
  have e1 : ∀ i ∈ s, c i / δ i = δ i * p := fun i hi => by
    rw [div_eq_iff (pos i hi).ne', ← sq i hi]; ring
  have e2 : ∀ i ∈ s, √(4 * p * c i) = 2 * (δ i * p) := fun i hi => by
    rw [← sq i hi, show 4 * p * (δ i * δ i * p) = (2 * (δ i * p)) ^ 2 by ring,
      Real.sqrt_sq (by have := pos i hi; positivity)]
  rw [sum_congr rfl e2, ← mul_sum, ← sum_mul] at hB ⊢
  set D := ∑ i ∈ s, δ i
  have D0 : 0 ≤ D := sum_nonneg fun i hi => (pos i hi).le
  have D1 : D < 1 := by nlinarith
  have := h δ fun i hi => ⟨pos i hi, (single_le_sum (fun i hi => (pos i hi).le) hi).trans D1.le⟩
  rw [sum_congr rfl fun i hi => by rw [e1 i hi], sum_add_distrib, ← sum_mul, ← sum_mul] at this
  have qp : q < p := by nlinarith
  nlinarith

end HashProofs.KeeledNodes
#print axioms HashProofs.KeeledNodes.further_share
#print axioms HashProofs.KeeledNodes.further_share_short
#print axioms HashProofs.KeeledNodes.default_tags
#print axioms HashProofs.KeeledNodes.self_bound
