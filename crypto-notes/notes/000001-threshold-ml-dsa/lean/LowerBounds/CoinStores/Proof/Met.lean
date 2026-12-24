import LowerBounds.CoinStores.Proof.Exists
import Moulin.Statement.Field

/-! # The stores for squares and for finished coins, coins from bits, and the counts -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy Module
open scoped Classical

theorem count_le_ceil {N T g : ℕ} (hN : T ≤ N) (q : ℕ) :
    q * N.choose g ≤ (N - T + 1) * ⌈q * least N T g⌉₊ + q * (T - 1).choose g := by
  have hm : (0 : ℚ) < N - T + 1 := by
    have : (T : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have h := Nat.le_ceil (q * least N T g)
  set d := ⌈q * least N T g⌉₊
  rw [least, ← mul_div_assoc, div_le_iff₀ hm] at h
  have : ((q * N.choose g : ℕ) : ℚ) ≤ ((N - T + 1) * d + q * (T - 1).choose g : ℕ) := by
    push_cast [Nat.cast_sub hN]
    linarith
  exact_mod_cast this

/-- A target that sums one term for each set of `g` members, and functions of one secret, has a least store. -/
theorem met_of_terms {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T g : ℕ}
    {target : Finset (Fin N) → (∀ i, Y i) → F} (hg : 1 ≤ g) (hT : 1 ≤ T) (hN : T ≤ N)
    (hF : N.choose (N - T + 1) < Fintype.card F) (term : Finset (Fin N) → (∀ i, Y i) → F) (one : ∀ i, Y i → F)
    (hr : g ≤ T - 1 → Reads g term)
    (h : ∀ S : Finset (Fin N), S.card = T → ∀ x, target S x = ∑ e ∈ powersetCard g S, term e x + ∑ i ∈ S, one i (x i)) :
    Met F Y T g target := by
  intro q
  have hm : N - (T - 1) = N - T + 1 := by omega
  obtain ⟨A, n, U, B, hA, hU, hs⟩ := exists_dealer (F := F) (q := q) (N := N) (g := g) (d := ⌈q * least N T g⌉₊)
    (t := T - 1) hg (by omega) (by rw [hm]; exact count_le_ceil hN q) (by rwa [hm])
  let s : LinearStore F Y T q target :=
    { d := fun _ => ⌈q * least N T g⌉₊
      masks := n
      U := U
      ψ := fun x => B fun z => term z.2.1 fun i => x i z.1
      form := fun l S i c => ∑ e : ↥(powersetCard g (univ : Finset (Fin N))), if e.1 ⊆ S then A (l, e) ⟨i, c⟩ else 0
      own := fun l _ i y => one i (y l)
      sums := fun l S hS x r => by
        rw [h S hS, sum_add_distrib, add_left_inj]
        set ρ := U.mulVec r + B fun z => term z.2.1 fun i => x i z.1
        have hρ : ∀ e, ∑ k, A (l, e) k * ρ k = term e.1 fun i => x i l := fun e => congrFun (hU r _) (l, e)
        simp only [sum_mul]
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm,
          show powersetCard g S = (powersetCard g univ).filter (· ⊆ S) from by ext e; simp [mem_powersetCard, and_comm],
          sum_filter, ← sum_coe_sort (powersetCard g univ)]
        refine sum_congr rfl fun e _ => ?_
        split_ifs with he
        · rw [← hρ, Fintype.sum_sigma]
          exact sum_subset (subset_univ S) fun i _ hi => sum_eq_zero fun c _ => by
            rw [hA _ _ fun h' => hi (he h'), zero_mul]
        · simp }
  refine ⟨s, fun _ => rfl, fun ν _ => s.private_of_shifts (fun C hC x x' hx => hs C hC _ _ fun z hz => ?_) ν⟩
  exact hr (by rw [← hC, ← (mem_powersetCard.1 z.2.2).2]; exact card_le_card hz) _ (mem_powersetCard.1 z.2.2).2 _ _
    fun i hi => congrFun (hx i (hz hi)) z.1

theorem square_eq {F : Type} [Field F] {N : ℕ} (S : Finset (Fin N)) (x : Fin N → F) :
    square S x = ∑ e ∈ powersetCard 2 S, 2 * ∏ i ∈ e, x i + ∑ i ∈ S, x i ^ 2 := by
  unfold square
  induction S using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert i S hi ih =>
    have e : ∑ k ∈ S, 2 * ∏ j ∈ ({i, k} : Finset (Fin N)), x j = 2 * x i * ∑ k ∈ S, x k := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by rw [prod_pair fun e : i = k => hi (e ▸ hk), mul_assoc]
    rw [sum_pairs_insert hi, sum_insert hi, sum_insert hi, add_sq, ih, e]
    ring

theorem one_le_count {N T g : ℕ} (hg : 1 ≤ g) (hgT : g ≤ T) (hN : T ≤ N) : 1 ≤ (N - T + 1) * least N T g := by
  have hm : (N - T + 1 : ℚ) ≠ 0 := by
    have : (T : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have lt : (T - 1).choose g < N.choose g := by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have h1 := Nat.choose_le_choose (g + 1) hN
    have h2 := Nat.choose_pos (show g ≤ T by omega)
    rw [Nat.choose_succ_succ'] at h1
    rw [Nat.add_sub_cancel]
    omega
  have lt' : (((T - 1).choose g : ℕ) : ℚ) + 1 ≤ N.choose g := by exact_mod_cast lt
  rw [least, mul_div_cancel₀ _ hm]
  linarith

theorem storesExist : StoresExist := by
  intro P N T _ hT hN hP
  refine ⟨?_, fun Y _ target => ?_⟩
  · exact met_of_terms (by omega) (by omega) hN (by rwa [ZMod.card]) (fun e x => 2 * ∏ i ∈ e, x i) (fun _ y => y ^ 2)
      (fun _ e _ x x' hx => congrArg (2 * ·) (prod_congr rfl hx)) fun S _ x => square_eq S x
  · refine met_of_terms (by omega) (by omega) hN (by rwa [ZMod.card]) target (fun _ _ => 0) (fun h => by omega)
      fun S hS x => ?_
    rw [← hS, powersetCard_self, sum_singleton, sum_const_zero, add_zero]

theorem sum_sign {F V α : Type} [Field F] [AddCommGroup V] [DecidableEq α] (E : V → F) (v : V) (hv : v + v = 0)
    (S : Finset α) (hS : S.Nonempty) (u : V) :
    ∑ A ∈ S.powerset, (-1) ^ A.card * E (u + A.card • v) = 2 ^ (S.card - 1) * (E u - E (u + v)) := by
  induction hS using Finset.Nonempty.cons_induction generalizing u with
  | singleton i =>
    rw [show ({i} : Finset α).powerset = {∅, {i}} from by ext; simp [subset_singleton_iff],
      sum_pair (singleton_ne_empty i).symm]
    simp [sub_eq_add_neg]
  | cons i S hi hS ih =>
    rw [cons_eq_insert, sum_powerset_insert hi, ih, card_insert_of_notMem hi,
      sum_congr rfl (g := fun A => -((-1) ^ A.card * E (u + v + A.card • v))) fun A hA => by
        rw [card_insert_of_notMem fun h => hi (mem_powerset.1 hA h), succ_nsmul', ← add_assoc]; ring,
      sum_neg_distrib, ih, add_assoc, hv, add_zero]
    obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
    rw [hn, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring

theorem bitsAreCoins : BitsAreCoins := by
  intro P N T n _ E hT target
  have twice : ∀ k : Fin n, (Pi.single k 1 : Fin n → ZMod 2) + Pi.single k 1 = 0 := fun k => by
    rw [← Pi.single_add, show (1 : ZMod 2) + 1 = 0 from rfl, Pi.single_zero]
  have key : ∀ (S : Finset (Fin N)) (b : Fin N → Fin n → ZMod 2) (k : Fin n), S.card = T →
      mixed S (fun i => b i + Pi.single k 1) b (target S) =
        2 ^ (T - 1) * (E (∑ i ∈ S, b i) - E (∑ i ∈ S, b i + Pi.single k 1)) := by
    intro S b k hS
    rw [← hS, ← sum_sign E _ (twice k) S (card_pos.1 (by omega))]
    refine sum_congr rfl fun A hA => congrArg _ (congrArg E ?_)
    rw [sum_congr rfl (g := fun i => b i + if i ∈ A then Pi.single k 1 else 0) fun i _ => by split_ifs <;> simp [*],
      sum_add_distrib, sum_ite_mem, inter_eq_right.2 (mem_powerset.1 hA), sum_const]
  refine ⟨key, fun hP ⟨u, v, huv⟩ => ⟨fun S _ x x' hx => congrArg E (sum_congr rfl hx), fun S hS => ?_⟩⟩
  obtain ⟨w, k, hw⟩ : ∃ w k, E w ≠ E (w + Pi.single k 1) := by
    by_contra hn
    push Not at hn
    have all : ∀ (K : Finset (Fin n)) (w : Fin n → ZMod 2), E (w + ∑ k ∈ K, Pi.single k 1) = E w := fun K w => by
      induction K using Finset.induction_on with
      | empty => simp
      | insert k K hk ih => rw [sum_insert hk, add_comm (Pi.single k 1), ← add_assoc, ← hn, ih]
    refine huv ((all (univ.filter fun k => u k ≠ v k) u).symm.trans (congrArg E (funext fun k => ?_)))
    rw [Pi.add_apply, Finset.sum_apply, sum_congr rfl fun j _ => Pi.single_apply j 1 k, sum_ite_eq]
    simp only [mem_filter, mem_univ, true_and]
    generalize u k = a, v k = b
    revert a b
    decide
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
  refine ⟨_, Pi.single i w, (key S _ k hS).trans_ne ?_⟩
  rw [sum_pi_single', if_pos hi]
  refine mul_ne_zero (pow_ne_zero _ fun e => hP ?_) (sub_ne_zero.2 hw)
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 P).1 (by exact_mod_cast e))

theorem counts : Counts := by
  have c1 : Nat.choose 25 17 = 1081575 := by decide +kernel
  have c2 : Nat.choose 25 9 = 2042975 := by decide +kernel
  have l1 : least 25 17 2 = 20 := by norm_num [least, Nat.choose]
  have l2 : least 25 17 17 = 120175 := by norm_num [least, c1]
  refine ⟨fun N T g => one_le_count, fun N T hT hN => ?_, l1, l2, ?_, Moulin.prime_P, by norm_num [l1, c2],
    by norm_num [l2, c2]⟩
  · have hm : (N - T + 1 : ℚ) ≠ 0 := by
      have : (T : ℚ) ≤ N := by exact_mod_cast hN
      linarith
    rw [least, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hT, div_eq_iff hm]
    push_cast
    ring
  · rw [l1, Nat.ceil_eq_iff (by norm_num)]
    norm_num

end LowerBounds.CoinStores

end
