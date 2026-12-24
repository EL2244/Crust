import Refine.GlazeLasting.Statement.Modelled
import Refine.GlazeLasting.Proof.Coin.Honest.Values
import Glaze.Lasting.Proof.Lane
/-! # The program computes the score -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Glaze (F)
open Layout (value)
open Finset
open _root_.Glaze.Lasting (root)

theorem bit_ind {a q : F} (h : a ≠ 0 ∧ q = a ^ 2) : (oneHalf * (root q)⁻¹) • a + oneHalf • (1 : F) = ind (decide (root q = a)) := by
  have sq := Glaze.Lasting.root_sq Glaze.Lasting.seven_no_square (show IsSquare q from ⟨a, by rw [h.2, sq]⟩)
  simp only [smul_eq_mul]
  by_cases e : root q = a
  · rw [ind_true (by simpa), e, mul_assoc, inv_mul_cancel₀ h.1]; linear_combination half_two
  · rw [ind_false (by simpa), (sq_eq_sq_iff_eq_or_eq_neg.1 (sq.trans h.2)).resolve_left e, mul_assoc, inv_neg, neg_mul, inv_mul_cancel₀ h.1]; ring
/-- The number with the bits b from place a on. -/
def digits (b : ℕ → Bool) (a e : ℕ) : ℕ := ∑ i ∈ range e, 2 ^ i * (b (a + i)).toNat
theorem digits_bits (b : ℕ → Bool) (a) {e} (he : e = 3 ∨ e = 4) : digits b a e < 2 ^ e ∧ ∀ i < e, (2 ^ i &&& digits b a e = 2 ^ i ↔ b (a + i)) := by
  have key : ∀ x y z w : Bool, let v := x.toNat + 2 * y.toNat + 4 * z.toNat; let u := v + 8 * w.toNat
      v < 8 ∧ u < 16 ∧ (1 &&& v = 1 ↔ x) ∧ (2 &&& v = 2 ↔ y) ∧ (4 &&& v = 4 ↔ z) ∧ (1 &&& u = 1 ↔ x) ∧ (2 &&& u = 2 ↔ y) ∧ (4 &&& u = 4 ↔ z) ∧ (8 &&& u = 8 ↔ w) := by decide
  have k := key (b (a + 0)) (b (a + 1)) (b (a + 2)) (b (a + 3))
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k
  rcases he with rfl | rfl <;> simp only [digits, sum_range_succ, sum_range_zero, Nat.zero_add, pow_zero, one_mul, pow_one, Nat.reducePow]
  · exact ⟨k1, fun i hi => by interval_cases i; exacts [k3, k4, k5]⟩
  · exact ⟨k2, fun i hi => by interval_cases i; exacts [k6, k7, k8, k9]⟩
theorem digits_split (b : ℕ → Bool) (a) {d} (hd : 3 ≤ d) : digits b a d = digits b a 3 + 8 * digits b (a + 3) (d - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [digits, sum_range_add, Nat.add_sub_cancel_left, digits, digits, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [pow_add, Nat.add_assoc]; ring)

variable {L : Layout} {far : ℕ} {a q : ℕ → F} (hL : L.Fits)
include hL in
theorem inv_start (h1 : a L.one = 1) (hq : ∀ i < L.sources, a i ≠ 0 ∧ q i = a i ^ 2) {b} (hb : b = fun i => decide (root (q i) = a i)) :
    Inv L.chain L.index L.tree far b (digits b L.chain 3) (digits b (L.chain + 3) (L.index - 3)) 0 (L.start a q) := by
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := hL
  have lo := digits_bits b L.chain (.inl rfl); have hi := digits_bits b (L.chain + 3) (e := L.index - 3) (by omega)
  have s : L.sources = L.chain + L.index := rfl
  intro x hx
  unfold Layout.start
  rw [fold_at (fun x : ℕ × F => x.1) (·.2) (G L.chain L.index L.tree far b (digits b L.chain 3) (digits b (L.chain + 3) (L.index - 3)) 0) x _ 0 fun T hT => ?_, if_pos]
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    have bit (i) (hi : i < L.sources) (e : L.bitCell i = x) : ∃ T : ℕ × F, ((∃ i, i < L.sources ∧ (L.bitCell i, (oneHalf * (root (q i))⁻¹) • a i + oneHalf • a L.one) = T) ∨
      T = (low 0, a L.one) ∨ T = (high 0, a L.one)) ∧ T.1 = x := ⟨_, .inl ⟨i, hi, rfl⟩, e⟩
    have one : ∀ S < 16, rank S ≤ 0 → S = 0 ∨ ∃ e < 4, S = 2 ^ e := by decide
    rcases hx with u | ⟨S, u, rfl, v⟩ | ⟨S, u, rfl, v⟩ | ⟨-, v⟩ | ⟨_, -, -, -, v⟩
    · exact bit x (by omega) (if_pos u)
    · rcases one S (by omega) v with rfl | ⟨e, -, rfl⟩
      · exact ⟨_, .inr (.inl rfl), rfl⟩
      · have : e < 3 := (Nat.pow_lt_pow_iff_right (by omega)).1 (show 2 ^ e < 2 ^ 3 from u)
        exact bit (L.chain + e) (by omega) (by rw [Layout.bitCell, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
    · rcases one S (by rcases c3 with e | e <;> rw [e] at u <;> omega) v with rfl | ⟨e, -, rfl⟩
      · exact ⟨_, .inr (.inr rfl), rfl⟩
      · have : e < L.index - 3 := (Nat.pow_lt_pow_iff_right (by omega)).1 u
        exact bit (L.chain + 3 + e) (by omega) (by rw [Layout.bitCell, if_neg (by omega), if_neg (by omega), show L.chain + 3 + e - L.chain - 3 = e by omega])
    · have := joinRound_le L.tree c1 c2; omega
    · omega
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with ⟨i, hi', rfl⟩ | rfl | rfl
    · dsimp only
      rw [h1, bit_ind (hq i hi'), show decide (root (q i) = a i) = b i by rw [hb], Layout.bitCell]
      split
      · have bs : base L.chain i ≤ i := by unfold base; split <;> omega
        have sn (k) : since L.tree 0 k = k := by unfold since; split <;> [simp; (split <;> omega)]
        rw [G, if_pos (by omega), sn]
        exact ind_congr ⟨fun u j v w => by rwa [show j = i by omega], fun u => u i (by omega) le_rfl⟩
      split
      · have : 2 ^ (i - L.chain) < 2 ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [G_low this, ind_congr (lo.2 _ (by omega)), show L.chain + (i - L.chain) = i by omega]
      · have : 2 ^ (i - L.chain - 3) < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [G_high this, ind_congr (hi.2 _ (by omega)), show L.chain + 3 + (i - L.chain - 3) = i by omega]
    · rw [G_low (by omega), h1, ind_true (Nat.zero_and _)]
    · rw [G_high (by omega), h1, ind_true (Nat.zero_and _)]

theorem value_append (c : ℕ → F) (s s' : Terms) : value c (s ++ s') = value c s + value c s' := by simp [value]
theorem count_ind {K m : ℕ} : ∑ i ∈ range m, ind (i < K) = (min K m : ℕ) := by
  have := telescope (fun i => (i : F)) (min_le_right K m)
  simp only [Nat.cast_succ, add_sub_cancel_left, one_mul, Nat.cast_zero, sub_zero] at this
  rw [← this]; exact sum_congr rfl fun i hi => ind_congr (by have := mem_range.1 hi; omega)
theorem ending_value {n d tree far b l h r c} (hn : 4 ≤ n ∧ n ≤ 23) (hd : d = 6 ∨ d = 7) (hr : r < 13) (hl : l < 8) (hh : h < 2 ^ (d - 3))
    (I : Inv n d tree far b l h r c) (hj : joinRound n tree ≤ r) (h3 : 3 ≤ r) : value c (ending n d) =
      (if ((List.range n).takeWhile b).length = n then (far : F) else ((List.range n).takeWhile b).length * ln2) + ((comb d)[l + 8 * h]! : ℕ) := by
  have k := lead b n; have k' := lead (fun i => b (half n + i)) (n - half n)
  generalize ((List.range n).takeWhile b).length = K at *
  have hf : half n < n ∧ 1 ≤ half n := by unfold half; omega
  have e1 : value c ((List.range (half n)).map (·, ln2)) = ln2 * (min K (half n) : ℕ) := by
    rw [← count_ind, mul_sum, value, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl fun i hi => ?_
    have := prefix_at hn hr I (by omega) (a := 0) (.inl ⟨rfl, rfl⟩) (mem_range.1 hi)
    simp only [Nat.zero_add] at this
    simp only [Function.comp, smul_eq_mul, this, ← ind_congr (k.2 i (by have := mem_range.1 hi; omega))]
  have tm (J) (h1 : 1 ≤ J) (h2 : J < 8) : c (term J) = ind (J &&& l = J) * cI d h J := (I _ (.inr (.inr (.inr (.inr ⟨J, h1, h2, rfl, h3⟩))))).trans (G_term h1)
  have e2 : cI d h 0 + value c ((List.range' 1 7).map fun I => (term I, 1)) = ((comb d)[l + 8 * h]! : ℕ) := by
    rw [← unhat (e := 3) (by simp) hl fun x => ((comb d)[x + 8 * h]! : ℕ)]
    simp only [List.range', List.map_cons, List.map_nil, value, List.sum_cons, List.sum_nil, one_smul, Nat.reduceAdd, Nat.reducePow, sum_range_succ, sum_range_zero,
      tm 1, tm 2, tm 3, tm 4, tm 5, tm 6, tm 7, Nat.reduceLeDiff, Nat.reduceLT, le_refl, ind_true (Nat.zero_and l), cI]
    ring
  have e3 := form_sum hd hh I (by omega) fun h => hat 3 (fun x => ((comb d)[x + 8 * h]! : ℕ)) 0 ^ 1
  rw [ending, value_append, value_append, form, value_along, e3, e1, I _ (.inr (.inr (.inr (.inl ⟨rfl, hj⟩)))), G_join, ← e2, pow_one]
  have lo : (∀ j < half n, b j) ↔ half n - 1 < K := by rw [k.2 _ (by omega)]; exact ⟨fun u j hj => u j (by omega), fun u j hj => u j (by omega)⟩
  by_cases w : half n - 1 < K
  · have e : K = half n + ups n b := by
      have up (i) (hi : i < n - half n) : half n + i < K ↔ i < ups n b := by
        rw [k.2 _ (by omega), show i < ups n b ↔ _ from k'.2 i hi]
        exact ⟨fun u j hj => u _ (by omega), fun u j hj => if v : j < half n then lo.2 w j v else by
          have := u (j - half n) (by omega); rwa [show half n + (j - half n) = j by omega] at this⟩
      have := up (ups n b); have := up (K - half n); have : ups n b ≤ n - half n := k'.1
      omega
    rw [ind_true (lo.2 w), min_eq_right (by omega), gamma, e, cI]
    split <;> push_cast <;> ring
  · rw [ind_false (mt lo.1 w), min_eq_left (by omega), if_neg (by omega), cI]; ring
end Coin

theorem Program.honest : Program.Honest := by
  intro L far a q t hL h1 h2 hq ht
  obtain ⟨b, hb⟩ : ∃ b, b = fun i => decide (Glaze.Lasting.root (q i) = a i) := ⟨_, rfl⟩
  have c := hL.2.2.2.2; have r := hL.rounds_le; have e := L.rounds_eq
  have lo := (Coin.digits_bits b L.chain (.inl rfl)).1; have hi := (Coin.digits_bits b (L.chain + 3) (e := L.index - 3) (by omega)).1
  have all : ∀ k ≤ L.rounds, Coin.Inv L.chain L.index L.tree far b _ _ k (L.cells far a q t k) := fun k hk => by
    induction k with
    | zero => exact Coin.inv_start hL h1 hq hb
    | succ k ih => rw [Coin.cells_ideal hL h1 h2 ht hk]; exact Coin.inv_step ⟨c.1, c.2.1⟩ c.2.2.1 (by omega) lo hi (ih (by omega))
  rw [Coin.last_ideal ht, Coin.ending_value ⟨c.1, c.2.1⟩ c.2.2.1 (by omega) lo hi (all _ le_rfl) (by omega) (by omega), ← Coin.digits_split b _ (by omega), ← hb]
  rfl

/-- Each run on whole values has values t as the claim asks. -/
theorem Program.opened (L : Layout) (far : ℕ) (a q : ℕ → Glaze.F) :
    ∃ t : ℕ → Glaze.F, ∀ j ≤ L.masks, t j = ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[j]! := by
  have same {t t' : ℕ → Glaze.F} {r} (hr : r ≤ L.rounds) (h : ∀ j < L.served r, t j = t' j) : L.opens far a q t r = L.opens far a q t' r := by
    unfold Layout.opens; rw [L.cells_congr far a q t hr h]
  have step : ∀ r ≤ L.rounds + 1, ∃ t : ℕ → Glaze.F, ∀ k < r, ∀ j < L.each k, t (L.served k + j) = (L.opens far a q t k)[j]! := fun r hr => by
    induction r with
    | zero => exact ⟨0, nofun⟩
    | succ r ih =>
      obtain ⟨t, ht⟩ := ih (by omega)
      have mono : ∀ k ≤ r, ∀ m, m ≤ k → L.served m ≤ L.served k := fun k hk m hm => by
        induction hm with
        | refl => rfl
        | step _ ih => exact (ih (by omega)).trans (by rw [Layout.served_succ (by omega)]; omega)
      refine ⟨fun i => if i < L.served r then t i else (L.opens far a q t r)[i - L.served r]!, fun k hk j hj => ?_⟩
      rw [same (t' := t) (by omega) fun i hi => if_pos (hi.trans_le (mono r le_rfl k (by omega)))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with u | rfl
      · have := mono r le_rfl (k + 1) u
        rw [Layout.served_succ (by omega)] at this
        rw [Layout.each, if_pos (by omega)] at hj
        exact (if_pos (by omega)).trans (ht k u j (by rwa [Layout.each, if_pos (by omega)]))
      · exact (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  obtain ⟨t, ht⟩ := step _ le_rfl
  refine ⟨t, fun j hj => ?_⟩
  have find : ∀ r ≤ L.rounds, j < L.served r + L.each r → ∃ k ≤ r, ∃ i < L.each k, j = L.served k + i := fun r hr => by
    induction r with
    | zero => exact fun h => ⟨0, le_rfl, j, by simpa [Layout.served_zero] using h, by simp [Layout.served_zero]⟩
    | succ r ih =>
      intro h
      by_cases u : j < L.served (r + 1)
      · obtain ⟨k, h1, h2⟩ := ih (by omega) (by rwa [Layout.each, if_pos (by omega), ← Layout.served_succ (by omega)])
        exact ⟨k, by omega, h2⟩
      · exact ⟨r + 1, le_rfl, j - L.served (r + 1), by omega, by omega⟩
  obtain ⟨k, hk, i, hi, rfl⟩ := find _ le_rfl (by rw [Layout.served_of_le le_rfl, Layout.each, if_neg (lt_irrefl _)]; omega)
  rw [Coin.opened_at hk hi]; exact ht k (by omega) i hi

end Refine.GlazeLasting
