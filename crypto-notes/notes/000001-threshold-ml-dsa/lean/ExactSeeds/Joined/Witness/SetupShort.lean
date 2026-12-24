import ExactSeeds.Proof.LinesShort
import ExactSeeds.Proof.BatchDraw
import ExactSeeds.Proof.BatchPlain
/-! # The chance that a part of a batch stays short -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.Proof.Batch
open scoped ENNReal BigOperators

/-- The number of kept values in a vector. -/
def counted {α : Type} {n : ℕ} (keep : α → Prop) (s : Fin n → α) : ℕ := #{i | keep (s i)}
/-- An exact binomial tail bounds the chance that fewer than `N` of `n` values are kept. -/
theorem short_tail {α : Type} [Fintype α] [Nonempty α] (keep : α → Prop) {a b n N : ℕ} (hb : Fintype.card α = b)
    (ha : #{x | keep x} + a = b) (hN : N ≤ n) (h : b ^ n * 2 ^ 100 ≤ 2 ^ 62 * b ^ n + lowCount a b n (n - N) * 2 ^ 100) :
    mean (unif (Fin n → α)) (fun s => ind (counted keep s < N)) ≤ 1 / 2 ^ 38 := by
  unfold counted
  have b0 : 0 < b := hb ▸ Fintype.card_pos
  have hd : #{x | ¬ keep x} = a := by
    have := card_filter_add_card_filter_not (s := (univ : Finset α)) keep
    rw [card_univ, hb, ← ha] at this
    exact Nat.add_left_cancel this
  have hk : #{x | keep x} = b - a := by omega
  have hc : #{s : Fin n → α | #{i | keep (s i)} < N} = ∑ S : Finset (Fin n) with n - N < #(S ∩ univ), a ^ #S * (b - a) ^ (n - #S) := by
    rw [card_eq_sum_card_fiberwise (t := {S : Finset (Fin n) | n - N < #(S ∩ univ)})
      (f := fun s => ({i | ¬ keep (s i)} : Finset (Fin n)))]
    · refine sum_congr rfl fun S hS => ?_
      rw [← hd, hd, ← hk, ← hd, ← card_dropped keep n S]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, inter_univ, and_iff_right_iff_imp] at hS ⊢
      intro e
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => keep (s i)
      rw [e, card_univ, Fintype.card_fin] at this; omega
    · intro s hs
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => keep (s i)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, inter_univ, card_univ, Fintype.card_fin] at hs this ⊢
      omega
  have hp : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hr : (#{s : Fin n → α | #{i | keep (s i)} < N} : ℝ) / (b : ℝ) ^ n = ExactSeeds.Proof.tail n (n - N) (a / b) := by
    have := sum_setWeight_gt (a / b : ℝ) (univ : Finset (Fin n)) (n - N)
    rw [card_univ, Fintype.card_fin] at this
    rw [← this, hc, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun S _ => ?_
    have hS : #S ≤ n := by simpa using card_le_univ S
    have h1 : (1 : ℝ) - a / b = (b - a) / b := by field_simp
    have h2 : (b : ℝ) ^ n = b ^ #S * b ^ (n - #S) := by rw [← pow_add]; congr 1; omega
    rw [setWeight, Fintype.card_fin, h1, h2, div_pow, div_pow]
    push_cast [Nat.cast_sub (show a ≤ b by omega)]
    field_simp
  have ht := tail_le_of b0 (by omega) h
  rw [← hr, div_le_div_iff₀ hp (by positivity)] at ht
  have hn : #{s : Fin n → α | #{i | keep (s i)} < N} * 2 ^ 38 ≤ b ^ n := by
    have : (#{s : Fin n → α | #{i | keep (s i)} < N} : ℝ) * 2 ^ 38 ≤ (b : ℝ) ^ n := by push_cast at ht; linarith
    exact_mod_cast this
  rw [mean_ind, unif_event, Fintype.card_fun, hb, Fintype.card_fin, ENNReal.div_le_iff (by simp [b0.ne']) (by simp), one_div,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast hn
theorem pick_of_count {α : Type} {n t : ℕ} {keep : α → Prop} {s : Fin n → α} {k : ℕ → Prop} (e : ∀ i : Fin n, k i ↔ keep (s i))
    (h : t < counted keep s) : pick n k t ≠ none := by
  have e : counted keep s = ((List.range n).filter fun l => k l).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), counted, ← card_map Fin.valEmbedding]
    congr 1
    ext l
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq, ← e]
    exact ⟨fun ⟨i, a, b⟩ => b ▸ ⟨i.2, a⟩, fun ⟨a, b⟩ => ⟨⟨l, a⟩, b, rfl⟩⟩
  rw [pick, List.getElem?_eq_getElem (e ▸ h)]
  exact Option.some_ne_none _
theorem mean_unif_at {ι : Type} [Finite ι] {β : ι → Type} [∀ i, Finite (β i)] (i : ι) {_ : Fintype ((j : ι) → β j)}
    {all : Nonempty ((j : ι) → β j)} {_ : Fintype (β i)} {_ : Nonempty (β i)} (g : β i → ℝ≥0∞) :
    mean (unif ((j : ι) → β j)) (fun d => g (d i)) = mean (unif (β i)) g := by
  have := Fintype.ofFinite ((j : {j // j ≠ i}) → β j)
  have : Nonempty ((j : {j // j ≠ i}) → β j) := all.map fun d j => d j
  refine Eq.trans ?_ ((mean_unif_prod (β := (j : {j // j ≠ i}) → β j) fun x => g x.1).trans (by simp only [mean_const]))
  rw [← unif_map_equiv (Equiv.piSplitAt i β), mean_map]
  rfl

variable {N : ℕ} (G : Batch.Program N) (r : BatchReq N)
/-- The tops that open, from uniform residues. -/
theorem mean_tops (φ : (ℕ → ℕ) → (Use → ℕ → Option ℕ) → ℝ≥0∞) : mean (openings G r) (fun o => φ o.top o.digit) =
    mean (unif (Fin (G.lines r) → Fq)) fun y => mean (unif ((u : Use) → Fin (G.digits r u) → Fp)) fun d =>
      φ (topOf G r (spread 0 y)) (shownOf G r fun u => spread 0 (d u)) := by
  simp only [openings, draw_eq, mean_bind, mean_bind', mean_pure, mean_pure', mean_const]
  rw [mean_many_unif]
  rfl
/-- If enough lines are kept, all new parts and attempts are filled. -/
theorem fills_of_counts (y : Fin (G.lines r) → Fq) (d : (u : Use) → Fin (G.digits r u) → Fp)
    (lines : 768 * r.kept + 512 * r.fresh ≤ counted (window G.k · ≠ 0) y)
    (digits : ∀ u : Use, (G.lay u.1).slots * made r u.1 ≤ counted (fun s : Fp => shown u.bits (s.val + 3) ≠ none) (d u))
    (P : Part) (i : ℕ) (hi : i < made r P) :
    Opened.Fills G ⟨topOf G r (spread 0 y), 0, shownOf G r fun u => spread 0 (d u), fun _ _ _ => none, 0⟩ r P i := by
  refine ⟨hi, fun e j hj => ?_, fun h t ht => ?_⟩
  · rw [digitAt, if_pos ⟨hi, hj⟩]
    exact pick_of_count (fun l => by simp only [shownOf, spread, l.2, if_true, dif_pos]) ((Nat.add_lt_add_left hj _).trans_le
      ((Nat.mul_succ ..).symm.le.trans ((Nat.mul_le_mul_left _ hi).trans (digits (P, e)))))
  · rw [lineAt, if_pos ⟨hi, ht⟩]
    refine pick_of_count (fun l => by simp only [topOf, spread, l.2, if_true, dif_pos]) (lt_of_lt_of_le ?_ lines)
    cases P <;> simp only [first, made, Part.width, Part.height, reduceCtorEq, if_true, if_false, ne_eq, not_true] at * <;> omega
/-- The chance that some part stays short is at most the sum of the chances that a stock of lines runs short. -/
theorem short_chance : mean (openings G r) (fun o => ind (¬ ∀ P, ∀ i < made r P, o.Fills G r P i)) ≤
    mean (unif (Fin (G.lines r) → Fq)) (fun s => ind (counted (window G.k · ≠ 0) s < 768 * r.kept + 512 * r.fresh)) +
    ∑ u : Use, mean (unif (Fin (G.digits r u) → Fp)) fun s =>
      ind (counted (fun s : Fp => shown u.bits (s.val + 3) ≠ none) s < (G.lay u.1).slots * made r u.1) := by
  refine (mean_tops G r fun top digit => ind (¬ ∀ P, ∀ i < made r P,
    Opened.Fills G ⟨top, 0, digit, fun _ _ _ => none, 0⟩ r P i)).trans_le ?_
  rw [← mean_add_const]
  refine mean_mono _ fun y _ => (mean_ind_mono (E' := fun d => counted (window G.k · ≠ 0) y < 768 * r.kept + 512 * r.fresh ∨
    ∃ u ∈ (univ : Finset Use), counted (fun s : Fp => shown u.bits (s.val + 3) ≠ none) (d u) < (G.lay u.1).slots * made r u.1) _
    fun d _ h => ?_).trans ((mean_ind_or_le _ _ _).trans (add_le_add (mean_const _ _).le
      ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun u _ => le_of_eq ?_))))
  · by_contra k
    simp only [not_or, not_exists, mem_univ, true_and, not_lt] at k
    exact h (fills_of_counts G r y d k.1 k.2)
  · exact mean_unif_at (β := fun u => Fin (G.digits r u) → Fp) u fun s =>
      ind (counted (fun s : Fp => shown u.bits (s.val + 3) ≠ none) s < (G.lay u.1).slots * made r u.1)

end ExactSeeds.Joined.Witness
