import LowerBounds.Aggregate.Proof.Box
import LowerBounds.Aggregate.Statement.MLDSA
/-! # One value of w₁: the chance that an attempt gives it and passes

Once `w₁ = x` is fixed, the challenge is fixed, and each test is a condition on single coefficients. The tests on `z` and on
the low bits cut a box of the same size for every `x`. The limit on hints is paid by a second factorial moment. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false

/-- The share of the box that the tests on `z` and on the low bits leave. -/
def boxShare : ℝ := (1048183 / 1048576) ^ 1280 * (523383 / q) ^ 1536

variable (k : Key) (ct : Seed) (x : W1)
def e1 : Vec 5 Fq := scale (sampleInBall (k.ball ct)) (modq k.s.1)
def e2 : Vec 6 Fq := scale (sampleInBall (k.ball ct)) (modq k.s.2)
/-- `c t₀` over the integers. -/
def ct0 (t : Vec 6 Fq) (o : Out) : Vec 6 ℤ := scale (sampleInBall o) (low t)
def e3 : Vec 6 Fq := scale (sampleInBall (k.ball ct)) (modq (low k.t))
def zSet (i : Fin (5 * 256)) : Finset Fq := marked range20 (zMark (e1 k ct i)) (· = true)
def lowSet (i : Fin (6 * 256)) : Finset Fq := marked (cell (x i)) (lowMark (e2 k ct i) (e3 k ct i)) (· ≠ none)
def hintSet (i : Fin (6 * 256)) : Finset Fq := marked (cell (x i)) (lowMark (e2 k ct i) (e3 k ct i)) (· = some true)

theorem small1 (i) : Small (e1 k ct i) 196 := small_key _ (size_s1 k) i
theorem small2 (i) : Small (e2 k ct i) 196 := small_key _ (size_s2 k) i
theorem small3 (i) : Small (e3 k ct i) 200704 := small_low _ _ i
theorem e3_eq (i) : e3 k ct i = (ct0 k.t (k.ball ct) i : Fq) := by rw [e3, scale_modq]; rfl

theorem card_zSet (i) : #(zSet k ct i) = 1048183 := by
  obtain ⟨m, hm, h1⟩ := small1 k ct i
  rw [show zSet k ct i = span _ 1048183 from Finset.ext fun s => by
    rw [zSet, mem_marked, hm]; exact zMark_iff h1 s, card_span _ (by norm_num [q])]

theorem card_lowSet (i) : #(lowSet k ct x i) = 523383 := by
  obtain ⟨m, hm, h1⟩ := small2 k ct i
  obtain ⟨m', hm', h2⟩ := small3 k ct i
  obtain ⟨n₁, n₂, h, -, hp⟩ := low_pieces (x i) h2
  rw [show lowSet k ct x i = span _ 523383 from Finset.ext fun s => by
    rw [lowSet, mem_marked, mem_cell', hm, hm']; exact (hp m h1 s).2.2, card_span _ (by norm_num [q])]

theorem card_hintSet (i) : #(hintSet k ct x i) ≤ (ct0 k.t (k.ball ct) i).natAbs := by
  obtain ⟨m, hm, h1⟩ := small2 k ct i
  have h2 : |ct0 k.t (k.ball ct) i| ≤ 200704 := abs_scale_low _ _ i
  have hl := least_cases (x i)
  set e := ct0 k.t (k.ball ct) i with he
  have h3 := abs_le.1 h2
  refine (card_le_card (t := span (523776 * (x i).val + m + if 0 ≤ e then 261692 - e else -261691) e.natAbs)
    fun s hs => ?_).trans (card_span _ (by unfold q; omega)).le
  rw [hintSet, mem_marked, mem_cell', hm, e3_eq, ← he, lowMark_iff h1 h2] at hs
  obtain ⟨l, l0, l1, rfl, hh⟩ := hs
  simp only [Bool.true_eq_false, false_iff] at hh
  exact mem_span.2 ⟨_, by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩

/-- The tests on `z` and on the low bits, with `w₁ = x`. -/
def InBox (y : Nonce) : Prop := (∀ i, y.val i ∈ zSet k ct i) ∧ ∀ i, k.A.app y.val i ∈ lowSet k ct x i

/-- The number of places with a property. -/
def count {ι : Type} [Fintype ι] (m : ι → Prop) : ℕ := #{i | m i}
theorem count_congr {ι : Type} [Fintype ι] {m m' : ι → Prop} (h : ∀ i, m i ↔ m' i) : count m = count m' := by
  rw [show m = m' from funext fun i => propext (h i)]
theorem weight_eq (h : Vec 6 Bool) : weight h = count fun i => h i = true := by
  unfold weight count; congr!

/-- An attempt gives `x` and passes exactly if it lies in the box and has at most 55 hints. -/
theorem pass_iff (y : Nonce) : commit k y = x ∧ (respond k y ct).isSome ↔
    InBox k ct x y ∧ (count fun i => k.A.app y.val i ∈ hintSet k ct x i) ≤ 55 := by
  have h3 : size (centred (e3 k ct)) < 261888 := by
    have a : size (ct0 k.t (k.ball ct)) ≤ 200704 := Regularity.size_le_iff.2 (abs_scale_low _ _)
    have b : size (centred (modq (ct0 k.t (k.ball ct)))) ≤ size (ct0 k.t (k.ball ct)) := Common.size_centred_modq _
    rw [e3, scale_modq]
    exact lt_of_le_of_lt (b.trans a) (by norm_num)
  have r : (respond k y ct).isSome ↔ (∀ i, zMark (e1 k ct i) (y.val i) = true) ∧
      (∀ i, |lo (k.A.app y.val i - e2 k ct i)| < 261888 - 196) ∧
      (count fun i => hint (-e3 k ct i) (k.A.app y.val i - e2 k ct i + e3 k ct i) = true) ≤ 55 := by
    simp only [respond, Option.isSome_ite]
    rw [Regularity.size_lt_iff (by norm_num), Regularity.size_lt_iff (by norm_num), weight_eq]
    refine and_congr (forall_congr' fun i => by simp only [zMark, decide_eq_true_eq]; rfl)
      (and_congr (forall_congr' fun i => ?_) ((and_iff_right h3).trans (by simp only [makeHint_form, highBits_form]; rfl)))
    rw [Int.abs_eq_natAbs]
    rewrite [lowBits_form]
    show (lo (k.A.app y.val i - e2 k ct i)).natAbs < _ ↔ _
    omega
  rw [r]
  simp only [InBox, zSet, lowSet, hintSet, mem_marked, mem_cell', val_mem, true_and, commit, funext_iff, highBits_apply,
    lowMark, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not, forall_and]
  constructor
  · rintro ⟨h1, h2, h4, h5⟩
    exact ⟨⟨h2, h1, h4⟩, (count_congr fun i => by rw [if_pos (h4 i), Option.some.injEq, and_iff_right (h1 i)]).trans_le h5⟩
  · rintro ⟨⟨h2, h1, h4⟩, h5⟩
    exact ⟨h1, h2, h4, (count_congr fun i => by rw [if_pos (h4 i), Option.some.injEq, and_iff_right (h1 i)]).trans_le h5⟩

theorem box_sets (Ws : Vec 6 (Finset Fq)) (hW : ∀ i, Ws i = lowSet k ct x i ∨ Ws i = hintSet k ct x i) :
    |(Pr fun y : Nonce => (∀ i, y.val i ∈ zSet k ct i) ∧ ∀ i, k.A.app y.val i ∈ Ws i) -
      boxShare * ∏ i, (#(Ws i) / 523383 : ℝ)| ≤ cellShare * fine k.A := by
  have h := box k.A (zSet k ct) Ws (fun i => card_pos.1 (by rw [card_zSet]; norm_num)) (fun i s hs => (mem_marked.1 hs).1)
    (fun i v => hat_range (small1 k ct i) (· = true) v) fun i v => by
      rcases hW i with e | e <;> rw [e]
      · exact hat_cell (small2 k ct i) (small3 k ct i) (· ≠ none) v
      · exact hat_cell (small2 k ct i) (small3 k ct i) (· = some true) v
  have e : (∏ i, (#(zSet k ct i) / 1048576 : ℝ)) * ∏ i, (#(Ws i) / q : ℝ) = boxShare * ∏ i, (#(Ws i) / 523383 : ℝ) := by
    simp only [card_zSet]
    rw [boxShare, mul_assoc, pow_eq_prod, prod_mul_div, prod_const, card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact congrArg _ (prod_congr rfl fun i _ => by field_simp)
  rwa [e] at h

theorem Pr_inBox : |Pr (InBox k ct x) - boxShare| ≤ cellShare * fine k.A := by
  unfold InBox
  have h := box_sets k ct x (lowSet k ct x) fun _ => .inl rfl
  simpa only [card_lowSet, Nat.cast_ofNat, div_self (show (523383 : ℝ) ≠ 0 by norm_num), prod_const_one, mul_one] using h

/-- The squared length of `c t₀` in units of the width of the passing interval. -/
def load (t : Vec 6 Fq) (o : Out) : ℝ := ∑ i, ((ct0 t o i : ℝ) / 523383) ^ 2

theorem Pr_two {i j : Fin (6 * 256)} (hij : i ≠ j) :
    (Pr fun y => InBox k ct x y ∧ k.A.app y.val i ∈ hintSet k ct x i ∧ k.A.app y.val j ∈ hintSet k ct x j) ≤
      boxShare * ((|(ct0 k.t (k.ball ct) i : ℝ)| / 523383) * (|(ct0 k.t (k.ball ct) j : ℝ)| / 523383)) +
        cellShare * fine k.A := by
  let Ws : Vec 6 (Finset Fq) := fun l => if l ∈ ({i, j} : Finset _) then hintSet k ct x l else lowSet k ct x l
  have h := (abs_le.1 (box_sets k ct x Ws fun l => by simp only [Ws]; split_ifs <;> simp)).2
  have c : ∀ l, (#(hintSet k ct x l) / 523383 : ℝ) ≤ |(ct0 k.t (k.ball ct) l : ℝ)| / 523383 := fun l => by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast card_hintSet k ct x l
  have e : ∏ l, (#(Ws l) / 523383 : ℝ) = (#(hintSet k ct x i) / 523383) * (#(hintSet k ct x j) / 523383) := by
    rw [← prod_pair (f := fun l => (#(hintSet k ct x l) / 523383 : ℝ)) hij]
    refine (prod_subset (subset_univ _) fun l _ hl => ?_).symm.trans (prod_congr rfl fun l hl => ?_)
    · simp only [Ws, if_neg hl, card_lowSet]; norm_num
    · simp only [Ws, if_pos hl]
  have b0 : 0 ≤ boxShare := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _)
  have := mul_le_mul_of_nonneg_left (mul_le_mul (c i) (c j) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (div_nonneg (abs_nonneg _) (by norm_num))) b0
  refine (Pr_mono fun y hy => ⟨hy.1.1, fun l => ?_⟩).trans ((sub_le_iff_le_add'.1 h).trans (by rw [e]; linarith))
  simp only [Ws]
  split_ifs with hl
  · rcases mem_insert.1 hl with rfl | hl
    · exact hy.2.1
    · rw [mem_singleton.1 hl]; exact hy.2.2
  · exact hy.1.2 l

theorem pairs_le {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ a ∈ (univ : Finset ι).offDiag, p a.1 * p a.2 ≤ Fintype.card ι * ∑ i, p i ^ 2 :=
  calc _ ≤ ∑ a ∈ (univ : Finset ι) ×ˢ univ, p a.1 * p a.2 :=
        sum_le_sum_of_subset_of_nonneg (fun a _ => by simp) fun a _ _ => mul_nonneg (hp _) (hp _)
    _ = (∑ i, p i) ^ 2 := by rw [sum_product, sq, sum_mul_sum]
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- More than 55 marked places give at least `56 · 55` ordered pairs of marked places. -/
theorem Pr_many {Z ι : Type} [Fintype Z] [Fintype ι] (E : Z → Prop) (m : ι → Z → Prop) :
    (Pr fun z => E z ∧ 55 < count fun i => m i z) ≤
      (∑ a ∈ (univ : Finset ι).offDiag, Pr fun z => E z ∧ m a.1 z ∧ m a.2 z) / 3080 := by
  simp only [Pr_eq_Ex]
  rw [← Ex_sum, div_eq_mul_inv, ← Ex_mul_const]
  refine Ex_mono fun z => ?_
  split_ifs with h
  · have h1 : ({i | m i z} : Finset ι).offDiag ⊆ {a ∈ (univ : Finset ι).offDiag | E z ∧ m a.1 z ∧ m a.2 z} := fun a ha => by
      simp only [mem_offDiag, mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨ha.2.2, h.1, ha.1, ha.2.1⟩
    have h2 := card_le_card h1
    rw [offDiag_card] at h2
    have h3 : 3080 ≤ #{i | m i z} * #{i | m i z} - #{i | m i z} := by
      have : 55 < #{i | m i z} := h.2
      have : 56 * #{i | m i z} ≤ #{i | m i z} * #{i | m i z} := Nat.mul_le_mul_right _ this
      omega
    rw [← div_eq_mul_inv, one_le_div (by norm_num)]
    have h4 := (Nat.cast_le (α := ℝ)).2 (h3.trans h2)
    rw [← sum_boole, Nat.cast_ofNat] at h4
    convert h4
  · exact mul_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by norm_num)

/-- The chance of giving `x` and passing, from above and from below. -/
theorem pass_bounds (hf : 0 ≤ cellShare * fine k.A) :
    boxShare * (1 - 1536 / 3080 * load k.t (k.ball ct)) - 768 * (cellShare * fine k.A) ≤
        (Pr fun y => commit k y = x ∧ (respond k y ct).isSome) ∧
      (Pr fun y => commit k y = x ∧ (respond k y ct).isSome) ≤ boxShare + cellShare * fine k.A := by
  obtain ⟨h1, h2⟩ := abs_le.1 (Pr_inBox k ct x)
  rw [Pr_congr (pass_iff k ct x)]
  refine ⟨?_, (Pr_mono fun y hy => hy.1).trans (by linarith)⟩
  have h3 : Pr (InBox k ct x) ≤ (Pr fun y => InBox k ct x y ∧ (count fun i => k.A.app y.val i ∈ hintSet k ct x i) ≤ 55) +
      Pr fun y => InBox k ct x y ∧ 55 < count fun i => k.A.app y.val i ∈ hintSet k ct x i :=
    (Pr_mono fun y hy => by rw [← and_or_left]; exact ⟨hy, le_or_gt _ _⟩).trans (Pr_or _ _)
  have h4 := Pr_many (InBox k ct x) fun i (y : Nonce) => k.A.app y.val i ∈ hintSet k ct x i
  have h5 := sum_le_sum (s := (univ : Finset (Fin (6 * 256))).offDiag) fun a ha => Pr_two k ct x (mem_offDiag.1 ha).2.2
  rw [sum_add_distrib, ← mul_sum, sum_const, offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 := pairs_le (fun i => |(ct0 k.t (k.ball ct) i : ℝ)| / 523383) fun i => div_nonneg (abs_nonneg _) (by norm_num)
  simp only [div_pow, sq_abs, Fintype.card_fin] at h6
  have b0 : 0 ≤ boxShare := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _)
  have h7 := mul_le_mul_of_nonneg_left h6 b0
  simp only [load, div_pow]
  push_cast at h5 h7
  linarith
end LowerBounds.Aggregate.MLDSA
