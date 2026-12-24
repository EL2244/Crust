import Ml87.Glaze.Centred.JointTest.Proof.Share.Plan
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Counts` at the constants of ML-DSA-87.
/-! # The share of admissible challenges: counts of tuples of roots -/
noncomputable section
namespace JointTest.Share
open Finset Classical Function
set_option linter.constructorNameAsVariable false
namespace Count

/-! ## The number of tuples -/
def apart (n : ℕ) : Finset (Fin n → Fin 256) := {l | ∀ i j, i ≠ j → l i ≠ l j ∧ l i ≠ (l j).rev}
theorem mem_apart {n} {l : Fin n → Fin 256} : l ∈ apart n ↔ ∀ i j, i ≠ j → l i ≠ l j ∧ l i ≠ (l j).rev := by
  rw [apart, mem_filter_univ]
theorem apart_zero : #(apart 0) = 1 := by
  rw [apart, filter_true_of_mem fun _ _ i => i.elim0, card_univ, Fintype.card_unique]
theorem mem_tuples {l} : l ∈ tuples ↔ ∀ i j, i ≠ j → l i ≠ l j ∧ l i ≠ (l j).rev := by
  rw [tuples, mem_filter_univ]
attribute [local irreducible] apart tuples
theorem ne_rev (x : Fin 256) : x ≠ x.rev := fun e => by have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega
theorem card_free {n} {l : Fin n → Fin 256} (h : l ∈ apart n) : #{x | ∀ j, x ≠ l j ∧ x ≠ (l j).rev} = 256 - 2 * n := by
  rw [mem_apart] at h
  have inj : Injective l := fun i j e => by_contra fun ne => (h i j ne).1 e
  have d : Disjoint (univ.image l) (univ.image fun j => (l j).rev) := disjoint_left.2 fun x a b => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 a
    obtain ⟨j, -, e⟩ := mem_image.1 b
    by_cases c : i = j
    · subst c; exact ne_rev _ e.symm
    · exact (h i j c).2 e.symm
  have e : ({x | ∀ j, x ≠ l j ∧ x ≠ (l j).rev} : Finset (Fin 256)) = (univ.image l ∪ univ.image fun j => (l j).rev)ᶜ := by
    ext x
    simp only [mem_filter_univ, mem_compl, mem_union, mem_image, mem_univ, true_and, not_or, not_exists, forall_and, ne_eq, eq_comm]
  rw [e, card_compl, card_union_of_disjoint d, card_image_of_injective _ inj,
    card_image_of_injective _ fun i j e => inj (Fin.rev_injective e), card_univ, Fintype.card_fin, Fintype.card_fin, two_mul]
theorem cons_mem {n} {l : Fin n → Fin 256} {x} : (Fin.cons x l : Fin (n + 1) → Fin 256) ∈ apart (n + 1) ↔
    l ∈ apart n ∧ ∀ j, x ≠ l j ∧ x ≠ (l j).rev := by
  simp only [mem_apart]
  refine ⟨fun h => ⟨fun i j ne => h i.succ j.succ fun e => ne (Fin.succ_injective _ e), fun j => h 0 j.succ (Fin.succ_ne_zero j).symm⟩,
    fun ⟨a, b⟩ i j ne => ?_⟩
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => exact absurd rfl ne
    | succ j => exact b j
  | succ i => cases j using Fin.cases with
    | zero => exact ⟨(b i).1.symm, fun e => (b i).2 (Fin.rev_eq_iff.1 (Eq.symm e))⟩
    | succ j => exact a i j fun e => ne (congrArg _ e)
theorem card_succ (n : ℕ) : #(apart (n + 1)) = #(apart n) * (256 - 2 * n) := by
  rw [card_eq_sum_card_fiberwise (f := Fin.tail) (t := apart n) fun l h => (cons_mem.1 (by rw [Fin.cons_self_tail]; exact h)).1,
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun l h => ?_
  rw [← card_free h]
  refine card_bij (fun a _ => a 0) (fun a ha => ?_) (fun a ha b hb e => ?_) fun x hx => ⟨Fin.cons x l, ?_, rfl⟩
  · obtain ⟨m, rfl⟩ := mem_filter.1 ha
    exact (mem_filter_univ _).2 (cons_mem.1 (by rw [Fin.cons_self_tail]; exact m)).2
  · rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, (mem_filter.1 ha).2, (mem_filter.1 hb).2, e]
  · exact mem_filter.2 ⟨cons_mem.2 ⟨h, (mem_filter_univ _).1 hx⟩, Fin.tail_cons ..⟩
theorem card_tuples : #tuples = 256 * 254 * 252 * 250 * 248 := by
  have e : tuples = apart 5 := Finset.ext fun _ => mem_tuples.trans mem_apart.symm
  have := card_succ 0; have := card_succ 1; have := card_succ 2; have := card_succ 3; have := card_succ 4
  simp only [e, apart_zero, Nat.reduceAdd, *]

/-! ## Terms that can count -/
theorem spread_le (β : Deg) : spread β ≤ size β := sum_le_sum fun i _ => by rw [skew]; omega
theorem exists_skew {β : Deg} (h : ¬ Level β) : ∃ i, skew β i ≠ 0 := by
  obtain ⟨i, h⟩ := not_forall.1 h
  exact ⟨i, by rw [skew]; omega⟩
theorem two_le {β : Deg} {i j} (ne : i ≠ j) : (skew β i).natAbs + (skew β j).natAbs ≤ spread β :=
  (sum_pair (f := fun k => (skew β k).natAbs) ne).symm.trans_le (sum_le_sum_of_subset (subset_univ _))
theorem never {l β} (hl : l ∈ tuples) (small : size β ≤ 20) (h : ¬ Level β) (r : Res l β) :
    (∃ i j, i ≠ j ∧ skew β i ≠ 0 ∧ skew β j ≠ 0) ∧ 4 ≤ spread β := by
  obtain ⟨i, hi⟩ := exists_skew h
  have s := spread_le β
  have two : ∃ j, i ≠ j ∧ skew β j ≠ 0 := by
    by_contra! c
    rw [Res, Fintype.sum_eq_single i fun j ne => by rw [c j ne.symm, zero_mul]] at r
    have co : IsCoprime ((2 : ℤ) ^ 9) (2 * (l i).val + 1) := IsCoprime.pow_left ⟨-(l i).val, 1, by ring⟩
    have := co.dvd_of_dvd_mul_right r
    have : (skew β i).natAbs ≤ spread β := single_le_sum (f := fun k => (skew β k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  obtain ⟨j, ne, hj⟩ := two
  refine ⟨⟨i, j, ne, hi, hj⟩, ?_⟩
  have par : (2 : ℤ) ∣ ∑ k, skew β k * (2 * (l k).val + 1) - (spread β : ℕ) := by
    rw [spread, Nat.cast_sum, ← sum_sub_distrib]
    refine dvd_sum fun k _ => ?_
    rw [show skew β k * (2 * (l k).val + 1) = 2 * (skew β k * (l k).val) + skew β k by ring]
    omega
  by_contra c
  have t := two_le (β := β) ne
  have e : spread β = 2 := by rw [Res] at r; omega
  have zero (k) (hk : k ≠ i ∧ k ≠ j) : skew β k = 0 := by
    have : ∑ m ∈ ({k, i, j} : Finset (Fin 5)), (skew β m).natAbs ≤ spread β := sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert (by simp [hk.1, hk.2]), sum_pair ne] at this
    omega
  rw [Res, Fintype.sum_eq_add i j ne fun k hk => by rw [zero k hk, zero_mul]] at r
  obtain ⟨a, b⟩ := mem_tuples.1 hl i j ne
  rw [Ne, Fin.ext_iff] at a b
  rw [Fin.val_rev] at b
  have := (l i).2; have := (l j).2
  obtain x | x : skew β i = 1 ∨ skew β i = -1 := by omega
  all_goals obtain y | y : skew β j = 1 ∨ skew β j = -1 := by omega
  all_goals rw [x, y] at r; omega

/-! ## Solutions of one and of two congruences -/
theorem card_line (d : ℤ) (x₀ : Fin 256) : #{x : Fin 256 | (256 : ℤ) ∣ d * (x.val - x₀.val)} ≤ Int.gcd d 256 := by
  obtain ⟨d', m, co, hd, hm⟩ := Int.exists_gcd_one (m := d) (n := 256) (Int.gcd_pos_of_ne_zero_right _ (by norm_num))
  generalize Int.gcd d 256 = g at hd hm
  have g0 : (0 : ℤ) < g := by
    rcases Nat.eq_zero_or_pos g with rfl | p
    · simp at hm
    · exact_mod_cast p
  have m0 : 0 < m := by nlinarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le m0.le
  have hm' : 256 = m * g := by exact_mod_cast hm
  have key (x : Fin 256) (h : (256 : ℤ) ∣ d * (x.val - x₀.val)) : x₀.val ≡ x.val [MOD m] := by
    rw [hm, hd, mul_right_comm] at h
    exact Nat.modEq_iff_dvd.2 ((Int.isCoprime_iff_gcd_eq_one.2 co).symm.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_right g0.ne' h))
  rw [← card_range g]
  refine card_le_card_of_injOn (fun x => x.val / m) (fun x _ => ?_) fun x hx y hy e => Fin.ext ?_
  · exact mem_coe.2 (mem_range.2 (Nat.div_lt_of_lt_mul (hm' ▸ x.2)))
  · have : x.val % m = y.val % m := (key x (mem_filter.1 (mem_coe.1 hx)).2).symm.trans (key y (mem_filter.1 (mem_coe.1 hy)).2)
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, this, show x.val / m = y.val / m from e]
theorem card_line' {d : ℤ} (h : d ≠ 0) (x₀ : Fin 256) : #{x : Fin 256 | (256 : ℤ) ∣ d * (x.val - x₀.val)} ≤ d.natAbs :=
  (card_line d x₀).trans (Nat.gcd_le_left _ (Int.natAbs_pos.2 h))
theorem half {x : ℤ} (h : (512 : ℤ) ∣ 2 * x) : (256 : ℤ) ∣ x := by omega
theorem one (β : Deg) (i : Fin 5) {s : Finset (Fin 5 → Fin 256)} (hs : ∀ l ∈ s, Res l β) : #s ≤ Int.gcd (skew β i) 256 * 256 ^ 4 := by
  have c : #(univ : Finset ({k // k ≠ i} → Fin 256)) = 256 ^ 4 := by simp
  rw [← c]
  refine card_le_mul_card_image_of_maps_to (f := fun l k => l k.1) (fun _ _ => mem_univ _) _ fun b _ => ?_
  rcases ({l ∈ s | (fun k : {k // k ≠ i} => l k.1) = b} : Finset _).eq_empty_or_nonempty with e | ⟨l₀, h₀⟩
  · rw [e]; exact Nat.zero_le _
  have same {l l'} (h : l ∈ ({l ∈ s | (fun k : {k // k ≠ i} => l k.1) = b} : Finset _))
      (h' : l' ∈ ({l ∈ s | (fun k : {k // k ≠ i} => l k.1) = b} : Finset _)) (k) (ne : k ≠ i) : l k = l' k :=
    congrFun ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm) ⟨k, ne⟩
  refine le_trans (card_le_card_of_injOn (· i) (fun l h => mem_coe.2 ((mem_filter_univ _).2 (half ?_))) fun l h l' h' e => funext fun k => ?_)
    (card_line _ (l₀ i))
  · have := dvd_sub (hs l (mem_filter.1 h).1) (hs l₀ (mem_filter.1 h₀).1)
    rw [← sum_sub_distrib, Fintype.sum_eq_single i fun k ne => by rw [same h h₀ k ne, sub_self]] at this
    exact this.trans (dvd_of_eq (by ring))
  · by_cases c : k = i
    · subst c; exact e
    · exact same h h' k c
theorem step {β : Deg} {i j : Fin 5} (ne : i ≠ j) {l l' : Fin 5 → Fin 256} (h : Res l β) (h' : Res l' β) (same : ∀ k, k ≠ i ∧ k ≠ j → l k = l' k) :
    (256 : ℤ) ∣ skew β i * ((l i).val - (l' i).val) + skew β j * ((l j).val - (l' j).val) := by
  have := dvd_sub h h'
  rw [← sum_sub_distrib, Fintype.sum_eq_add i j ne fun k hk => by rw [same k hk, sub_self]] at this
  exact half (this.trans (dvd_of_eq (by ring)))
theorem two (β β' : Deg) {i j : Fin 5} (ne : i ≠ j) (det : skew β i * skew β' j - skew β j * skew β' i ≠ 0) {s : Finset (Fin 5 → Fin 256)}
    (hs : ∀ l ∈ s, Res l β ∧ Res l β') : #s ≤ (skew β i * skew β' j - skew β j * skew β' i).natAbs * 256 ^ 3 := by
  have c : #(univ : Finset ({k // k ≠ i ∧ k ≠ j} → Fin 256)) = 256 ^ 3 := by
    have : ∀ i j : Fin 5, i ≠ j → Fintype.card {k // k ≠ i ∧ k ≠ j} = 3 := by decide
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    congr 1
    convert this i j ne
  rw [← c]
  refine card_le_mul_card_image_of_maps_to (f := fun l k => l k.1) (fun _ _ => mem_univ _) _ fun b _ => ?_
  generalize hF : ({l ∈ s | (fun k : {k // k ≠ i ∧ k ≠ j} => l k.1) = b} : Finset _) = F
  have same {l l'} (h : l ∈ F) (h' : l' ∈ F) (k) (ne : k ≠ i ∧ k ≠ j) : l k = l' k := by
    subst hF; exact congrFun ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm) ⟨k, ne⟩
  have res {l} (h : l ∈ F) := hs l (by subst hF; exact (mem_filter.1 h).1)
  rcases F.eq_empty_or_nonempty with e | ⟨l₀, h₀⟩
  · rw [e]; exact Nat.zero_le _
  have g0 : 0 < Int.gcd (skew β i) (skew β' i) := Nat.pos_of_ne_zero fun e => by
    obtain ⟨a, b⟩ := Int.gcd_eq_zero_iff.1 e
    exact det (by rw [a, b]; ring)
  obtain ⟨a, c, -, ha, hc⟩ := Int.exists_gcd_one g0
  have bez := Int.gcd_eq_gcd_ab (skew β i) (skew β' i)
  generalize Int.gcd (skew β i) (skew β' i) = g at *
  have fac : skew β i * skew β' j - skew β j * skew β' i = g * (a * skew β' j - skew β j * c) := by rw [ha, hc]; ring
  rw [fac] at det ⊢
  rw [Int.natAbs_mul]
  refine (card_le_mul_card_image_of_maps_to (f := (· j)) (fun l h => (mem_filter_univ _).2 ?_) _ fun y _ => ?_).trans
    (Nat.mul_le_mul_left _ (card_line' (right_ne_zero_of_mul det) (l₀ j)))
  · have p := step ne (res h).1 (res h₀).1 (same h h₀)
    have q := step ne (res h).2 (res h₀).2 (same h h₀)
    exact (dvd_sub (q.mul_left a) (p.mul_left c)).trans (dvd_of_eq (by rw [ha, hc]; ring))
  rcases ({l ∈ F | l j = y} : Finset _).eq_empty_or_nonempty with e | ⟨l₁, h₁⟩
  · rw [e]; exact Nat.zero_le _
  obtain ⟨h₁, e₁⟩ := mem_filter.1 h₁
  refine le_trans (card_le_card_of_injOn (· i) (fun l h => mem_coe.2 ((mem_filter_univ _).2 ?_)) fun l h l' h' e => funext fun k => ?_)
    (card_line' (left_ne_zero_of_mul det) (l₁ i))
  · obtain ⟨h, e⟩ := mem_filter.1 h
    have p := step ne (res h).1 (res h₁).1 (same h h₁)
    have q := step ne (res h).2 (res h₁).2 (same h h₁)
    rw [e, e₁, sub_self, mul_zero, add_zero] at p q
    exact (dvd_add (p.mul_left (Int.gcdA (skew β i) (skew β' i))) (q.mul_left (Int.gcdB (skew β i) (skew β' i)))).trans
      (dvd_of_eq (by rw [bez]; ring))
  · obtain ⟨h, f⟩ := mem_filter.1 h
    obtain ⟨h', f'⟩ := mem_filter.1 h'
    by_cases c : k = i
    · subst c; exact e
    by_cases c' : k = j
    · subst c'; exact f.trans f'.symm
    · exact same h h' k ⟨c, c'⟩
/-- A determinant of two points of hexagons. -/
theorem hexagon {x y z w A B : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ A) (s : |x + y| ≤ A) (hz : |z| ≤ B) (hw : |w| ≤ B) (t : |z + w| ≤ B) :
    x * w - z * y ≤ A * B := by
  have p : x * w ≤ |x| * |w| := (le_abs_self _).trans_eq (abs_mul ..)
  have q : -(z * y) ≤ |z| * |y| := (neg_le_abs _).trans_eq (abs_mul ..)
  have := abs_nonneg x; have := abs_nonneg y; have := abs_nonneg z; have := abs_nonneg w
  by_cases a : 0 ≤ x * y
  · rw [abs_add_eq_add_abs_iff _ _ |>.2 (by rcases mul_nonneg_iff.1 a with h | h; exacts [.inl h, .inr h])] at s
    nlinarith
  by_cases b : 0 ≤ z * w
  · rw [abs_add_eq_add_abs_iff _ _ |>.2 (by rcases mul_nonneg_iff.1 b with h | h; exacts [.inl h, .inr h])] at t
    nlinarith
  have c : 0 ≤ (x * w) * (z * y) := by nlinarith [mul_pos_of_neg_of_neg (not_le.1 a) (not_le.1 b)]
  rcases mul_nonneg_iff.1 c with h | h <;> nlinarith [h.1, h.2]
theorem signs {β β' : Deg} (h : ¬ Level β) (h' : ¬ Level β') (p : Parallel β β') :
    (∀ i, (skew β' i).sign = (skew β i).sign) ∨ ∀ i, (skew β' i).sign = -(skew β i).sign := by
  obtain ⟨i, hi⟩ := exists_skew h
  obtain ⟨j, hj⟩ := exists_skew h'
  have hi' : skew β' i ≠ 0 := fun e => mul_ne_zero hi hj (by rw [p i j, e, mul_zero])
  have e (k) : (skew β i).sign * (skew β' k).sign = (skew β k).sign * (skew β' i).sign := by rw [← Int.sign_mul, ← Int.sign_mul, p i k]
  rcases lt_or_gt_of_ne hi with a | a <;> rcases lt_or_gt_of_ne hi' with b | b <;>
    simp only [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, a, b] at e
  · exact .inl fun k => by linarith [e k]
  · exact .inr fun k => by linarith [e k]
  · exact .inr fun k => by linarith [e k]
  · exact .inl fun k => by linarith [e k]
end Count
open Count
attribute [local irreducible] tuples

theorem counts : Counts := by
  refine ⟨card_tuples, fun l hl β s h r => (never hl s h r).2.trans (spread_le β), fun β β' s s' h h' p => ?_, fun a D β β' hD le p => ?_⟩
  · rcases ({l ∈ tuples | Res l β ∧ Res l β'} : Finset _).eq_empty_or_nonempty with e | ⟨l, hl⟩
    · rw [e]; exact Nat.zero_le _
    obtain ⟨hl, r, r'⟩ := mem_filter.1 hl
    obtain ⟨⟨i, j, ne, hi, hj⟩, four⟩ := never hl s h r
    have sup : 2 ≤ #{i | skew β i ≠ 0} := one_lt_card.2 ⟨i, (mem_filter_univ _).2 hi, j, (mem_filter_univ _).2 hj, ne⟩
    have odd {d : ℤ} (o : Odd d) : Int.gcd d 256 = 1 := Nat.Coprime.pow_right 8 (Nat.coprime_two_right.2 (Int.natAbs_odd.2 o))
    rw [twin, if_pos ⟨signs h h' p, sup, four, (never hl s' h' r').2⟩]
    split_ifs with o
    · obtain ⟨k, o | o⟩ := o
      · exact odd o ▸ one β k fun l hl => (mem_filter.1 hl).2.1
      · exact odd o ▸ one β' k fun l hl => (mem_filter.1 hl).2.2
    have t := (two_le (β := β) ne).trans (spread_le β)
    have key (k) (hk : skew β k ≠ 0) (b : (skew β k).natAbs ≤ size β / 2) :
        #{l ∈ tuples | Res l β ∧ Res l β'} ≤ size β / 2 * 256 ^ 4 :=
      (one β k fun l hl => (mem_filter.1 hl).2.1).trans
        (Nat.mul_le_mul_right _ ((Nat.gcd_le_left _ (Int.natAbs_pos.2 hk)).trans b))
    rcases le_total (skew β i).natAbs (skew β j).natAbs with c | c
    exacts [key i hi (by omega), key j hj (by omega)]
  · obtain ⟨i, p⟩ := not_forall.1 p
    obtain ⟨j, p⟩ := not_forall.1 p
    have ne : i ≠ j := fun e => p (by rw [e])
    refine (two β β' ne (sub_ne_zero.2 p) fun l hl => (mem_filter.1 hl).2).trans (Nat.mul_le_mul_right _ (le_trans ?_ (hD i j ne)))
    have b (k) : |skew β k| ≤ a k ∧ |skew β' k| ≤ a k ∧ |skew β k + skew β' k| ≤ a k := by
      have u : (β k).1 + (β' k).1 ≤ a k := (le k).1
      have v : (β k).2 + (β' k).2 ≤ a k := (le k).2
      simp only [skew, abs_le]; omega
    have u := hexagon (b i).1 (b i).2.1 (b i).2.2 (b j).1 (b j).2.1 (b j).2.2
    have v := hexagon (b j).1 (b j).2.1 (b j).2.2 (b i).1 (b i).2.1 (b i).2.2
    zify
    rw [abs_le]
    constructor <;> linarith

end JointTest.Share
