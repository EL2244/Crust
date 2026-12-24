import Ml87.Glaze.Moulin.Proof.Engine.FactsCo
import Ml87.Glaze.Moulin.Proof.Engine.FormDef
-- A copy of `Moulin.Proof.Engine.FormNormPair`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {κ : Type} (D : Scene G) {R : Slot G → O}
attribute [local irreducible] co poly lenSq
namespace Lengths

theorem pair_mem {p : Fin 192} (hp : p ∈ D.pairs) : D.pair p ∈ D.L.pairs := by
  have h : p.val < D.L.pairs.length := (mem_filter.1 hp).2
  rw [Scene.pair, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h
theorem pair_cts (hL : D.L.Fits D.t) {p : Fin 192} (hp : p ∈ D.pairs) : (D.pair p).1 ∈ D.cts ∧ (D.pair p).2 ∈ D.cts := by
  have h := hL.pairs.2.2 _ (pair_mem D hp)
  exact ⟨mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt h.1 h.2⟩, mem_filter.2 ⟨mem_univ _, h.2⟩⟩
theorem pair_inj (hL : D.L.Fits D.t) : Set.InjOn D.pair D.pairs := fun a ha b hb h => by
  have ha' : a.val < D.L.pairs.length := (mem_filter.1 ha).2
  have hb' : b.val < D.L.pairs.length := (mem_filter.1 hb).2
  rw [Scene.pair, Scene.pair, List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
  exact Fin.ext ((hL.pairs.2.1.getElem_inj_iff).1 h)
theorem pairs_mul_le (hL : D.L.Fits D.t) (a b : Fin 176 → ℤ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∑ p ∈ D.pairs, a (D.pair p).1 * b (D.pair p).2 ≤ (∑ k ∈ D.cts, a k) * ∑ k ∈ D.cts, b k := by
  rw [sum_mul_sum, ← sum_product', ← sum_image (f := fun y => a y.1 * b y.2) (pair_inj D hL)]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => mul_nonneg (ha _) (hb _)
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
  exact mem_product.2 (pair_cts D hL hp)
theorem sum_mat (a b : Fin 176 → ℝ) (l : List (Fin 176 × Fin 176)) : (l.map fun y => a y.1 * b y.2 + b y.1 * a y.2).sum =
    ∑ k, a k * ∑ k', (((l.countP fun p => p = (k, k')) : ℝ) + (l.countP fun p => p = (k', k))) * b k' := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨u, v⟩ := y
    have e : a u * b v + b u * a v = ∑ k, a k * ∑ k', ((if (u, v) = (k, k') then 1 else 0 : ℝ) + if (u, v) = (k', k) then 1 else 0) * b k' := by
      simp only [add_mul, mul_add, sum_add_distrib, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
        if_true, sum_ite_irrel, sum_const_zero, mul_ite, mul_zero]
      ring
    rw [List.map_cons, List.sum_cons, ih, e, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun k' _ => ?_)
    simp only [List.countP_cons, decide_eq_true_eq]
    push_cast
    ring
theorem sum_pairs (f : Fin 176 × Fin 176 → ℝ) (hL : D.L.Fits D.t) : ∑ p ∈ D.pairs, f (D.pair p) = (D.L.pairs.map f).sum := by
  rw [← sum_image (f := f) (pair_inj D hL), ← List.sum_toFinset _ hL.pairs.2.1]
  refine sum_congr (Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩) fun _ _ => rfl
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact List.mem_toFinset.2 (pair_mem D hp)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hy)
    exact mem_image.2 ⟨⟨i, hi.trans_le hL.pairs.1⟩, mem_filter.2 ⟨mem_univ _, hi⟩, List.getD_eq_getElem _ _ hi⟩
theorem pairs_bilin (hL : D.L.Fits D.t) (a b : Fin 176 → ℝ) :
    (∑ p ∈ D.pairs, (a (D.pair p).1 * b (D.pair p).2 + b (D.pair p).1 * a (D.pair p).2)) ^ 2 ≤
      25 * (∑ k ∈ D.cts, a k ^ 2) * ∑ k ∈ D.cts, b k ^ 2 := by
  let cutOff (a : Fin 176 → ℝ) (k : Fin 176) := if k ∈ D.cts then a k else 0
  have hs (a : Fin 176 → ℝ) : ∑ k, cutOff a k ^ 2 = ∑ k ∈ D.cts, a k ^ 2 := by
    rw [← sum_ite_mem_eq D.cts]
    exact sum_congr rfl fun k _ => by simp only [cutOff]; split_ifs <;> simp
  have h1 : ∑ p ∈ D.pairs, (a (D.pair p).1 * b (D.pair p).2 + b (D.pair p).1 * a (D.pair p).2) =
      ∑ k, cutOff a k * ∑ k', D.L.mat k k' * cutOff b k' := by
    refine Eq.trans ?_ ((sum_pairs D (fun y => cutOff a y.1 * cutOff b y.2 + cutOff b y.1 * cutOff a y.2) hL).trans (sum_mat _ _ _))
    exact sum_congr rfl fun p hp => by simp only [cutOff, if_pos (pair_cts D hL hp).1, if_pos (pair_cts D hL hp).2]
  rw [h1, ← hs a, ← hs b]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_left (hL.norm (cutOff b)) (sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (cutOff a k))
  linarith

theorem sum_has_le (v : Slot G → O) (i : ℕ) (T : Finset κ) (e : κ → Slot G) (he : e.Injective) (hT : ∀ k ∈ T, D.Has i (e k)) :
    ∑ k ∈ T, lenSq (v (e k)) ≤ len2 fun s : {s // D.Has i s} => v s := by
  rw [len2_eq, ← sum_subtype (univ.filter (D.Has i)) (by simp) fun s => lenSq (v s),
    ← sum_image (f := fun s => lenSq (v s)) fun a _ b _ h => he h]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => lenSq_nonneg _
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
  exact mem_filter.2 ⟨mem_univ _, hT k hk⟩
theorem pow_le : (2 : ℝ) ^ (59.05 : ℝ) ≤ 5968 * 10 ^ 14 := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 20 ≠ 0)).1 ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (59.05 : ℝ) * (20 : ℕ) = (1181 : ℕ) by norm_num,
    Real.rpow_natCast]
  exact_mod_cast (by decide +kernel : (2 : ℕ) ^ 1181 ≤ (5968 * 10 ^ 14) ^ 20)
theorem good_ph (h : D.Good R) : ∑ k ∈ D.cts, lenSq (ph R k) ≤ (1378 * 10 ^ 18) ^ 2 := by
  have h1 := sum_has_le D R 0 D.cts .ph (fun _ _ h => Slot.ph.inj h) fun k hk => ⟨rfl, hk⟩
  have h2 : √(17 * 2 ^ 127 / 25 : ℝ) ≤ 10757 * 10 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 := pow_le
  have h4 : (len2 fun s : {s // D.Has 0 s} => R s : ℝ) ≤ (128 * √(17 * 2 ^ 127 / 25 : ℝ) + 2 ^ (59.05 : ℝ)) ^ 2 := h 0
  have h5 := h4.trans (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (1378 * 10 ^ 18 : ℝ)) 2)
  refine h1.trans ?_
  generalize (len2 fun s : {s // D.Has 0 s} => R s) = a at h5 ⊢
  exact_mod_cast h5
theorem good_keys (h : D.Good R) :
    lenSq (R .sk) + lenSq (R .uk) + lenSq (R (.e0 0)) + lenSq (R (.e1 0)) ≤ (4245 * 10 ^ 4) ^ 2 := by
  have h1 := sum_has_le D R 1 univ ![.sk, .uk, .e0 0, .e1 0]
    (by intro a b; fin_cases a <;> fin_cases b <;> simp) fun k _ => by fin_cases k <;> rfl
  have h2 : √(5 * 2 ^ 39 / 25 : ℝ) ≤ 331600 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h4 : (len2 fun s : {s // D.Has 1 s} => R s : ℝ) ≤ (128 * √(5 * 2 ^ 39 / 25 : ℝ) + 1120) ^ 2 := h 1
  have h5 := h4.trans (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (4245 * 10 ^ 4 : ℝ)) 2)
  rw [Fin.sum_univ_four] at h1
  change lenSq (R .sk) + lenSq (R .uk) + lenSq (R (.e0 0)) + lenSq (R (.e1 0)) ≤ _ at h1
  generalize (len2 fun s : {s // D.Has 1 s} => R s) = a at h1 h5
  have h6 : a ≤ (4245 * 10 ^ 4) ^ 2 := by exact_mod_cast h5
  linarith
end Lengths
end Moulin.Engine.Hiding
