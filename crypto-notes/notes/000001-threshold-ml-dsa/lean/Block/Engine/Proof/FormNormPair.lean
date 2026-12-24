import Block.Engine.Proof.Caps
import Block.Engine.Proof.FormDef
import Moulin.Proof.Engine.FactsCo
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (len2_eq lenSq lenSq_nonneg)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {κ : Type} (D : Scene G) {R : Slot G → O}
attribute [local irreducible] co poly lenSq
namespace Lengths

theorem pair_mem {p : Fin 728} (hp : p ∈ D.pairs) : D.pair p ∈ D.L.pairs := by
  have h : p.val < D.L.pairs.length := (mem_filter.1 hp).2
  rw [Scene.pair, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h
theorem pair_cts (hL : D.L.Fits D.t) {p : Fin 728} (hp : p ∈ D.pairs) : (D.pair p).1 ∈ D.cts ∧ (D.pair p).2 ∈ D.cts := by
  have h := hL.pairs.2.2 _ (pair_mem D hp)
  exact ⟨mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt h.1 h.2⟩, mem_filter.2 ⟨mem_univ _, h.2⟩⟩
theorem pair_inj (hL : D.L.Fits D.t) : Set.InjOn D.pair D.pairs := fun a ha b hb h => by
  have ha' : a.val < D.L.pairs.length := (mem_filter.1 ha).2
  have hb' : b.val < D.L.pairs.length := (mem_filter.1 hb).2
  rw [Scene.pair, Scene.pair, List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
  exact Fin.ext ((hL.pairs.2.1.getElem_inj_iff).1 h)
theorem pairs_mul_le (hL : D.L.Fits D.t) (a b : Fin 656 → ℤ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∑ p ∈ D.pairs, a (D.pair p).1 * b (D.pair p).2 ≤ (∑ k ∈ D.cts, a k) * ∑ k ∈ D.cts, b k := by
  rw [sum_mul_sum, ← sum_product', ← sum_image (f := fun y => a y.1 * b y.2) (pair_inj D hL)]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => mul_nonneg (ha _) (hb _)
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
  exact mem_product.2 (pair_cts D hL hp)
theorem sum_mat (a b : Fin 656 → ℝ) (l : List (Fin 656 × Fin 656)) : (l.map fun y => a y.1 * b y.2 + b y.1 * a y.2).sum =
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
theorem sum_pairs (f : Fin 656 × Fin 656 → ℝ) (hL : D.L.Fits D.t) : ∑ p ∈ D.pairs, f (D.pair p) = (D.L.pairs.map f).sum := by
  rw [← sum_image (f := f) (pair_inj D hL), ← List.sum_toFinset _ hL.pairs.2.1]
  refine sum_congr (Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩) fun _ _ => rfl
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact List.mem_toFinset.2 (pair_mem D hp)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hy)
    exact mem_image.2 ⟨⟨i, hi.trans_le hL.pairs.1⟩, mem_filter.2 ⟨mem_univ _, hi⟩, List.getD_eq_getElem _ _ hi⟩
theorem pairs_bilin (hL : D.L.Fits D.t) (a b : Fin 656 → ℝ) :
    (∑ p ∈ D.pairs, (a (D.pair p).1 * b (D.pair p).2 + b (D.pair p).1 * a (D.pair p).2)) ^ 2 ≤
      normCap D.L.block ^ 2 * (∑ k ∈ D.cts, a k ^ 2) * ∑ k ∈ D.cts, b k ^ 2 := by
  let cutOff (a : Fin 656 → ℝ) (k : Fin 656) := if k ∈ D.cts then a k else 0
  have hs (a : Fin 656 → ℝ) : ∑ k, cutOff a k ^ 2 = ∑ k ∈ D.cts, a k ^ 2 := by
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
def restCap : Bool → ℤ | true => 2673 * 10 ^ 18 | false => 1378 * 10 ^ 18
theorem good_ph (h : D.Good R) : ∑ k ∈ D.cts, lenSq (ph R k) ≤ restCap D.L.block ^ 2 := by
  have h1 := sum_has_le D R 0 D.cts .ph (fun _ _ h => Slot.ph.inj h) fun k hk => ⟨rfl, hk⟩
  have h2 (b : Bool) : 128 * √(projCap b / 25 : ℝ) + phaseCap b ≤ restCap b := by
    have h3 := phaseCap_le b
    cases b
    · have : √(projCap false / 25 : ℝ) ≤ 10757 * 10 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [projCap]⟩
      simp only [phaseTop, restCap] at h3 ⊢; push_cast; linarith
    · have : √(projCap true / 25 : ℝ) ≤ 20871 * 10 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [projCap]⟩
      simp only [phaseTop, restCap] at h3 ⊢; push_cast; linarith
  have h4 : (len2 fun s : {s // D.Has 0 s} => R s : ℝ) ≤ (128 * √(projCap D.L.block / 25 : ℝ) + phaseCap D.L.block) ^ 2 := h 0
  have h5 := h4.trans (pow_le_pow_left₀ (add_nonneg (by positivity) (phaseCap_pos _).le) (h2 _) 2)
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
end MoulinBlock.Engine.Hiding
