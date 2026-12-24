import Moulin.Statement.Convert
import Common.Tools.Norm
import Common.Tools.ChallengeLaw
import Common.Tools.StatDist
/-! # The filter and the key test pass, and the key is kept, with a fair chance

The bounds are crude. They come from second moments. -/
noncomputable section
namespace Moulin.Rates
open Common Finset Classical Function
open scoped ENNReal

section
variable {W ι T : Type} [Fintype T] {Ω : Finset W} {X : W → ι → ℤ} {flip : ι → W → W} (hΩ : ∀ e, ∀ ω ∈ Ω, flip e ω ∈ Ω)
  (hf : ∀ e, ∀ ω ∈ Ω, flip e (flip e ω) = ω) (hX : ∀ e ω i, X (flip e ω) i = if i = e then -X ω i else X ω i)
include hΩ hf hX
theorem sum_lone {a b c d : ι} (h₁ : b ≠ a) (h₂ : c ≠ a) (h₃ : d ≠ a) : ∑ ω ∈ Ω, X ω a * X ω b * (X ω c * X ω d) = 0 := by
  have : ∑ ω ∈ Ω, X ω a * X ω b * (X ω c * X ω d) = ∑ ω ∈ Ω, -(X ω a * X ω b * (X ω c * X ω d)) :=
    sum_nbij' (flip a) (flip a) (hΩ a) (hΩ a) (hf a) (hf a) fun ω _ => by simp [hX, h₁, h₂, h₃]
  rw [sum_neg_distrib] at this; omega
/-- Products of two coordinates over distinct pairs are orthogonal, if signs may be flipped one by one. -/
theorem sum_pairs (c : T → ℤ) (a b : T → ι) (ne : ∀ t, a t ≠ b t)
    (inj : ∀ t t', (a t = a t' ∧ b t = b t') ∨ (a t = b t' ∧ b t = a t') → t = t') :
    ∑ ω ∈ Ω, (∑ t, c t * (X ω (a t) * X ω (b t))) ^ 2 = ∑ t, c t ^ 2 * ∑ ω ∈ Ω, X ω (a t) ^ 2 * X ω (b t) ^ 2 := by
  simp only [sq (∑ _, _), sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm, sum_eq_single t (fun t' _ h => ?_) (by simp), mul_sum]
  · exact sum_congr rfl fun _ _ => by ring
  have : ∑ ω ∈ Ω, X ω (a t) * X ω (b t) * (X ω (a t') * X ω (b t')) = 0 := by
    have h' := mt (inj t t') h.symm
    by_cases e : a t' ≠ a t ∧ b t' ≠ a t
    · exact sum_lone hΩ hf hX (ne t).symm e.1 e.2
    · simp only [mul_comm (X _ (a t))]
      refine sum_lone hΩ hf hX (ne t) (fun x => ?_) fun x => ?_
      · exact e ⟨fun y => ne t (y.symm.trans x), fun y => h' (.inr ⟨y.symm, x.symm⟩)⟩
      · exact e ⟨fun y => h' (.inl ⟨y.symm, x.symm⟩), fun y => ne t (y.symm.trans x)⟩
  exact (sum_congr rfl fun _ _ => by ring).trans ((mul_sum ..).symm.trans (mul_eq_zero_of_right (c t * c t') this))
end
theorem card_mul_le {W : Type} (Ω : Finset W) {f : W → ℝ} (h : ∀ ω, 0 ≤ f ω) (P : W → Prop) [DecidablePred P] {t : ℝ} (ht : ∀ ω, P ω → t ≤ f ω) :
    #(Ω.filter P) * t ≤ ∑ ω ∈ Ω, f ω := by
  rw [← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun ω m => ht ω (mem_filter.1 m).2).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => h _)
def sg (k e : Fin 256) : ℤ := (if e ≤ k then 1 else -1) * if e = 0 then 1 else -1
theorem sg_sq (k e) : sg k e ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num
theorem mul_conj (p : Poly) (k) : p.mul p.conj k = ∑ e, sg k e * (p (k - e) * p (-e)) := sum_congr rfl fun e _ => by
  unfold sg Poly.conj; split_ifs with h h' <;> simp [*]
theorem apart {k e e' : Fin 256} (h₁ : 1 ≤ k.val) (h₂ : k.val ≤ 127) (h : (k - e = k - e' ∧ -e = -e') ∨ (k - e = -e' ∧ -e = k - e')) : e = e' := by
  rcases h with h | ⟨h, h'⟩
  · exact neg_injective h.2
  · have : k + k = 0 := calc
      k + k = (k - e) + (k - e') + e + e' := by abel
      _ = -e' + -e + e + e' := by rw [h, ← h']
      _ = 0 := by abel
    have := congrArg Fin.val this; rw [Fin.val_add] at this; simp at this; omega
theorem sub_ne {k : Fin 256} (h : 1 ≤ k.val) (e) : k - e ≠ -e := fun x => by
  have : k = 0 := by rwa [sub_eq_add_neg, add_eq_right] at x
  simp [this] at h

theorem sides_sq (f : Poly) : 0 ≤ sides (f · ^ 2) := sum_nonneg fun k _ => sq_nonneg (f k)

/-! ## The filter -/
theorem mem_Ball {c : Poly} : c ∈ Ball ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ #{k | c k ≠ 0} = 49 := by simp [Ball, Fintype.mem_piFinset]
section
variable {B : Finset Poly} (hB : ∀ c, c ∈ B ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ #{k | c k ≠ 0} = 49)
include hB
theorem pairs_le {c : Poly} (hc : c ∈ B) : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, ∑ e, c (k - e) ^ 2 * c (-e) ^ 2 ≤ 1176 := by
  obtain ⟨t, w⟩ := (hB _).1 hc
  have one : ∑ e, c e ^ 2 = 49 := by
    rw [card_filter] at w
    exact (sum_congr rfl fun e _ => by rcases t e with h | h | h <;> simp [h]).trans (show ∑ e, ((if c e ≠ 0 then 1 else 0 : ℕ) : ℤ) = 49 by exact_mod_cast w)
  let R (k : Fin 256) := ∑ e, c (k - e) ^ 2 * c (-e) ^ 2
  have neg : ∑ e, c (-e) ^ 2 = 49 := (Equiv.sum_comp (Equiv.neg _) (c · ^ 2)).trans one
  have all : ∑ k, R k = 49 * 49 := by
    rw [sum_comm]; simp only [← sum_mul]
    have this (e) : ∑ i, c (i - e) ^ 2 = 49 := (Equiv.sum_comp (Equiv.subRight e) (c · ^ 2)).trans one
    simp only [this, ← mul_sum, neg]
  have zero : R 0 = 49 := (sum_congr rfl fun e _ => by rw [zero_sub]; rcases t (-e) with h | h | h <;> simp [h]).trans neg
  have sym (k) : R (-k) = R k := (Equiv.sum_comp (Equiv.subRight k) _).symm.trans (sum_congr rfl fun e _ => by
    simp only [Equiv.subRight_apply, neg_sub, show -k - (e - k) = -e by abel]; ring)
  set S : Finset (Fin 256) := {k | 1 ≤ k.val ∧ k.val ≤ 127}
  have pos (k) : 0 ≤ R k := sum_nonneg fun _ _ => by positivity
  have : ∑ k ∈ S, R k + ∑ k ∈ S.image (-·), R k + R 0 ≤ ∑ k, R k := by
    rw [← sum_union (by decide +kernel), add_comm, ← sum_insert (by decide +kernel)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pos _
  rw [sum_image neg_injective.injOn, sum_congr rfl fun k _ => sym k, all, zero] at this
  show ∑ k ∈ S, R k ≤ _
  linarith
theorem filter_ball : #B ≤ 17 * #(B.filter Moulin.Filter) := by
  have total : ∑ c ∈ B, sides (Poly.mul c (Poly.conj c) · ^ 2) ≤ ∑ _c ∈ B, (1176 : ℤ) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun c hc => pairs_le hB hc)
    simp only [sides, mul_conj]
    rw [sum_comm, sum_comm (s := B)]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := (mem_filter.1 hk).2
    refine (sum_pairs (X := fun c => c) (flip := fun e c => update c e (-c e)) (fun e c hc => ?_) (fun e c _ => by simp) (fun e c i => by simp [update_apply]; split_ifs with h <;> simp [h])
      (sg k) (k - ·) (-·) (sub_ne h₁) fun _ _ => apart h₁ h₂).trans ?_
    swap; · rw [sum_comm]; simp [sg_sq]
    · rw [hB] at hc ⊢
      refine ⟨fun j => ?_, (congrArg card (filter_congr fun j _ => ?_)).trans hc.2⟩ <;> rw [update_apply] <;> split_ifs with h
      · have := hc.1 e; omega
      · exact hc.1 j
      · simp [h]
      · rfl
  have := card_mul_le B (f := fun c => (sides (Poly.mul c (Poly.conj c) · ^ 2) : ℤ)) (fun c => Int.cast_nonneg (sides_sq _))
    (¬ Moulin.Filter ·) (t := 1251) fun c h => by exact_mod_cast not_le.1 h
  have t : ((∑ c ∈ B, sides (Poly.mul c (Poly.conj c) · ^ 2) : ℤ) : ℝ) ≤ #B * 1176 := by exact_mod_cast total.trans_eq (by simp)
  have e := card_filter_add_card_filter_not (s := B) Moulin.Filter
  have : #(B.filter (¬ Moulin.Filter ·)) * 1251 ≤ #B * 1176 := by
    rw [Int.cast_sum] at t; have := this.trans t; exact_mod_cast this
  omega
theorem filter_mean (ne : B.Nonempty) : 1 ≤ 17 * mean (PMF.uniformOfFinset B ne) fun c => ind (c ≠ 0 ∧ Moulin.Filter c) := by
  have nz (c) (hc : c ∈ B) : c ≠ 0 := fun e => by have := ((hB _).1 hc).2; simp [e] at this
  rw [mean, tsum_eq_sum (s := B) fun c hc => by simp [hc], sum_congr rfl fun c hc => by
    rw [PMF.uniformOfFinset_apply_of_mem _ hc, ind_congr (and_iff_right (nz c hc))], ← mul_sum]
  simp only [ind, sum_boole]
  rw [mul_left_comm, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by simp [ne.ne_empty])) (.inl (by simp)), one_mul]
  exact_mod_cast filter_ball hB
end
theorem slack {x y : ℝ≥0∞} {n : ℕ} (hn : n * (n + 1) ≤ 1000) (h : 1 ≤ n * x) (h' : x ≤ y + 1 / 1000) : 1 ≤ (n + 1 : ℕ) * y := by
  by_contra k
  have y' : y ≠ ⊤ := fun e => k (by simp [e])
  lift y to NNReal using y'
  have k : ((n + 1) * y : ℝ) < 1 := by exact_mod_cast not_le.1 k
  have : (1 : ℝ) ≤ n * (y + 1 / 1000) := by
    have := ENNReal.toReal_mono (by finiteness) (h.trans (mul_le_mul_right h' _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_div] at this
  have hn : (n : ℝ) * (n + 1) ≤ 1000 := by exact_mod_cast hn
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith
theorem small_pow {n : ℕ} (h : 10 ≤ n) : (1 : ℝ≥0∞) / 2 ^ n ≤ 1 / 1000 :=
  ENNReal.div_le_div_left (by exact_mod_cast (show 1000 ≤ 2 ^ 10 by decide).trans (Nat.pow_le_pow_right two_pos h)) _
theorem filter_chance : 1 ≤ (18 : ℕ) * mean (unif Out) fun o => ind (sampleInBall o ≠ 0 ∧ Moulin.Filter (sampleInBall o)) :=
  slack (n := 17) (by decide) (filter_mean (fun _ => mem_Ball) Ball_nonempty) ((mean_le_add_excess _ ballLaw fun _ => ind_le_one _).trans
    (add_le_add (mean_map' ..).le (excess_ballLaw.trans (small_pow (by decide)))))

/-! ## The key test -/
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem sum_two {a b : ι} (h : a ≠ b) (f f' : Fin 9 → ℝ) :
    ∑ ω : ι → Fin 9, f (ω a) * f' (ω b) = 9 ^ Fintype.card ι * ((∑ x, f x) / 9 * ((∑ x, f' x) / 9)) := by
  have := prod_univ_sum (fun _ : ι => (univ : Finset (Fin 9))) fun i x => (if i = a then f x else 1) * if i = b then f' x else 1
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, Fintype.piFinset_univ] at this
  rw [← this, prod_congr rfl (g := fun i => 9 * ((if i = a then (∑ x, f x) / 9 else 1) * if i = b then (∑ x, f' x) / 9 else 1)) fun i _ => ?_]
  · simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_const, card_univ]
  · by_cases ha : i = a
    · simp [ha, h]; ring
    · by_cases hb : i = b
      · simp [hb, h.symm]; ring
      · simp [ha, hb]
end
abbrev Ix := Fin (5 * 256) ⊕ Fin (6 * 256)
def coef (ω : Ix → Fin 9) (i : Ix) : ℤ := -4 + (ω i).val
def pairOf (ω : Ix → Fin 9) : Pair := (fun k => coef ω (.inl k), fun k => coef ω (.inr k))
def wt : Ix → ℤ := Sum.elim (fun _ => 1) fun _ => 16
abbrev Tx := Fin 5 × Fin 256 ⊕ Fin 6 × Fin 256
def at' (f : Fin 256 → Fin 256) : Tx → Ix := Sum.map (fun t => finProdFinEquiv (t.1, f t.2)) fun t => finProdFinEquiv (t.1, f t.2)
def cf (k : Fin 256) : Tx → ℤ := Sum.elim (fun t => sg k t.2) fun t => 16 * sg k t.2
theorem paired_eq (ω k) : paired 1 16 (pairOf ω) (pairOf ω) k = ∑ t, cf k t * (coef ω (at' (k - ·) t) * coef ω (at' (-·) t)) := by
  simp only [paired, mul_conj, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_sum, cf, at', Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
    Sum.map_inr, one_mul, mul_assoc]; rfl
theorem paired_zero (ω) : paired 1 16 (pairOf ω) (pairOf ω) 0 = ∑ i, wt i * coef ω i ^ 2 := by
  have s (e) : sg 0 e = 1 := by by_cases h : e = 0 <;> simp [sg, h]
  have r {n} (f : Fin (n * 256) → ℤ) : ∑ j : Fin n, ∑ e : Fin 256, f (finProdFinEquiv (j, -e)) = ∑ i, f i := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; exact sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.neg _) fun e => f (finProdFinEquiv (j, e))
  simp only [paired_eq, Fintype.sum_sum_type, Fintype.sum_prod_type, cf, at', s, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, zero_sub,
    wt, ← sq, mul_one]
  rw [r fun i => 1 * coef ω (.inl i) ^ 2, r fun i => 16 * coef ω (.inr i) ^ 2]
theorem sum_nine (f : ℤ → ℝ) : ∑ x : Fin 9, f (-4 + x.val) = f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]; ring
theorem test_counts (N : ℝ) (hN : N = 9 ^ Fintype.card Ix) :
    ∑ ω : Ix → Fin 9, ((paired 1 16 (pairOf ω) (pairOf ω) 0 : ℝ) - 25856 * (20 / 3)) ^ 2 = N * (394496 * (308 / 9)) ∧
    ∑ ω : Ix → Fin 9, (sides (paired 1 16 (pairOf ω) (pairOf ω) · ^ 2) : ℝ) = N * (127 * (394496 * (400 / 9))) := by
  have w₁ : ∑ i, (wt i : ℝ) = 25856 := by simp [wt, Fintype.sum_sum_type]; norm_num
  have w₂ : ∑ i, (wt i : ℝ) ^ 2 = 394496 := by simp [wt, Fintype.sum_sum_type]; norm_num
  have w₃ (k) : ∑ t, (cf k t : ℝ) ^ 2 = 394496 := by
    have s (e) : (sg k e : ℝ) ^ 2 = 1 := by exact_mod_cast sg_sq k e
    simp [cf, Fintype.sum_sum_type, mul_pow, s]; norm_num
  constructor
  · have e (ω) : (paired 1 16 (pairOf ω) (pairOf ω) 0 : ℝ) - 25856 * (20 / 3) = ∑ i, wt i * ((coef ω i : ℝ) ^ 2 - 20 / 3) := by
      simp only [paired_zero, mul_sub, sum_sub_distrib, ← sum_mul, w₁]; push_cast; rfl
    simp only [e, sq (∑ _, _), sum_mul_sum]
    rw [sum_comm, sum_congr rfl (g := fun i => N * ((wt i : ℝ) ^ 2 * (308 / 9))) fun i _ => ?_, ← mul_sum, ← sum_mul, w₂]
    rw [sum_comm, sum_eq_single i (fun j _ h => ?_) (by simp)]
    · obtain ⟨j, hj⟩ : ∃ j : Ix, j ≠ i := ⟨Sum.elim (fun _ => .inr 0) (fun _ => .inl 0) i, by cases i <;> simp⟩
      have := sum_two hj.symm (fun x => wt i ^ 2 * (((-4 + x.val : ℤ) : ℝ) ^ 2 - 20 / 3) ^ 2) fun _ => 1
      rw [sum_nine fun x => wt i ^ 2 * ((x : ℝ) ^ 2 - 20 / 3) ^ 2, ← hN] at this
      refine (sum_congr rfl fun ω _ => ?_).trans (this.trans ?_)
      · simp only [coef]; ring
      · simp; left; ring
    · have := sum_two h.symm (fun x => wt i * (((-4 + x.val : ℤ) : ℝ) ^ 2 - 20 / 3)) fun x => wt j * (((-4 + x.val : ℤ) : ℝ) ^ 2 - 20 / 3)
      rw [sum_nine fun x => wt i * ((x : ℝ) ^ 2 - 20 / 3)] at this
      refine this.trans ?_
      push_cast; ring
  · simp only [sides, Int.cast_sum]
    rw [sum_comm, sum_congr rfl (g := fun _ => N * (394496 * (400 / 9))) fun k hk => ?_, sum_const, nsmul_eq_mul,
      show #{k : Fin 256 | 1 ≤ k.val ∧ k.val ≤ 127} = 127 by decide +kernel]
    · push_cast; ring
    obtain ⟨h₁, h₂⟩ := (mem_filter.1 hk).2
    have ne (t) : at' (k - ·) t ≠ at' (-·) t := by rcases t with t | t <;> simpa [at'] using sub_ne h₁ t.2
    have := sum_pairs (Ω := univ) (X := coef) (flip := fun e ω => update ω e (ω e).rev) (fun _ _ _ => mem_univ _) (fun e ω _ => by simp)
      (fun e ω i => by
        simp only [coef, update_apply]; split_ifs with h
        · subst h; have := (ω i).2; simp [Fin.val_rev]; omega
        · rfl) (cf k) (at' (k - ·)) (at' (-·)) ne fun t t' h => by
        rcases t with ⟨j, e⟩ | ⟨j, e⟩ <;> rcases t' with ⟨j', e'⟩ | ⟨j', e'⟩ <;>
          simp only [at', Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, reduceCtorEq,
            and_self, or_self] at h ⊢
        all_goals exact ⟨h.elim (·.1.1) (·.1.1), apart h₁ h₂ (h.imp (fun x => ⟨x.1.2, x.2.2⟩) fun x => ⟨x.1.2, x.2.2⟩)⟩
    rw [← Int.cast_sum, sum_congr rfl fun ω _ => by rw [paired_eq], this, Int.cast_sum,
      sum_congr rfl (g := fun t => N * ((cf k t : ℝ) ^ 2 * (400 / 9))) fun t _ => ?_, ← mul_sum, ← sum_mul, w₃]
    have := sum_two (ne t) (fun x => ((-4 + x.val : ℤ) : ℝ) ^ 2) fun x => ((-4 + x.val : ℤ) : ℝ) ^ 2
    rw [sum_nine fun x => (x : ℝ) ^ 2, ← hN] at this
    push_cast at this ⊢
    simp only [coef]; push_cast; rw [this]; ring
theorem test_card {W : Type} [Fintype W] (s : W → Pair) (h₁ : ∑ ω, ((paired 1 16 (s ω) (s ω) 0 : ℝ) - 25856 * (20 / 3)) ^ 2 = (Fintype.card W : ℝ) * (394496 * (308 / 9)))
    (h₂ : ∑ ω, (sides (paired 1 16 (s ω) (s ω) · ^ 2) : ℝ) = Fintype.card W * (127 * (394496 * (400 / 9)))) :
    Fintype.card W ≤ 7 * #{ω | KeyTest (s ω)} := by
  have a := card_mul_le univ (fun ω => sq_nonneg ((paired 1 16 (s ω) (s ω) 0 : ℝ) - 25856 * (20 / 3))) (fun ω => ¬ paired 1 16 (s ω) (s ω) 0 ≤ 181888)
    (t := 9515 ^ 2) fun ω h => by
      have : (181889 : ℝ) ≤ paired 1 16 (s ω) (s ω) 0 := by exact_mod_cast not_le.1 h
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have b := card_mul_le univ (fun ω => Int.cast_nonneg (R := ℝ) (sides_sq (paired 1 16 (s ω) (s ω))))
    (fun ω => ¬ sides (paired 1 16 (s ω) (s ω) · ^ 2) ≤ 3184000000) (t := 3184000000) fun ω h => by exact_mod_cast (not_le.1 h).le
  rw [h₁] at a; rw [h₂] at b
  have c : Fintype.card W ≤ #{ω | KeyTest (s ω)} + (#{ω | ¬ paired 1 16 (s ω) (s ω) 0 ≤ 181888} + #{ω | ¬ sides (paired 1 16 (s ω) (s ω) · ^ 2) ≤ 3184000000}) := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) fun ω => KeyTest (s ω)]
    exact Nat.add_le_add_left ((card_le_card fun ω m => by simpa [KeyTest, imp_iff_not_or] using m).trans (card_union_le ..)) _
  have c : (Fintype.card W : ℝ) ≤ _ := Nat.cast_le.2 c
  push_cast at c
  have : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  exact_mod_cast (show (Fintype.card W : ℝ) ≤ 7 * #{ω | KeyTest (s ω)} by linarith)
theorem one_le_mean {W : Type} [Fintype W] [Nonempty W] (P : W → Prop) [DecidablePred P] {n : ℕ} (h : Fintype.card W ≤ n * #{ω | P ω}) :
    1 ≤ n * mean (unif W) fun ω => ind (P ω) := by
  rw [mean_unif, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul]
  have : ∑ ω, ind (P ω) = (#{ω | P ω} : ℕ) := by rw [← sum_boole]; exact sum_congr rfl fun _ _ => by unfold ind; congr
  rw [this]; exact_mod_cast h
theorem mean_sumArrow {A B C : Type} {iA : Fintype (A → C)} {iB : Fintype (B → C)} {iC : Fintype (A ⊕ B → C)} [Nonempty C] (φ : (A → C) → (B → C) → ℝ≥0∞) :
    (mean (unif (A → C)) fun a => mean (unif (B → C)) fun b => φ a b) = mean (unif (A ⊕ B → C)) fun ω => φ (fun i => ω (.inl i)) fun i => ω (.inr i) := by
  rw [← mean_unif_prod (g := fun w : (A → C) × (B → C) => φ w.1 w.2), ← mean_unif_congr (Equiv.sumArrowEquivProdArrow ..)]; rfl
theorem card_arrow {ι : Type} [Fintype ι] [DecidableEq ι] : (Fintype.card (ι → Fin 9) : ℝ) = 9 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem mean_key (φ : Pair → ℝ≥0∞) : mean Stock.key φ = mean (unif (Ix → Fin 9)) fun ω => φ (pairOf ω) := by
  simp only [Stock.key, boxInt, mean_bind', mean_map', mean_pure']
  exact mean_sumArrow (A := Fin (5 * 256)) (B := Fin (6 * 256)) (C := Fin 9) fun a b => φ (fun i => -4 + (a i).val, fun i => -4 + (b i).val)
theorem test_mean {W : Type} [Fintype W] [Nonempty W] (s : W → Pair)
    (h : ∑ ω, ((paired 1 16 (s ω) (s ω) 0 : ℝ) - 25856 * (20 / 3)) ^ 2 = (Fintype.card W : ℝ) * (394496 * (308 / 9)) ∧
      ∑ ω, (sides (paired 1 16 (s ω) (s ω) · ^ 2) : ℝ) = Fintype.card W * (127 * (394496 * (400 / 9)))) :
    1 ≤ (7 : ℕ) * mean (unif W) fun ω => ind (KeyTest (s ω)) := one_le_mean _ (test_card s h.1 h.2)
theorem test_chance : 1 ≤ (7 : ℕ) * mean Stock.key fun s => ind (KeyTest s) := by
  rw [mean_key]; exact test_mean pairOf (test_counts _ card_arrow)

/-! ## The opened vector does not wrap -/
theorem sum_ind {W : Type} [Fintype W] (P : W → Prop) [DecidablePred P] : ∑ ω, ind (P ω) = (#{ω | P ω} : ℕ) := by
  rw [← sum_boole]; exact sum_congr rfl fun _ _ => by unfold ind; congr
theorem mean_forall {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] {i : Fintype (ι → α)} (P : ι → α → Prop) :
    mean (unif (ι → α)) (fun Z => ind (∀ k, P k (Z k))) = ∏ k, mean (unif α) fun a => ind (P k a) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  have e (Z : ι → α) : ind (∀ k, P k (Z k)) = ∏ k, ind (P k (Z k)) := by
    by_cases h : ∀ k, P k (Z k)
    · simp [ind_pos, h]
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [ind_neg h, prod_eq_zero (mem_univ k) (ind_neg hk)]
  simp only [mean_unif, e, div_eq_mul_inv, prod_mul_distrib, prod_univ_sum, Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]
theorem between {N a b : ℕ} [NeZero N] (hb : b ≤ N) : ((b - a : ℕ) : ℝ≥0∞) / N ≤ mean (unif (Fin N)) fun x => ind (a ≤ x.val ∧ x.val < b) := by
  rw [mean_unif, Fintype.card_fin]
  refine ENNReal.div_le_div_right ?_ _
  rw [sum_ind, Nat.cast_le, ← card_range (b - a)]
  refine card_le_card_of_injOn (fun u => Fin.ofNat N (a + u)) (fun u hu => ?_) fun u hu v hv e => ?_
  · have := mem_range.1 hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.val_ofNat, Nat.mod_eq_of_lt (show a + u < N by omega)]; omega
  · have := mem_range.1 hu; have := mem_range.1 hv; have e := congrArg Fin.val e
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (show a + u < N by omega), Nat.mod_eq_of_lt (show a + v < N by omega)] at e; omega
theorem box_lower {n N m : ℕ} [NeZero N] {i : Fintype (Fin n → Fin N)} (a b : Fin n → ℕ) (hb : ∀ k, b k ≤ N) (h : N ^ n ≤ m * ∏ k, (b k - a k)) :
    1 ≤ m * mean (unif (Fin n → Fin N)) fun Z => ind (∀ k, a k ≤ (Z k).val ∧ (Z k).val < b k) := by
  rw [mean_forall fun k (x : Fin N) => a k ≤ x.val ∧ x.val < b k]
  refine le_trans ?_ (mul_le_mul_right (prod_le_prod' fun k _ => between (hb k)) _)
  simp only [div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  rw [← mul_assoc, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp [NeZero.ne N])) (.inl (by simp)), one_mul]
  exact_mod_cast h
def Inner (κ : QuotientMask) : Prop := ∀ c, 2561 ≤ (κ c).val ∧ (κ c).val < 2 ^ 20 - 2561
theorem inner_chance : 1 ≤ (2048 : ℕ) * mean (unif QuotientMask) fun κ => ind (Inner κ) :=
  box_lower (fun _ => 2561) (fun _ => 2 ^ 20 - 2561) (fun _ => by decide) (by rw [prod_const, card_univ, Fintype.card_fin]; decide +kernel)
theorem kept_of {A s κ} (hs : s ∈ Stock.key.support) (t : KeyTest s) (h : Inner κ) : Kept (testBits s) (maskedImage A s κ) := by
  have hs := Stock.key_short hs
  have v {y : ℤ} (h₀ : 0 ≤ y) (h₁ : y < Moulin.P) : ((y : Fp).val : ℤ) = y := by rw [ZMod.val_intCast, Int.emod_eq_of_lt h₀ h₁]
  refine ⟨Prod.ext (decide_eq_true ?_) (decide_eq_true ?_), fun c => ?_⟩
  · have : 0 ≤ paired 1 16 s s 0 := by
      have s0 (e) : sg 0 e = 1 := by by_cases h : e = 0 <;> simp [sg, h]
      simp only [paired, mul_conj, s0, zero_sub, one_mul]
      exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
        (mul_nonneg (by decide) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _))
    have := v this (t.1.trans_lt (by decide)); have := t.1; omega
  · have := v (sides_sq _) (t.2.trans_lt (by decide)); have := t.2; omega
  · have ha (j k) : |(A c.divNat j k).valMinAbs| ≤ 4190208 := by
      have := ZMod.natAbs_valMinAbs_le (A c.divNat j k); rw [Int.abs_eq_natAbs]; exact_mod_cast this
    have h1 : |∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat| ≤ 5 * (256 * (4190208 * 4)) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => abs_ringMul_le (ha j) (size_le_iff_abs.1 hs.1) j _).trans (by simp))
    have h2 := size_le_iff_abs.1 hs.2 c
    have h3 := h c
    rw [abs_le] at h1 h2
    have := v (y := ∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c + q * (κ c).val)
      (by simp only [q]; omega) (by simp only [q, Moulin.P]; omega)
    simp only [maskedImage, q] at this ⊢; omega
end Moulin.Rates
