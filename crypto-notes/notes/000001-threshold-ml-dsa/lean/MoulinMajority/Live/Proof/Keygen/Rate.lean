import Moulin.Proof.Chain.OneKey
import Moulin.Proof.Chain.EndAll
import Common.Tools.Mean
/-! # The chance that a key passes its test -/
open Common Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.KeyRate
open Classical Finset Function Shared.Games
open Shared.Gauss (times conj)
open scoped ENNReal

section
variable {W ι T : Type} [Fintype T] {Ω : Finset W} {X : W → ι → ℤ} {flip : ι → W → W} (hΩ : ∀ e, ∀ ω ∈ Ω, flip e ω ∈ Ω)
  (hf : ∀ e, ∀ ω ∈ Ω, flip e (flip e ω) = ω) (hX : ∀ e ω i, X (flip e ω) i = if i = e then -X ω i else X ω i)
include hΩ hf hX
theorem sum_lone {a b c d : ι} (h₁ : b ≠ a) (h₂ : c ≠ a) (h₃ : d ≠ a) : ∑ ω ∈ Ω, X ω a * X ω b * (X ω c * X ω d) = 0 := by
  have : ∑ ω ∈ Ω, X ω a * X ω b * (X ω c * X ω d) = ∑ ω ∈ Ω, -(X ω a * X ω b * (X ω c * X ω d)) :=
    sum_nbij' (flip a) (flip a) (hΩ a) (hΩ a) (hf a) (hf a) fun ω _ => by simp [hX, h₁, h₂, h₃]
  rw [sum_neg_distrib] at this; omega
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
def sg (k e : Fin 256) : ℤ := (if e ≤ k then 1 else -1) * if e = 0 then 1 else -1
theorem sg_sq (k e) : sg k e ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num
theorem mul_conj (p : Fin 256 → ℤ) (k) : times p (conj p) k = ∑ e, sg k e * (p (k - e) * p (-e)) := sum_congr rfl fun e _ => by
  unfold sg conj; split_ifs with h h' <;> simp [*]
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
theorem sides_sq (f : Fin 256 → ℤ) : 0 ≤ sides (f · ^ 2) := sum_nonneg fun k _ => sq_nonneg (f k)
theorem sum_two {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} (h : a ≠ b) (f f' : Fin 9 → ℝ) :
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

abbrev Ix := Fin (5 * 256) ⊕ Fin (6 * 256)
def coef (ω : Ix → Fin 9) (i : Ix) : ℤ := (ω i).val - 4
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
theorem sum_nine (f : ℤ → ℝ) : ∑ x : Fin 9, f (x.val - 4) = f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]; ring
theorem other (i : Ix) : ∃ j : Ix, i ≠ j := ⟨Sum.elim (fun _ => .inr 0) (fun _ => .inl 0) i, by cases i <;> simp⟩
section
variable {N : ℝ} (hN : N = 9 ^ Fintype.card Ix)
include hN
theorem two_coefs {a b : Ix} (h : a ≠ b) (f f' : ℤ → ℝ) : ∑ ω : Ix → Fin 9, f (coef ω a) * f' (coef ω b) =
    N * ((f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4) / 9 *
      ((f' (-4) + f' (-3) + f' (-2) + f' (-1) + f' 0 + f' 1 + f' 2 + f' 3 + f' 4) / 9)) := by
  rw [hN, ← sum_nine, ← sum_nine]; exact sum_two h (fun x => f (x.val - 4)) fun x => f' (x.val - 4)
theorem one_coef (a : Ix) (f : ℤ → ℝ) : ∑ ω : Ix → Fin 9, f (coef ω a) =
    N * ((f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4) / 9) := by
  obtain ⟨b, h⟩ := other a
  have := two_coefs hN h f fun _ => 1
  simp only [mul_one] at this
  rw [this]; ring
theorem sum_sq {T : Type} [Fintype T] (a : T → Ix) (inj : Injective a) (c : T → ℝ) (f : ℤ → ℝ) (v : ℝ)
    (zero : f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 = 0)
    (hv : (f (-4) ^ 2 + f (-3) ^ 2 + f (-2) ^ 2 + f (-1) ^ 2 + f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 + f 4 ^ 2) / 9 = v) :
    ∑ ω : Ix → Fin 9, (∑ t, c t * f (coef ω (a t))) ^ 2 = N * ((∑ t, c t ^ 2) * v) := by
  simp only [sq (∑ _, _), sum_mul_sum]
  rw [sum_comm, sum_congr rfl (g := fun t => N * (c t ^ 2 * v)) fun t _ => ?_, ← mul_sum, ← sum_mul]
  rw [sum_comm, sum_eq_single t (fun t' _ h => ?_) (by simp)]
  · have := one_coef hN (a t) fun x => c t ^ 2 * f x ^ 2
    refine (sum_congr rfl fun ω _ => by ring).trans (this.trans ?_)
    rw [← hv]; ring
  · have := two_coefs hN (inj.ne h.symm) (fun x => c t * f x) fun x => c t' * f x
    refine this.trans ?_
    simp only [← mul_add, zero]; ring
theorem w₁ : ∑ i, (wt i : ℝ) = 25856 := by simp [wt, Fintype.sum_sum_type]; norm_num
theorem centred_eq (ω) : (paired 1 16 (pairOf ω) (pairOf ω) 0 : ℝ) - 25856 * (20 / 3) = ∑ i, wt i * ((coef ω i : ℝ) ^ 2 - 20 / 3) := by
  simp only [paired_zero, mul_sub, sum_sub_distrib, ← sum_mul, w₁ hN]; push_cast; rfl
theorem first_moment : ∑ ω : Ix → Fin 9, ((paired 1 16 (pairOf ω) (pairOf ω) 0 : ℝ) - 25856 * (20 / 3)) = 0 := by
  simp only [centred_eq hN]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => (one_coef hN i fun x => wt i * ((x : ℝ) ^ 2 - 20 / 3)).trans ?_
  push_cast; ring
theorem second_moment : ∑ ω : Ix → Fin 9, ((paired 1 16 (pairOf ω) (pairOf ω) 0 : ℝ) - 25856 * (20 / 3)) ^ 2 = N * (394496 * (308 / 9)) := by
  have w₂ : ∑ i, (wt i : ℝ) ^ 2 = 394496 := by simp [wt, Fintype.sum_sum_type]; norm_num
  simp only [centred_eq hN]
  rw [sum_sq hN (fun i => i) injective_id (fun i => (wt i : ℝ)) (fun x => (x : ℝ) ^ 2 - 20 / 3) (308 / 9) (by norm_num) (by norm_num), w₂]
theorem sides_moment : ∑ ω : Ix → Fin 9, (sides (paired 1 16 (pairOf ω) (pairOf ω) · ^ 2) : ℝ) = N * (127 * (394496 * (400 / 9))) := by
  have w₃ (k) : ∑ t, (cf k t : ℝ) ^ 2 = 394496 := by
    have s (e) : (sg k e : ℝ) ^ 2 = 1 := by exact_mod_cast sg_sq k e
    simp [cf, Fintype.sum_sum_type, mul_pow, s]; norm_num
  simp only [sides, Int.cast_sum]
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
  have := two_coefs hN (ne t) (fun x => (x : ℝ) ^ 2) fun x => (x : ℝ) ^ 2
  push_cast at this ⊢
  rw [this]; ring
end

def image (A : Mat) (s : Pair) (c : Fin (6 * 256)) : ℤ := ∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c
def spot (c : Fin (6 * 256)) : Fin 5 × Fin 256 ⊕ Unit → Ix := Sum.map finProdFinEquiv fun _ => c
def entry (A : Mat) (c : Fin (6 * 256)) : Fin 5 × Fin 256 ⊕ Unit → ℤ := Sum.elim (fun t =>
  if t.2 ≤ c.modNat then (A c.divNat t.1 (c.modNat - t.2)).valMinAbs else -(A c.divNat t.1 (c.modNat - t.2)).valMinAbs) fun _ => 1
theorem image_eq (A : Mat) (ω c) : image A (pairOf ω) c = ∑ t, entry A c t * coef ω (spot c t) := by
  simp only [image, ringMul, Fintype.sum_sum_type, Fintype.sum_prod_type, entry, spot, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
    Fintype.sum_unique, one_mul]; rfl
theorem image_moment {N : ℝ} (hN : N = 9 ^ Fintype.card Ix) (N0 : 0 ≤ N) (A : Mat) (c) :
    ∑ ω : Ix → Fin 9, (image A (pairOf ω) c : ℝ) ^ 2 ≤ N * ((1280 * 4190208 ^ 2 + 1) * (20 / 3)) := by
  simp only [image_eq, Int.cast_sum, Int.cast_mul]
  rw [sum_sq hN (spot c) (finProdFinEquiv.injective.sumMap fun _ _ _ => rfl) (fun t => (entry A c t : ℝ)) (fun x => (x : ℝ)) (20 / 3)
    (by norm_num) (by norm_num)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by norm_num)) N0
  rw [Fintype.sum_sum_type]
  refine add_le_add ((sum_le_card_nsmul _ _ ((4190208 : ℝ) ^ 2) fun t _ => ?_).trans (by simp)) (by simp [entry])
  have h : |((A c.divNat t.1 (c.modNat - t.2)).valMinAbs : ℝ)| ≤ 4190208 := by
    have := ZMod.natAbs_valMinAbs_le (A c.divNat t.1 (c.modNat - t.2))
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [entry, Sum.elim_inl]
  split_ifs
  · exact h
  · rw [Int.cast_neg, abs_neg]; exact h

theorem mean_real {α : Type} {i : Fintype α} [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    mean (unif α) (fun a => .ofReal (f a)) = .ofReal ((∑ a, f a) / Fintype.card α) := by
  unfold mean
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun a _ => hf a, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
theorem mean_coordinate {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] {i : Fintype (ι → β)} (c : ι) (h : β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun v => h (v c)) = mean (unif β) h := by
  rw [show (fun v : ι → β => h (v c)) = fun v => (fun p : β × ({j // j ≠ c} → β) => h p.1) (Equiv.funSplitAt c β v) from rfl,
    mean_unif_congr (Equiv.funSplitAt c β) fun p => h p.1, mean_unif_prod]
  simp only [mean_const]
def Out (x : ℤ) (κ : Fin (2 ^ 20)) : Prop := ¬ (0 ≤ x + 8380417 * κ.val ∧ x + 8380417 * κ.val < 2 ^ 20 * 8380417)
theorem out_card (x : ℤ) : #{κ | Out x κ} ≤ x.natAbs / 8380417 + 1 := by
  rw [← card_range (_ + 1)]
  refine card_le_card_of_injOn (fun κ => if 0 ≤ x then 2 ^ 20 - 1 - κ.val else κ.val) (fun κ hκ => ?_) fun κ _ κ' _ e => ?_
  · have h : Out x κ := (mem_filter.1 hκ).2
    have := κ.2
    unfold Out at h
    refine mem_coe.2 (mem_range.2 ?_)
    dsimp only
    split_ifs <;> omega
  · have := κ.2; have := κ'.2
    dsimp only at e
    refine Fin.ext ?_
    split_ifs at e <;> omega
theorem out_mean (x : ℤ) : mean (unif (Fin (2 ^ 20))) (fun κ => .ofReal (if Out x κ then 1 else 0)) ≤
    .ofReal ((|(x : ℝ)| / 8380417 + 1) / 2 ^ 20) := by
  rw [mean_real _ fun _ => by split_ifs <;> norm_num, sum_boole, Fintype.card_fin]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ((#{κ | Out x κ} : ℕ) : ℝ) ≤ (x.natAbs / 8380417 + 1 : ℕ) := Nat.cast_le.2 (out_card x)
  have h' : ((x.natAbs / 8380417 : ℕ) : ℝ) ≤ |(x : ℝ)| / 8380417 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.cast_div_le (α := ℝ) (m := x.natAbs) (n := 8380417)
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

def Test (s : Pair) : Prop := paired 1 16 s s 0 ≤ 181888 ∧ sides (paired 1 16 s s · ^ 2) ≤ 3184000000
theorem gram_eq (cls : Class) (s : Pair) (k) : gram' cls.row s k = paired 1 16 s s k := by
  cases cls
  · show ((5 : ℕ) ^ 2 * selfSum s.1 k + (20 : ℕ) ^ 2 * selfSum s.2 k) / (5 : ℕ) ^ 2 = 1 * selfSum s.1 k + 16 * selfSum s.2 k
    push_cast; omega
  · show ((6 : ℕ) ^ 2 * selfSum s.1 k + (24 : ℕ) ^ 2 * selfSum s.2 k) / (6 : ℕ) ^ 2 = 1 * selfSum s.1 k + 16 * selfSum s.2 k
    push_cast; omega
theorem lives_of (cls : Class) (A : Mat) {s : Pair} {qm : Quotient} (t : Test s) (h : ∀ c, ¬ Out (image A s c) (qm c)) :
    Lives (bits cls.row s) (opened A s qm) := by
  have caps : cls.row.cap0 = 181888 ∧ cls.row.cap1 = 3184000000 := by cases cls <;> exact ⟨rfl, rfl⟩
  refine ⟨Prod.ext (decide_eq_true ?_) (decide_eq_true ?_), fun c => ?_⟩
  · have z : 0 ≤ paired 1 16 s s 0 := by
      have a := (abs_nonneg _).trans (selfSum_le s.1 0); have b := (abs_nonneg _).trans (selfSum_le s.2 0)
      show 0 ≤ 1 * selfSum s.1 0 + 16 * selfSum s.2 0
      omega
    have := val_small z (t.1.trans_lt (by decide)); have := t.1
    rw [gram_eq, caps.1]; omega
  · have := val_small (sides_sq _) (t.2.trans_lt (by decide)); have := t.2
    simp only [gram_eq, caps.2]; omega
  · have h' := not_not.1 (h c)
    have := val_small (x := image A s c + 8380417 * (qm c).val) h'.1 (h'.2.trans (by decide))
    have e : opened A s qm c = ((image A s c + 8380417 * (qm c).val : ℤ) : Fp) := rfl
    rw [e]
    show _ < 2 ^ 20 * 8380417
    omega
def cost (A : Mat) (s : Pair) : ℝ := (if Test s then 0 else 1) + ∑ c, (|(image A s c : ℝ)| / 8380417 + 1) / 2 ^ 20
theorem inner_le (cls : Class) (A : Mat) (s : Pair) :
    (mean (unif Quotient) fun qm => if Lives (bits cls.row s) (opened A s qm) then 0 else 1) ≤ .ofReal (cost A s) := by
  have nn (c) : 0 ≤ (|(image A s c : ℝ)| / 8380417 + 1) / 2 ^ 20 := by positivity
  rw [cost, ENNReal.ofReal_add (by split_ifs <;> norm_num) (sum_nonneg fun c _ => nn c), ENNReal.ofReal_sum_of_nonneg fun c _ => nn c]
  refine (mean_mono (g' := fun qm => .ofReal (if Test s then 0 else 1) + ∑ c, .ofReal (if Out (image A s c) (qm c) then 1 else 0)) _
    fun qm _ => ?_).trans ?_
  · by_cases l : Lives (bits cls.row s) (opened A s qm)
    · rw [if_pos l]; exact zero_le
    rw [if_neg l]
    by_cases t : Test s
    · obtain ⟨c, hc⟩ := not_forall.1 (mt (lives_of cls A t) l)
      refine le_add_left (le_trans ?_ (single_le_sum (f := fun c => ENNReal.ofReal (if Out (image A s c) (qm c) then 1 else 0))
        (fun _ _ => zero_le) (mem_univ c)))
      simp [not_not.1 hc]
    · simp [t]
  · rw [mean_add, mean_const, mean_sum]
    exact add_le_add le_rfl (sum_le_sum fun c _ => (mean_coordinate c fun κ => .ofReal (if Out (image A s c) κ then 1 else 0)).trans_le (out_mean _))
theorem cost_le (A : Mat) (s : Pair) : cost A s ≤ (((paired 1 16 s s 0 : ℝ) - 25856 * (20 / 3)) ^ 2 +
    2838 * ((paired 1 16 s s 0 : ℝ) - 25856 * (20 / 3)) + 1419 ^ 2) / 10934 ^ 2 + (sides (paired 1 16 s s · ^ 2) : ℝ) / 3184000000 +
    ∑ c, ((image A s c : ℝ) ^ 2 / (92 * 8380417 ^ 2 * 2 ^ 20) + 24 / 2 ^ 20) := by
  refine add_le_add ?_ (sum_le_sum fun c _ => ?_)
  · have s0 : (0 : ℝ) ≤ (sides (paired 1 16 s s · ^ 2) : ℤ) := Int.cast_nonneg (sides_sq _)
    generalize hx : (paired 1 16 s s 0 : ℝ) = x
    have e : (x - 25856 * (20 / 3)) ^ 2 + 2838 * (x - 25856 * (20 / 3)) + 1419 ^ 2 = (x - 25856 * (20 / 3) + 1419) ^ 2 := by ring
    rw [e]
    split_ifs with t
    · positivity
    rcases not_and_or.1 t with t | t
    · have : (181889 : ℝ) ≤ x := by rw [← hx]; exact_mod_cast not_le.1 t
      have : (10934 : ℝ) ^ 2 ≤ (x - 25856 * (20 / 3) + 1419) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      exact le_add_of_le_of_nonneg ((one_le_div (by norm_num)).2 this) (by positivity)
    · have : (3184000000 : ℝ) ≤ (sides (paired 1 16 s s · ^ 2) : ℤ) := by exact_mod_cast (not_le.1 t).le
      exact le_add_of_nonneg_of_le (by positivity) ((one_le_div (by norm_num)).2 this)
  · rw [← sq_abs]
    generalize |(image A s c : ℝ)| = y
    have := sq_nonneg (y / 8380417 - 46)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
theorem cost_sum (A : Mat) {N : ℝ} (hN : N = 9 ^ Fintype.card Ix) (N0 : 0 ≤ N) (card : (Fintype.card (Ix → Fin 9) : ℝ) = N) :
    ∑ ω : Ix → Fin 9, cost A (pairOf ω) ≤ N * (9 / 10) := by
  refine (sum_le_sum fun ω _ => cost_le A (pairOf ω)).trans ?_
  have im : ∑ ω : Ix → Fin 9, ∑ c, ((image A (pairOf ω) c : ℝ) ^ 2 / (92 * 8380417 ^ 2 * 2 ^ 20) + 24 / 2 ^ 20) ≤
      1536 * (N * ((1280 * 4190208 ^ 2 + 1) * (20 / 3)) / (92 * 8380417 ^ 2 * 2 ^ 20) + N * (24 / 2 ^ 20)) := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (N * ((1280 * 4190208 ^ 2 + 1) * (20 / 3)) / (92 * 8380417 ^ 2 * 2 ^ 20) + N * (24 / 2 ^ 20))
      fun c _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, card]
    exact add_le_add (div_le_div_of_nonneg_right (image_moment hN N0 A c) (by norm_num)) le_rfl
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, first_moment hN, second_moment hN,
    sides_moment hN, sum_const, card_univ, nsmul_eq_mul, card]
  refine (add_le_add le_rfl im).trans ?_
  nlinarith
theorem cost_nonneg (A : Mat) (s : Pair) : 0 ≤ cost A s :=
  add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun c _ => by positivity)
theorem fails_le (cls : Class) (A : Mat) :
    (mean keyLaw fun s => mean (unif Quotient) fun qm => if Lives (bits cls.row s) (opened A s qm) then 0 else 1) ≤ 9 / 10 := by
  have card : (Fintype.card (Ix → Fin 9) : ℝ) = 9 ^ Fintype.card Ix := by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have pos : (0 : ℝ) < Fintype.card (Ix → Fin 9) := Nat.cast_pos.2 Fintype.card_pos
  refine (mean_mono _ fun s _ => inner_le cls A s).trans ?_
  rw [keyLaw, mean_map, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ (Fin 9)) fun e => ENNReal.ofReal (cost A (keyOf e))]
  refine (mean_real (fun ω => cost A (pairOf ω)) fun _ => cost_nonneg _ _).trans_le ?_
  refine (ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 ((cost_sum A card pos.le rfl).trans_eq (mul_comm ..)))).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
end Moulin.Proof.KeyRate
