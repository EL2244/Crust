import Nunatak.Statement.Protocol
import Common.LowBits.Proof.KeysRing
import Common.LowBits.Proof.KeysMoment
import Common.Tools.Ring
import Common.Tools.Rounding
/-! # The mean energy of `c t₀` for a uniform `t` and a challenge that reads `t₁`

On all but 9,217 values of a coefficient of `t`, a flip keeps its high part and negates its low part. So two low parts are
almost uncorrelated given `t₁`, and the squares of `c t₀` have a mean sum near 49 times that of the squares of `t₀`. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Function Common
open Finset hiding image fold
open Common.LowBits (fold sum_periodic expect_prod_pi)
open scoped BigOperators

section Flip
variable {ι α κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem expect_flip {φ : α → α} (hφ : Involutive φ) {lo b : α → ℝ} (hb : ∀ x, lo x + lo (φ x) = 2 * b x) (i : ι)
    (G : (ι → α) → ℝ) (hG : ∀ t, G (update t i (φ (t i))) = G t) :
    𝔼 t, G t * lo (t i) = 𝔼 t, G t * b (t i) := by
  have inv : Involutive fun t : ι → α => update t i (φ (t i)) := fun t => by
    simp only [update_idem, update_self, hφ (t i), update_eq_self]
  have e : 𝔼 t, G t * lo (φ (t i)) = 𝔼 t, G t * lo (t i) :=
    Finset.expect_equiv inv.toPerm (by simp) fun t _ => by
      simp only [Involutive.coe_toPerm, hG, update_self]
  have s : 𝔼 t, G t * lo (t i) + 𝔼 t, G t * lo (φ (t i)) = 2 * 𝔼 t, G t * b (t i) := by
    rw [← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_congr rfl fun t _ => by rw [← mul_add, hb]; ring
  linarith

theorem expect_two (f g : α → ℝ) {i j : ι} (h : i ≠ j) :
    𝔼 t : ι → α, f (t i) * g (t j) = (𝔼 x, f x) * 𝔼 x, g x := by
  have e := expect_prod_pi (ι := ι) fun k => if k = i then f else if k = j then g else fun _ => 1
  rw [Finset.prod_eq_mul i j h (fun k _ hk => by
    simp only [if_neg hk.1, if_neg hk.2]; exact Finset.expect_const univ_nonempty _) (by simp) (by simp),
    if_pos rfl, if_neg h.symm, if_pos rfl] at e
  rw [← e]
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [Finset.prod_eq_mul i j h (fun k _ hk => by simp only [if_neg hk.1, if_neg hk.2]) (by simp) (by simp),
    if_pos rfl, if_neg h.symm, if_pos rfl]

theorem expect_one (f : α → ℝ) (i : ι) : 𝔼 t : ι → α, f (t i) = 𝔼 x, f x := by
  have e := expect_prod_pi (ι := ι) fun k => if k = i then f else fun _ => 1
  rw [Finset.prod_eq_single i (fun k _ hk => by
    simp only [if_neg hk]; exact Finset.expect_const univ_nonempty _) (by simp), if_pos rfl] at e
  rw [← e]
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [Finset.prod_eq_single i (fun k _ hk => by simp only [if_neg hk]) (by simp), if_pos rfl]

/-- Two low parts are almost uncorrelated under a weight that reads the high parts alone. -/
theorem cross_le {φ : α → α} (hφ : Involutive φ) {lo b : α → ℝ} (hb : ∀ x, lo x + lo (φ x) = 2 * b x)
    {hi : α → κ} (hh : ∀ x, hi (φ x) = hi x) (g : (ι → κ) → ℝ) {C : ℝ} (hg : ∀ u, |g u| ≤ C) {i j : ι} (h : i ≠ j) :
    𝔼 t : ι → α, g (fun k => hi (t k)) * (lo (t i) * lo (t j)) ≤ C * ((𝔼 x, |b x|) * 𝔼 x, |b x|) := by
  have keep (i : ι) (t : ι → α) : (fun k => hi (update t i (φ (t i)) k)) = fun k => hi (t k) := funext fun k => by
    by_cases e : k = i
    · rw [e, update_self, hh]
    · rw [update_of_ne e]
  have e1 := expect_flip hφ hb i (fun t => g (fun k => hi (t k)) * lo (t j)) fun t => by
    simp only [keep, update_of_ne h.symm]
  have e2 := expect_flip hφ hb j (fun t => g (fun k => hi (t k)) * b (t i)) fun t => by
    simp only [keep, update_of_ne h]
  calc _ = 𝔼 t : ι → α, g (fun k => hi (t k)) * lo (t j) * lo (t i) := Finset.expect_congr rfl fun t _ => by ring
    _ = 𝔼 t : ι → α, g (fun k => hi (t k)) * b (t i) * lo (t j) := e1.trans (Finset.expect_congr rfl fun t _ => by ring)
    _ ≤ 𝔼 t : ι → α, C * (|b (t i)| * |b (t j)|) := e2.trans_le (Finset.expect_le_expect fun t _ => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hg _) (by positivity))
    _ = _ := by rw [← Finset.mul_expect, expect_two (fun x => |b x|) (fun x => |b x|) h]
end Flip

/-- The values on which the flip acts: inner cells of Power2Round, apart from the low part `4096`. -/
def Inner (x : Fq) : Prop := 4097 ≤ x.val ∧ x.val ≤ 8376319 ∧ x.val % 8192 ≠ 4096
/-- The flip of a coefficient of `t`. -/
def flip (x : Fq) : Fq := if Inner x then ((x.val - 2 * modpm x.val 8192 : ℤ) : Fq) else x
/-- The low part where the flip does not act. -/
def edge (x : Fq) : ℝ := if Inner x then 0 else (modpm x.val 8192 : ℤ)
/-- The high part of a coefficient. -/
def highOne (x : Fq) : Fin 1024 := .ofNat _ ((x.val - modpm x.val 8192) / 8192).toNat

theorem flip_val {x : Fq} (h : Inner x) : ((flip x).val : ℤ) = x.val - 2 * modpm x.val 8192 := by
  obtain ⟨h0, h1, h2⟩ := id h
  refine val_of_int (if_pos h) ?_ ?_ <;> unfold modpm <;> split_ifs <;> omega

theorem flip_facts {x : Fq} (h : Inner x) : Inner (flip x) ∧ modpm (flip x).val 8192 = -modpm x.val 8192 := by
  have e := flip_val h
  obtain ⟨h0, h1, h2⟩ := h
  unfold Inner
  generalize (flip x).val = y at e ⊢
  generalize x.val = n at e h0 h1 h2 ⊢
  unfold modpm at e ⊢
  split_ifs at e ⊢ <;> omega

theorem flip_flip : Involutive flip := fun x => by
  by_cases h : Inner x
  · have e := flip_val (flip_facts h).1
    rw [(flip_facts h).2, flip_val h] at e
    exact ZMod.val_injective q (by omega)
  · have e : flip x = x := if_neg h
    rw [e, e]

theorem low_flip (x : Fq) : ((modpm x.val 8192 : ℤ) : ℝ) + (modpm (flip x).val 8192 : ℤ) = 2 * edge x := by
  unfold edge
  by_cases h : Inner x
  · rw [(flip_facts h).2, if_pos h]; push_cast; ring
  · rw [show flip x = x from if_neg h, if_neg h]; ring

theorem high_flip (x : Fq) : highOne (flip x) = highOne x := by
  by_cases h : Inner x
  · unfold highOne
    rw [(flip_facts h).2, flip_val h]
    congr 3
    ring
  · rw [show flip x = x from if_neg h]

theorem card_outer : #{x : Fq | ¬ Inner x} ≤ 9217 := by
  have sub : ({x : Fq | ¬ Inner x} : Finset Fq) ⊆ ((range 4097 ∪ Ico 8376320 8380417) ∪
      (range 1023).image fun h => 8192 * h + 4096).image fun n : ℕ => (n : Fq) := fun x hx => by
    have h := (mem_filter.1 hx).2
    have hv : x.val < 8380417 := ZMod.val_lt x
    refine mem_image.2 ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    unfold Inner at h
    rw [mem_union, mem_union, mem_range, mem_Ico, mem_image]
    by_cases a : x.val < 4097
    · exact .inl (.inl a)
    by_cases b : 8376320 ≤ x.val
    · exact .inl (.inr ⟨b, hv⟩)
    exact .inr ⟨x.val / 8192, mem_range.2 (by omega), by omega⟩
  refine (card_le_card sub).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  refine (add_le_add (card_union_le _ _) card_image_le).trans ?_
  rw [card_range, card_range, Nat.card_Ico]

theorem mean_edge : 𝔼 x, |edge x| ≤ 5 := by
  have pt (x : Fq) : |edge x| ≤ 4096 * if ¬ Inner x then 1 else 0 := by
    unfold edge
    by_cases h : Inner x
    · simp [h]
    · rw [if_neg h, if_pos h, mul_one]
      have : |modpm x.val 8192| ≤ 4096 := by
        rw [abs_le]; unfold modpm; split_ifs <;> omega
      exact_mod_cast this
  refine (Finset.expect_le_expect fun x _ => pt x).trans ?_
  rw [← Finset.mul_expect, expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card]
  have c : (#{x : Fq | ¬ Inner x} : ℝ) ≤ 9217 := by exact_mod_cast card_outer
  generalize (#{x : Fq | ¬ Inner x} : ℝ) = N at c
  rw [← mul_div_assoc, div_le_iff₀ (by norm_num [q])]
  norm_num [q]
  linarith

theorem sum_fold : ∑ r ∈ range 8192, fold r ^ 2 = 45812985856 := by decide +kernel

theorem mean_low_sq : 𝔼 x : Fq, ((modpm x.val 8192 : ℤ) : ℝ) ^ 2 ≤ 5592406 := by
  have sq (n : ℕ) : ((modpm n 8192 : ℤ) : ℝ) ^ 2 = (fold (n % 8192) : ℝ) ^ 2 := by
    have : (modpm n 8192) ^ 2 = (fold (n % 8192) : ℤ) ^ 2 := by
      rw [sq_eq_sq_iff_eq_or_eq_neg]
      unfold modpm fold
      split_ifs <;> omega
    exact_mod_cast this
  have one : ∑ r ∈ range 8192, (fold r : ℝ) ^ 2 = 45812985856 := by exact_mod_cast sum_fold
  have all : ∑ x : Fq, ((modpm x.val 8192 : ℤ) : ℝ) ^ 2 = ∑ n ∈ range (8192 * 1023 + 1), ((modpm n 8192 : ℤ) : ℝ) ^ 2 := by
    refine sum_nbij ZMod.val (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun x _ y _ h => ZMod.val_injective q h)
      (fun n hn => ⟨(n : Fq), by simp, ZMod.val_cast_of_lt (mem_range.1 hn)⟩) fun _ _ => rfl
  rw [expect_eq_sum_div_card, card_univ, ZMod.card, all, sum_range_succ]
  simp only [sq]
  rw [sum_periodic fun r => (fold r : ℝ) ^ 2, div_le_iff₀ (by norm_num [q]), one]
  norm_num [fold, q]

/-- The inner product of columns `e` and `e'` of the matrix of the product with `c`. -/
def gram {n : ℕ} [NeZero n] (c : Fin n → ℤ) (e e' : Fin n) : ℤ :=
  ∑ k, (if e ≤ k then c (k - e) else -c (k - e)) * (if e' ≤ k then c (k - e') else -c (k - e'))

theorem abs_gram_le {n : ℕ} [NeZero n] {c : Fin n → ℤ} (h : ∑ k, c k ^ 2 ≤ 49) (e e' : Fin n) : |gram c e e'| ≤ 49 := by
  have col (e : Fin n) : ∑ k, c (k - e) ^ 2 ≤ 49 := ((Equiv.subRight e).sum_comp fun k => c k ^ 2).trans_le h
  have two : 2 * |gram c e e'| ≤ ∑ k, c (k - e) ^ 2 + ∑ k, c (k - e') ^ 2 := by
    rw [← sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    generalize c (k - e) = x
    generalize c (k - e') = y
    have : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_mul, ← sq_abs x, ← sq_abs y]
      nlinarith [sq_nonneg (|x| - |y|)]
    split_ifs <;> simpa only [neg_mul, mul_neg, neg_neg, abs_neg] using this
  linarith [col e, col e']

theorem energy_gram (c : Fin 256 → ℤ) (w : Vec 6 ℤ) : ∑ k, scale c w k ^ 2 =
    ∑ r : Fin 6, ∑ e, ∑ e', gram c e e' * (w (finProdFinEquiv (r, e)) * w (finProdFinEquiv (r, e'))) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Int.cast_id, sq, sum_mul_sum]
  simp only [gram, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e' _ => sum_congr rfl fun k _ => by ring

theorem energy_le (c : Vec 6 (Fin 1024) → Fin 256 → ℤ) (hc : ∀ t1, ∑ k, c t1 k ^ 2 ≤ 49) :
    (𝔼 t : Vec 6 Fq, ((∑ k, scale (c (high t)) (low t) k ^ 2 : ℤ) : ℝ)) ≤ 421400000000 := by
  have g (t1) (e e' : Fin 256) : |(gram (c t1) e e' : ℝ)| ≤ 49 := by exact_mod_cast abs_gram_le (hc t1) e e'
  have term (r : Fin 6) (e e' : Fin 256) : (𝔼 t : Vec 6 Fq, (gram (c (high t)) e e' : ℝ) *
      ((low t (finProdFinEquiv (r, e)) : ℝ) * low t (finProdFinEquiv (r, e')))) ≤
      (if e' = e then 49 * 5592406 else 0) + 49 * 25 := by
    by_cases h : e' = e
    · rw [if_pos h, h]
      have e1 := expect_one (fun x : Fq => ((modpm x.val 8192 : ℤ) : ℝ) ^ 2) (finProdFinEquiv (r, e))
      have e2 := mul_le_mul_of_nonneg_left (e1.trans_le mean_low_sq) (show (0 : ℝ) ≤ 49 by norm_num)
      rw [Finset.mul_expect] at e2
      refine le_trans (Finset.expect_le_expect fun t _ => ?_) (e2.trans (by norm_num))
      rw [← sq, low_form]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (g _ _ _)) (sq_nonneg _)
    · rw [if_neg h, zero_add]
      have ne : finProdFinEquiv (r, e) ≠ finProdFinEquiv (r, e') := fun x =>
        h (congrArg Prod.snd (finProdFinEquiv.injective x)).symm
      have e1 := cross_le flip_flip low_flip high_flip (fun u => (gram (c u) e e' : ℝ)) (fun u => g u e e') ne
      have e0 : 0 ≤ 𝔼 x, |edge x| := Finset.expect_nonneg fun _ _ => abs_nonneg _
      have e2 := mul_le_mul mean_edge mean_edge e0 (by norm_num)
      rewrite [low_fun, high_fun]
      exact e1.trans (by linarith)
  simp only [energy_gram, Int.cast_sum, Int.cast_mul, Finset.expect_sum_comm]
  refine (sum_le_sum fun r _ => sum_le_sum fun e _ => sum_le_sum fun e' _ => term r e e').trans ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem sum_sq_whole {c : Fin 256 → ℤ} (hc : ∀ k, |c k| ≤ 1) (h : Whole c) : ∑ k, c k ^ 2 ≤ 49 := by
  unfold Whole at h
  rw [← sum_filter_of_ne (p := fun k => c k ≠ 0) fun k _ hk e => hk (by rw [e]; rfl)]
  refine (sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by rw [h]; rfl)
  have := abs_le.1 (hc k)
  nlinarith

/-- **The mean energy of `c t₀`**, for a uniform `t` and a whole challenge that reads `t₁` alone. -/
theorem energy_mean (c : Vec 6 (Fin 1024) → Fin 256 → ℤ) (hc : ∀ t1 k, |c t1 k| ≤ 1) :
    (𝔼 t : Vec 6 Fq, if Whole (c (high t)) then ((∑ k, scale (c (high t)) (low t) k ^ 2 : ℤ) : ℝ) else 0) ≤
      421400000000 := by
  refine le_trans (le_of_eq (Finset.expect_congr rfl fun t _ => ?_))
    (energy_le (fun t1 => if Whole (c t1) then c t1 else 0) fun t1 => ?_)
  · split_ifs
    · rfl
    · simp only [zero_scale, Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero, Int.cast_zero]
  · split_ifs with h
    · exact sum_sq_whole (hc t1) h
    · simp

/-- The mean of the bound on the chance of more than 55 hints. -/
theorem load_mean' (c : Vec 6 (Fin 1024) → Fin 256 → ℤ) (hc : ∀ t1 k, |c t1 k| ≤ 1) :
    (𝔼 t : Vec 6 Fq, if Whole (c (high t)) then
      min 1 ((((∑ k, |scale (c (high t)) (low t) k| : ℤ) : ℝ) / 523301) ^ 2 / 3080) else 0) ≤ 77 / 100 := by
  have e := mul_le_mul_of_nonneg_left (energy_mean c hc) (show (0 : ℝ) ≤ 1536 / 523301 ^ 2 / 3080 by norm_num)
  rw [Finset.mul_expect] at e
  refine le_trans (Finset.expect_le_expect fun t _ => ?_) (e.trans (by norm_num))
  split_ifs
  · refine (min_le_right _ _).trans ?_
    generalize scale (c (high t)) (low t) = w
    have cs : (∑ k, |w k|) ^ 2 ≤ 1536 * ∑ k, w k ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => |w k|)
      simp only [card_univ, Fintype.card_fin, sq_abs] at this
      exact this
    have cs' : ((∑ k, |w k| : ℤ) : ℝ) ^ 2 ≤ 1536 * ((∑ k, w k ^ 2 : ℤ) : ℝ) := by exact_mod_cast cs
    generalize ((∑ k, |w k| : ℤ) : ℝ) = S at cs' ⊢
    generalize ((∑ k, w k ^ 2 : ℤ) : ℝ) = T at cs' ⊢
    rw [div_pow]
    linarith
  · rw [mul_zero]

theorem load_mean (c : Vec 6 (Fin 1024) → Fin 256 → ℤ) (hc : ∀ t1 k, |c t1 k| ≤ 1) :
    (𝔼 t : Vec 6 Fq, if Whole (c (high t)) then
      min 1 ((((∑ k, |scale (c (high t)) (low t) k| : ℤ) : ℝ) / 523301) ^ 2 / 3080) else 0) ≤ 79 / 100 :=
  (load_mean' c hc).trans (by norm_num)
end Nunatak.Protocol.RateProof
