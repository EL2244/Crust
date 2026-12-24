import Rejected.Roots
open Finset Real
namespace Rejected
noncomputable section
open Classical

attribute [local irreducible] q suppIn
namespace Window

theorem mem_suppIn {T : Finset (Fin 256)} {c : Poly} : c ∈ suppIn T ↔ ∀ s, s ∉ T → c s = 0 := by
  unfold suppIn; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem amgm (d : ℕ) (hd : 0 < d) (x : ℕ → ℝ) (hx : ∀ t, 0 ≤ x t) :
    ∏ t ∈ range d, x t ≤ (∑ t ∈ range d, x t ^ d) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 ≤ ∑ t ∈ range d, x t ^ d := sum_nonneg fun t _ => pow_nonneg (hx t) d
  have hm0 : 0 ≤ (∑ t ∈ range d, x t ^ d) / d := div_nonneg hs hdR.le
  rcases hs.eq_or_lt with h0 | hpos
  · have h1 : x 0 ^ d = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun t _ => pow_nonneg (hx t) d)).1 h0.symm 0 (mem_range.2 hd)
    have h2 : x 0 = 0 := pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hd) |>.1 h1
    rw [prod_eq_zero (mem_range.2 hd) h2]; exact hm0
  · set m := (∑ t ∈ range d, x t ^ d) / d with hm
    have hmpos : 0 < m := div_pos hpos hdR
    have h1 : ∏ t ∈ range d, (x t ^ d / m) ≤ ∏ t ∈ range d, exp (x t ^ d / m - 1) := by
      apply prod_le_prod₀
      · intro t _; exact div_nonneg (pow_nonneg (hx t) d) hmpos.le
      · intro t _; have := add_one_le_exp (x t ^ d / m - 1); linarith
    have h2 : ∑ t ∈ range d, (x t ^ d / m - 1) = 0 := by
      rw [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
      have : (∑ t ∈ range d, x t ^ d) = m * d := by rw [hm]; field_simp
      rw [this]; field_simp; ring
    rw [← exp_sum, h2, exp_zero, prod_div_distrib, prod_const, card_range, prod_pow,
      div_le_one (pow_pos hmpos d)] at h1
    by_contra hc
    have hc : m < ∏ t ∈ range d, x t := not_le.1 hc
    have := pow_lt_pow_left₀ hc hmpos.le (Nat.pos_iff_ne_zero.1 hd)
    linarith

theorem prod_blocks (f : ℕ → ℝ) (r d : ℕ) :
    ∏ i ∈ range (d * r), f i = ∏ t ∈ range d, ∏ s ∈ range r, f (t * r + s) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.succ_mul, prod_range_add, ih, prod_range_succ]

theorem prod_le_blocks (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (r d n : ℕ) (h : d * r ≤ n) :
    ∏ i ∈ range n, f i ≤ ∏ t ∈ range d, ∏ s ∈ range r, f (t * r + s) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prod_range_add, ← prod_blocks]
  apply mul_le_of_le_one_right (prod_nonneg fun i _ => h0 i)
  exact prod_le_one₀ (fun i _ => h0 _) (fun i _ => h1 _)

theorem sum_inj {α β ι : Type} [Fintype β] [Fintype ι] (s : Finset α) (φ : α → ι → β)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, φ x = φ y → x = y) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s, ∏ i, g (φ x i) ≤ (∑ x, g x) ^ Fintype.card ι := by
  have h1 : ∑ x ∈ s, ∏ i, g (φ x i) = ∑ u ∈ s.image φ, ∏ i, g (u i) := (sum_image (f := fun u : ι → β => ∏ i, g (u i)) hφ).symm
  have h2 : (∑ x, g x) ^ Fintype.card ι = ∑ u ∈ Fintype.piFinset (fun _ : ι => (univ : Finset β)), ∏ i, g (u i) := by
    rw [← prod_univ_sum (fun _ : ι => (univ : Finset β)) (fun _ x => g x), prod_const, card_univ]
  rw [h1, h2]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u _; simp
  · intro u _ _; exact prod_nonneg fun i _ => hg _

theorem synth_eq (T : Finset (Fin 256)) (c : Poly) (hc : c ∈ suppIn T) (t : ℕ) :
    synth c t = ∑ s ∈ T, c s * root s ^ t := by
  unfold synth
  have hc' : ∀ s, s ∉ T → c s = 0 := mem_suppIn.1 hc
  symm
  apply sum_subset (subset_univ T)
  intro s _ hs; rw [hc' s hs, zero_mul]

theorem window_inj (T : Finset (Fin 256)) (o : ℕ) (c : Poly) (hc : c ∈ suppIn T) (c' : Poly) (hc' : c' ∈ suppIn T)
    (h : ∀ t < T.card, synth c (o + t) = synth c' (o + t)) : c = c' := by
  have hv := vandermonde T root (fun s => (c s - c' s) * root s ^ o) (fun s _ t _ hst => root_injective hst) (by
    intro t ht
    have := h t ht
    rw [synth_eq T c hc, synth_eq T c' hc'] at this
    have h2 : ∑ s ∈ T, (c s - c' s) * root s ^ o * root s ^ t
        = ∑ s ∈ T, c s * root s ^ (o + t) - ∑ s ∈ T, c' s * root s ^ (o + t) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro s _; rw [pow_add]; ring
    rw [h2, this, sub_self])
  funext s
  by_cases hs : s ∈ T
  · have := hv s hs
    rcases mul_eq_zero.1 this with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 (pow_ne_zero _ (root_ne_zero s))
  · rw [mem_suppIn.1 hc s hs, mem_suppIn.1 hc' s hs]

end Window
open Window

/-- d disjoint windows of T.card coefficients. -/
theorem window {a : ℝ} (ha : 0 < a) (T : Finset (Fin 256)) (d : ℕ) (hd : 0 < d) (h : d * T.card ≤ 256) :
    Ssum a T ≤ (∑ x : Zq, w a x ^ d) ^ T.card := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have step : ∀ c : Poly, ∏ i : Fin 256, w a (synth c i) ≤
      (∑ t ∈ range d, (∏ s ∈ range T.card, w a (synth c (t * T.card + s))) ^ d) / d := by
    intro c
    rw [Fin.prod_univ_eq_prod_range (fun i => w a (synth c i)) 256]
    refine le_trans (prod_le_blocks (fun i => w a (synth c i)) (fun i => w_nonneg ha _) (fun i => w_le_one a _)
      T.card d 256 h) ?_
    exact amgm d hd (fun t => ∏ s ∈ range T.card, w a (synth c (t * T.card + s)))
      (fun t => prod_nonneg fun s _ => w_nonneg ha _)
  have win : ∀ o : ℕ, ∑ c ∈ suppIn T, (∏ s ∈ range T.card, w a (synth c (o + s))) ^ d
      ≤ (∑ x : Zq, w a x ^ d) ^ T.card := by
    intro o
    have := sum_inj (suppIn T) (fun c (s : Fin T.card) => synth c (o + s))
      (fun c hc c' hc' hcc => window_inj T o c hc c' hc' fun t ht => congrFun hcc ⟨t, ht⟩)
      (fun x => w a x ^ d) (fun x => pow_nonneg (w_nonneg ha x) d)
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq ?_) this
    apply sum_congr rfl; intro c _
    rw [← prod_pow, ← Fin.prod_univ_eq_prod_range (fun s => w a (synth c (o + s)) ^ d) T.card]
  unfold Ssum
  refine le_trans (sum_le_sum fun c _ => step c) ?_
  rw [← sum_div, sum_comm, div_le_iff₀ hdR]
  refine le_trans (sum_le_sum fun t _ => win (t * T.card)) ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

end
end Rejected
