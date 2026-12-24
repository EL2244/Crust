import Common.Regularity.Main
import Common.Regularity.Proof.Span
import Common.Tools.Mean
/-! # How many nonces in a box have their image in a box of two cells at each place -/
noncomputable section
namespace NunatakCores
open Classical Function Finset Common Common.Regularity
open scoped ENNReal

theorem hat_sdiff {S T : Finset Fq} (h : T ⊆ S) (x : Fq) : hat S x = hat (S \ T) x + hat T x := (sum_sdiff h).symm
theorem span_subset {a b : ℤ} {m n : ℕ} (h0 : a ≤ b) (h1 : b + n ≤ a + m) : span b n ⊆ span a m := fun _ hx => by
  obtain ⟨j, j0, j1, e⟩ := mem_span.1 hx
  exact mem_span.2 ⟨j, by omega, by omega, e⟩
theorem hat_append (a : ℤ) {m n : ℕ} (h : m + n ≤ q) (x : Fq) : hat (span a (m + n)) x = hat (span a m) x + hat (span (a + m) n) x := by
  have e : span a (m + n) = span a m ∪ span (a + m) n := by
    ext y
    simp only [mem_union, mem_span]
    constructor
    · rintro ⟨j, j0, j1, e⟩
      by_cases c : j < a + m
      exacts [.inl ⟨j, j0, c, e⟩, .inr ⟨j, by omega, by push_cast at j1; omega, e⟩]
    · rintro (⟨j, j0, j1, e⟩ | ⟨j, j0, j1, e⟩)
      exacts [⟨j, j0, by push_cast; omega, e⟩, ⟨j, by omega, by push_cast; omega, e⟩]
  have d : Disjoint (span a m) (span (a + m) n) := by
    rw [← card_union_eq_card_add_card, ← e, card_span _ h, card_span _ (by omega), card_span _ (by omega)]
  rw [hat, e, sum_union d]; rfl
theorem hat_range (a : ℤ) (x : Fq) : ‖hat (span a 1048576) x‖ ≤ 1048576 * psiY x := by
  have s : span a 1048183 ⊆ span a 1048576 := span_subset le_rfl (by norm_num)
  rw [hat_sdiff s]
  exact (norm_add_le _ _).trans ((add_comm _ _).trans_le (Main.envY a a s x))
theorem hat_cell (a : ℤ) (x : Fq) : ‖hat (span a 523776) x‖ ≤ 523776 * psiF x := by
  have s : span a 523383 ⊆ span a 523776 := span_subset le_rfl (by norm_num)
  have := Main.envF a a 523776 523383 0 (.inl rfl) rfl s x
  rw [hat_sdiff s]
  refine (norm_add_le _ _).trans (le_trans ?_ (by exact_mod_cast this))
  exact le_add_of_nonneg_right (norm_nonneg _)
theorem hat_two (a : ℤ) (x : Fq) : ‖hat (span a 1047552) x‖ ≤ 1047552 * psiF x := by
  rw [show 1047552 = 523776 + 523776 from rfl, hat_append a (by norm_num [q])]
  have := hat_cell a x; have := hat_cell (a + (523776 : ℕ)) x
  exact (norm_add_le _ _).trans (by linarith)

/-- The values `y` in a box of the standard's width whose image lies in a box of two cells. -/
def hits (A : Mat) (lo : Vec 5 ℤ) (lo' : Vec 6 ℤ) : Finset (Vec 5 Fq) :=
  {y ∈ Fintype.piFinset fun i => span (lo i) 1048576 | ∀ k, A.app y k ∈ span (lo' k) 1047552}
theorem card_hits (A : Mat) (lo : Vec 5 ℤ) (lo' : Vec 6 ℤ) :
    (#(hits A lo lo') : ℝ) ≤ 1048576 ^ 1280 * ((1047552 / q) ^ 1536 * (1 + fine A)) := by
  have cY (i) : #(span (lo i) 1048576) = 1048576 := card_span _ (by norm_num [q])
  have cW (k) : #(span (lo' k) 1047552) = 1047552 := card_span _ (by norm_num [q])
  have h := (abs_le.1 (Main.oneMatrix A (fun i => span (lo i) 1048576) (fun k => span (lo' k) 1047552)
    fun i => card_pos.1 (by rw [cY]; norm_num))).2
  simp only [cY, cW, prod_const, card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [sub_le_iff_le_add', div_le_iff₀' (by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_add, mul_one, fine, bound, mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun v _ => ?_)
  have e : (1047552 / q : ℝ) ^ 1536 * ∏ k, psiF (v k) = ∏ k, 1047552 * psiF (v k) / q := by
    rw [show (1047552 / q : ℝ) ^ 1536 = ∏ _k : Fin (6 * 256), (1047552 / q : ℝ) by rw [prod_const, card_univ, Fintype.card_fin],
      ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by ring
  rw [← mul_assoc, e]
  have n0 (z : ℂ) (n : ℕ) : 0 ≤ ‖z‖ / (n : ℝ) := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have n1 (z : ℂ) : 0 ≤ ‖z‖ / (1048576 : ℝ) := div_nonneg (norm_nonneg _) (by norm_num)
  have p1 : ∏ k, ‖hat (span (lo' k) 1047552) (v k)‖ / q ≤ ∏ k, 1047552 * psiF (v k) / q :=
    prod_le_prod₀ (fun k _ => n0 _ _) fun k _ => div_le_div_of_nonneg_right (hat_two _ _) (Nat.cast_nonneg _)
  exact mul_le_mul p1 (prod_le_prod₀ (fun i _ => n1 _) fun i _ => (div_le_iff₀' (by norm_num)).2 (hat_range _ _))
    (prod_nonneg fun i _ => n1 _) ((prod_nonneg fun k _ => n0 _ _).trans p1)

theorem share_le : (8 : ℝ) ^ 1280 * (1048576 ^ 1280 * (1047552 / q) ^ 1536) / q ^ 1280 ≤ 1 / 2 ^ 4605 := by
  have h : 8 ^ 1280 * (1048576 ^ 1280 * 1047552 ^ 1536) * 2 ^ 4605 ≤ q ^ 1536 * q ^ 1280 := by decide +kernel
  have h' : (8 : ℝ) ^ 1280 * (1048576 ^ 1280 * 1047552 ^ 1536) * 2 ^ 4605 ≤ q ^ 1536 * q ^ 1280 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have q0 : (0 : ℝ) < q := by norm_num [q]
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h'

theorem mean_image {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (T : Finset α) (f : α × β → α) :
    mean (unif α) (fun ξ => ind (∃ y ∈ T, ∃ u, f (y, u) = ξ)) ≤ .ofReal (Fintype.card β * #T / Fintype.card α) := by
  have h := mean_unif_set (((T ×ˢ univ).image f : Finset α) : Set α) (Fintype.card β * #T)
    ((Set.encard_coe_eq_coe_finsetCard _).trans_le (Nat.cast_le.2 (card_image_le.trans_eq (by rw [card_product, card_univ, mul_comm]))))
  refine le_trans (mean_ind_mono _ fun ξ _ ⟨y, hy, u, e⟩ =>
    mem_coe.2 (mem_image.2 ⟨(y, u), mem_product.2 ⟨hy, mem_univ _⟩, e⟩)) (h.trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ← Nat.cast_mul, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem card_vec (k : ℕ) [NeZero k] : (Fintype.card (Vec 5 (ZMod k)) : ℝ) = k ^ 1280 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
/-- A uniform `ξ` is eight times such a value plus three bits with a small chance. -/
theorem mean_hits (A : Mat) (lo : Vec 5 ℤ) (lo' : Vec 6 ℤ) (f : Vec 5 Fq × Vec 5 (ZMod 8) → Vec 5 Fq) :
    mean (unif (Vec 5 Fq)) (fun ξ => ind (∃ y ∈ hits A lo lo', ∃ u, f (y, u) = ξ)) ≤ .ofReal ((1 + fine A) / 2 ^ 4605) := by
  refine (mean_image _ f).trans (ENNReal.ofReal_le_ofReal ?_)
  have f0 := Main.meanFine.1 A
  have q0 : (0 : ℝ) < (q : ℝ) ^ 1280 := pow_pos (by norm_num [q]) _
  have a0 : (0 : ℝ) ≤ 8 ^ 1280 := pow_nonneg (by norm_num) _
  have s := share_le
  have k := card_hits A lo lo'
  rw [card_vec, card_vec, Nat.cast_ofNat]
  generalize (8 : ℝ) ^ 1280 = a at *
  generalize (q : ℝ) ^ 1280 = b at *
  generalize (1048576 : ℝ) ^ 1280 = c at *
  generalize (1047552 / q : ℝ) ^ 1536 = d at *
  generalize (2 : ℝ) ^ 4605 = e at *
  calc _ ≤ a * (c * (d * (1 + fine A))) / b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k a0) q0.le
    _ = a * (c * d) / b * (1 + fine A) := by ring
    _ ≤ 1 / e * (1 + fine A) := mul_le_mul_of_nonneg_right s (add_nonneg zero_le_one f0)
    _ = _ := by ring
end NunatakCores
