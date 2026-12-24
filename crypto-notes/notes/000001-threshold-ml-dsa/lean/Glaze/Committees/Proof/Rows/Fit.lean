import Glaze.Committees.Proof.Rows.CheckedA
import Glaze.Committees.Proof.Rows.CheckedB
import Glaze.Committees.Proof.Rows.CheckedC
import Glaze.Committees.Proof.Rows.CheckedD
import Glaze.Committees.Proof.Rows.CheckedE
import Glaze.Committees.Proof.Attempt.Masses
import Ogive.Proof.Rows.All
import Ogive.Proof.Integers.Scored
/-! # The rows meet the conditions -/
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Committees
open Common Real Ogive
open Ogive.Ints hiding lines tables line_of figures rate_ge check checked ratesOk plainOk plain
open Common.Smoothing (force force_eq)
open scoped ENNReal

theorem checked : ∀ x ∈ lines, Tabled x.1.ρ x.2 ∧ check x.1 x.2 = true := fun x m => by
  have use {a : ℕ} (h : checks a = true) (h' : reads a = true) (m : x ∈ (lines.drop a).take 1) : Tabled x.1.ρ x.2 ∧ check x.1 x.2 = true :=
    ⟨Cells.tabled_of_check closed outer _ _ (List.all_eq_true.1 h x m), List.all_eq_true.1 h' x m⟩
  have split (a : ℕ) (h : x ∈ lines.drop a) : x ∈ (lines.drop a).take 1 ∨ x ∈ lines.drop (a + 1) := by
    rwa [← List.take_append_drop 1 (lines.drop a), List.mem_append, List.drop_drop] at h
  refine (split 0 m).elim (use checks_0 reads_0) fun m => (split 1 m).elim (use checks_1 reads_1) fun m => (split 2 m).elim (use checks_2 reads_2) fun m =>
    (split 3 m).elim (use checks_3 reads_3) fun m => (split 4 m).elim (use checks_4 reads_4) fun m => (split 5 m).elim (use checks_5 reads_5) fun m =>
    (split 6 m).elim (use checks_6 reads_6) fun m => (split 7 m).elim (use checks_7 reads_7) fun m => (split 8 m).elim (use checks_8 reads_8) fun m =>
    (split 9 m).elim (use checks_9 reads_9) fun m => absurd m List.not_mem_nil
theorem rate_ge (ρ : Row) (h : ℕ) {R T W u : ℕ} (hR : ρ.ϱ⁻¹ ≤ R / 2 ^ 64) (hW : ρ.weight h T ≤ W / 2 ^ u)
    (c : 42 * W * (R ^ T * 768000 ^ 256) ≤ 10000 * 2 ^ u * ((2 ^ 64) ^ T * (768000 - h * ρ.level) ^ 256)) : 0.0042 ≤ ρ.rate h T := by
  have c' : (42 : ℝ) * W * (R ^ T * 768000 ^ 256) ≤ 10000 * 2 ^ u * ((2 ^ 64) ^ T * ((768000 - h * ρ.level : ℕ) : ℝ) ^ 256) := by exact_mod_cast c
  have R0 : (0 : ℝ) < R := by
    have := (inv_pos.2 (ratio_pos ρ)).trans_le hR
    rwa [lt_div_iff₀ (by positivity), zero_mul] at this
  have p : (0 : ℝ) < R ^ T * 768000 ^ 256 := by positivity
  have d := c'.trans (mul_le_mul_of_nonneg_left (pass_ge ρ h hR) (by positivity))
  rw [← mul_assoc (10000 * 2 ^ u : ℝ), mul_le_mul_iff_left₀ p] at d
  rw [le_div_iff₀ (by positivity)] at hW
  rw [Row.rate, le_div_iff₀ (one_pos.trans_le (one_le_weight ρ h T))]
  have q : (0 : ℝ) < 2 ^ u := by positivity
  exact le_of_mul_le_mul_right (by nlinarith) q
theorem heavy_lt {P : PMF ℤ} {l : List ℕ} {k : ℤ} (b : Below P l k (.ofReal (1 / 2 ^ 840))) (E : ℤ → Prop) [DecidablePred E]
    (h : heavy (fun n => decide (E n)) l k = true) : 1 / 2 ^ 200 < chance P E := by
  have e : mean P (fun n => .ofReal (if E n then 1 else 0)) = mean P fun n => ind (E n) :=
    congrArg _ (funext fun n => by unfold ind; split_ifs <;> simp)
  have := b.le_tsum (F := fun n => if E n then 1 else 0) (g := fun j => if decide (E (k + j)) then 1 else 0) (i := 0) (c := 1) (by positivity) zero_le_one
    (fun n => by positivity) (e ▸ mean_ind_ne_top _ _) fun j => by by_cases c : E (k + j) <;> simp [c]
  rw [tsum_eq P fun n => by positivity, e, mean_ind] at this
  refine lt_of_lt_of_le ?_ this
  rw [heavy, decide_eq_true_eq] at h
  have h' : (2 : ℝ) ^ 640 < dotN (fun j => if decide (E (k + j)) then 1 else 0) l 0 0 := by exact_mod_cast h
  rw [one_mul, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, show (2 : ℝ) ^ 840 = 2 ^ 640 * 2 ^ 200 by rw [← pow_add]]
  gcongr
/-- What the table of a line gives. -/
structure Read (r : Line) (Ω : ℕ) : Prop where
  range : chance (r.ρ.normalCount 3) (· < r.low) ≤ 1 / 2 ^ 200 ∧ chance (r.ρ.normalCount 3) (r.high < ·) ≤ 1 / 2 ^ 200
  tails : chance (r.ρ.normalCount 2) (· < r.cut) ≤ 1 / 2 ^ 200 ∧ chance (r.ρ.normalCount 2) (r.top < ·) ≤ 1 / 2 ^ 200
  weights : r.ρ.weight 1 r.cut ^ (r.α : ℝ) - 1 < 2 ^ 130 ∧ 1 / 2 ^ 70 < r.ρ.omega r.α r.cut
  rates : 0.0042 ≤ r.ρ.rate 1 r.top ∧ 0.0042 ≤ r.ρ.rate 3 0
  omega : r.ρ.omega r.α r.cut ≤ Ω / 2 ^ 76
  tight : 1 / 2 ^ 200 < chance (r.ρ.normalCount 3) (· < r.low + 1) ∧ 1 / 2 ^ 200 < chance (r.ρ.normalCount 3) (r.high - 1 < ·)
theorem figures {r : Line} {t : Table} (T : Tabled r.ρ t) (c : check r t = true) : Read r t.omega := by
  rw [check, force_eq, force_eq, forceL_eq, forceL_eq] at c
  generalize t.first.natAbs = A, 18850675170876015535 = R at c
  replace c := withConv_spec (withConv_spec (withConv_spec (withConv_spec c)))
  rw [Bool.and_eq_true, Bool.and_eq_true (heavy ..)] at c
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨s, tl⟩, om⟩, rt⟩, h1, h2⟩ := c
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at s
  rw [tailsOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at tl
  rw [omegaOk, force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at om
  dsimp only [Line.three] at s om tl
  rw [ratesOk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at rt
  obtain ⟨⟨⟨⟨⟨⟨first, wide⟩, e⟩, hR⟩, cut⟩, top⟩, size⟩ := s
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := tl
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := om
  obtain ⟨r1, r3⟩ := rt
  have hR := inv_ratio_le r.ρ hR
  have L := lists T first wide e hR size
  have h0 := ratio_pos r.ρ
  have L' := first ▸ L
  obtain ⟨top, htop⟩ := Int.eq_ofNat_of_zero_le top
  refine ⟨⟨L.three.tail h0 (by norm_num) _ t1, L.three.tail h0 (by norm_num) _ t2⟩, ⟨L.two.tail h0 (by norm_num) _ t3, L.two.tail h0 (by norm_num) _ t4⟩,
    ⟨?_, le_omega L' hR _ o4⟩, ⟨?_, rate_ge r.ρ 3 (T := 0) hR (weight_three_le L' hR) (by simpa only [pow_zero, one_mul] using r3)⟩,
    omega_le L' hR (by push_cast; omega) o1 o2 o3, heavy_lt L.under _ h1, heavy_lt L.under _ h2⟩
  · rw [rpow_natCast]; exact power_lt L' hR (by push_cast; omega) o1
  · rw [htop] at r1 ⊢
    exact rate_ge r.ρ 1 hR (weight_one_le L' hR (by push_cast; omega)) r1
theorem line_of {r : Line} (h : r ∈ rows) : ∃ t, (r, t) ∈ lines ∧ Read r t.omega := by
  rw [← List.map_fst_zip (l₁ := rows) (l₂ := tables) (by decide +kernel)] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x.2, hx, figures (checked x hx).1 (checked x hx).2⟩
theorem sized : ∀ r ∈ rows, (r.ρ.L = 0 ∧ 2 * 1183 ^ 2 ≤ r.ρ.V ∧ 88 ≤ r.α) ∧ r.ρ.g = 5 ∧ 192 ≤ r.W ∧
    (r.low ≤ 0 ∧ r.high + r.W ≤ 2 ^ r.ρ.g * r.chain ∧ 2 ^ r.ρ.g * r.chain + (2 ^ r.ρ.g - 1) - r.low ≤ (2 ^ r.ρ.bits : ℕ) - 1) ∧
    (1500 * r.ρ.V < 1183 ^ 2 * r.ρ.bnd ^ 2 ∧ r.ρ.bnd ≤ 1386) ∧ 100 * r.printed ≤ r.lost + 50 ∧ r.lost < 100 * r.printed + 50 := by decide +kernel
theorem D₂_ge : 0.0038 ≤ Row.D₂ := by
  have := log_two_gt_d9
  have s : 2 ^ 57 * 1.414 ≤ √(2 ^ 31 * (1 + 2 ^ 28 + 2 ^ 56 + 2 ^ 84)) := le_sqrt_of_sq_le (by norm_num)
  exact le_trans (by norm_num) (mul_le_mul s (div_le_div_of_nonneg_right this.le (by positivity)) (by positivity) (sqrt_nonneg _))
theorem rowsFit : RowsFit := fun r h => by
  obtain ⟨t, -, f⟩ := line_of h
  obtain ⟨p1, g5, W, ranged, p2, p3⟩ := sized r h
  have R : Ranged r.ρ r.test := ranged
  have w : 0.98 ≤ 1 - r.ρ.ϱ ^ r.W := by
    have := pow_le_pow_of_le_one r.ρ.ϱ_pos.le r.ρ.ϱ_lt_one.le W
    rw [show 192 = 2 ^ r.ρ.g * 6 by rw [g5]; rfl, pow_mul, ϱ_half] at this
    linarith
  have rate {n m} (a : 0.0042 ≤ r.ρ.rate n m) : 0.004 ≤ rate r.ρ r.test n m :=
    (le_trans (by norm_num) (mul_le_mul w a (by norm_num) (by linarith))).trans_eq (rate_eq R).symm
  refine ⟨⟨⟨p1.1, p1.2.1, by show (2 : ℝ) ≤ r.α; exact_mod_cast p1.2.2.trans' (by norm_num)⟩, R, f.range, f.tails, ⟨pad_le.trans_lt ?_, ?_⟩, f.weights,
    rate f.rates.1, rate f.rates.2⟩, p3⟩
  · have v : (0 : ℝ) < r.ρ.V := by exact_mod_cast (by omega : 0 < r.ρ.V)
    have : (1500 : ℝ) * r.ρ.V < 1183 ^ 2 * r.ρ.bnd ^ 2 := by exact_mod_cast p2.1
    rw [Row.ζ, Row.B, div_pow, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have : (r.ρ.bnd : ℝ) ≤ 1386 := by exact_mod_cast p2.2
    rw [Row.B, div_lt_iff₀ (by positivity)]; linarith [D₂_ge]
end Glaze.Committees
