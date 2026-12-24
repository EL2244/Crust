import RimeCapped.Proof.Basics
import Common.Tools.Ring
/-! # The normal density, rounding to a grid, and indices of points -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Real Common MeasureTheory
open scoped ENNReal

/-! ## The density and the normaliser -/
theorem dens_nonneg (v x : ℝ) : 0 ≤ dens v x := by unfold dens; positivity
theorem dens_pos {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < dens v x := by unfold dens; positivity
theorem dens_neg (v x : ℝ) : dens v (-x) = dens v x := by simp [dens]
theorem dens_sub_comm (v x y : ℝ) : dens v (x - y) = dens v (y - x) := by rw [← dens_neg, neg_sub]
theorem dens_eq_rho {v : ℝ} (hv : 0 < v) (x : ℝ) : dens v x = Gauss.rho (√v) x / √(2 * π * v) := by
  rw [dens, Gauss.rho, sq_sqrt hv.le]
theorem summable_dens {v : ℝ} (hv : 0 < v) (u : ℝ) : Summable fun g : ℤ => dens v (g - u) := by
  simp only [dens_eq_rho hv]
  exact (Gauss.summable_rho (sqrt_pos.2 hv) u).div_const _
/-- The sum of the density over all integers. -/
def total (v u : ℝ) : ℝ := ∑' g : ℤ, dens v (g - u)
theorem total_pos {v : ℝ} (hv : 0 < v) (u : ℝ) : 0 < total v u :=
  (summable_dens hv u).tsum_pos (fun _ => dens_nonneg _ _) 0 (dens_pos hv _)
theorem gauss_sqrt {v : ℝ} (hv : 0 < v) (u : ℝ) (x : ℤ) : gauss (√v) u x = .ofReal (dens v (x - u) / total v u) := by
  have : √(2 * π * v) ≠ 0 := by positivity
  rw [Gauss.gauss_apply (sqrt_pos.2 hv).ne', total]
  simp only [dens_eq_rho hv]
  rw [tsum_div_const, div_div_div_cancel_right₀ this]; rfl
theorem lintegral_dens {v : ℝ} (hv : 0 < v) (u : ℝ) : ∫⁻ x, ENNReal.ofReal (dens v (u - x)) = 1 := by
  lift v to NNReal using hv.le
  rw [← ProbabilityTheory.lintegral_gaussianPDFReal_eq_one u (v := v) (by simpa [pos_iff_ne_zero] using hv)]
  refine lintegral_congr fun x => ?_
  rw [dens_sub_comm, dens, ProbabilityTheory.gaussianPDFReal, div_eq_inv_mul]
/-- Completing the square: two orders of drawing a pair of normal values. -/
theorem dens_mul_dens {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    dens (a + b) x * dens (a * b / (a + b)) (y - x * a / (a + b)) = dens a y * dens b (y - x) := by
  have : 0 < a + b := by positivity
  unfold dens
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 2 <;> (field_simp; try ring)
theorem normaliser_nonneg (d : ℕ) (v a : ℝ) : 0 ≤ normaliser d v a :=
  tsum_nonneg fun _ => by split_ifs; exacts [dens_nonneg _ _, le_rfl]
theorem ofReal_normaliser {v : ℝ} (hv : 0 < v) (d : ℕ) (a : ℝ) :
    ENNReal.ofReal (normaliser d v a) = ∑' g : ℤ, if OnGrid d g then .ofReal (dens v (g - a)) else 0 := by
  have z (g : ℤ) : 0 ≤ if OnGrid d g then dens v (g - a) else 0 := by split_ifs; exacts [dens_nonneg _ _, le_rfl]
  rw [normaliser, ENNReal.ofReal_tsum_of_nonneg z ((summable_dens hv a).of_nonneg_of_le z fun g => by
    split_ifs; exacts [le_rfl, dens_nonneg _ _])]
  exact tsum_congr fun g => by split_ifs <;> simp
theorem normaliser_pos {v : ℝ} (hv : 0 < v) (d : ℕ) (a : ℝ) : 0 < normaliser d v a := by
  rw [← ENNReal.ofReal_pos, ofReal_normaliser hv]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  rw [if_pos ⟨by simp, by simp [q]⟩]; exact ENNReal.ofReal_pos.2 (dens_pos hv _)
/-- A bound on the normaliser at the variance a b / (a + b) holds at the larger variance b. -/
theorem normaliser_le_of {a b N : ℝ} (ha : 0 < a) (hb : 0 < b) {d : ℕ} (h : ∀ u, normaliser d (a * b / (a + b)) u ≤ N) (u : ℝ) :
    normaliser d b u ≤ N := by
  have hN : 0 ≤ N := (normaliser_nonneg _ _ _).trans (h 0)
  have m (v : ℝ) : Measurable (dens v) := by unfold dens; fun_prop
  rw [← ENNReal.ofReal_le_ofReal_iff hN, ofReal_normaliser hb]
  calc _ = ∑' g : ℤ, ∫⁻ c, ENNReal.ofReal (dens (a + b) (u - c)) *
        if OnGrid d g then .ofReal (dens (a * b / (a + b)) (g - (c + (u - c) * a / (a + b)))) else 0 := by
        refine tsum_congr fun g => ?_
        split_ifs
        · rw [← one_mul (ENNReal.ofReal _), ← lintegral_dens ha g, ← lintegral_mul_const _ (by fun_prop)]
          refine lintegral_congr fun c => ?_
          rw [← ENNReal.ofReal_mul (dens_nonneg _ _), ← ENNReal.ofReal_mul (dens_nonneg _ _), ← sub_sub, dens_mul_dens ha hb,
            sub_sub_sub_cancel_right]
        · simp
    _ = ∫⁻ c, ENNReal.ofReal (dens (a + b) (u - c)) * .ofReal (normaliser d (a * b / (a + b)) (c + (u - c) * a / (a + b))) := by
        rw [← lintegral_tsum fun g => by split_ifs <;> fun_prop]
        exact lintegral_congr fun c => by rw [ENNReal.tsum_mul_left, ofReal_normaliser (by positivity)]
    _ ≤ ∫⁻ c, ENNReal.ofReal (dens (a + b) (u - c)) * .ofReal N := by gcongr; exact h _
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop), lintegral_dens (by positivity), one_mul]

/-! ## roundTo -/
section
variable {d : ℕ} {v N : ℝ} {a : Fq} {u : ℝ}
theorem tsum_roundTo (hv : 0 < v) (hN : 0 < N) :
    (∑' x : ℤ, if OnGrid d (a + x) then ENNReal.ofReal (dens v (x - u) / N) else 0) = .ofReal (normaliser d v (a.val + u) / N) := by
  rw [ENNReal.ofReal_div_of_pos hN, ofReal_normaliser hv, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    eq_comm, ← (Equiv.addLeft (a.val : ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addLeft, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_add_left_eq_sub]
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos hN, div_eq_mul_inv]
  · simp
theorem pos_of_normaliser_le (hv : 0 < v) (h : normaliser d v u ≤ N) : 0 < N := (normaliser_pos hv d u).trans_le h
variable (hv : 0 < v) (h : normaliser d v (a.val + u) ≤ N)
include hv h
theorem tsum_roundTo_le : (∑' x : ℤ, if OnGrid d (a + x) then ENNReal.ofReal (dens v (x - u) / N) else 0) ≤ 1 := by
  have := pos_of_normaliser_le hv h
  rw [tsum_roundTo hv this]; exact ENNReal.ofReal_le_one.2 ((div_le_one this).2 h)
theorem roundTo_some (x : ℤ) :
    roundTo d v N a u (some x) = if OnGrid d (a + x) then .ofReal (dens v (x - u) / N) else 0 := partly_some (tsum_roundTo_le hv h) x
theorem isSome_roundTo : (Option.isSome <$> roundTo d v N a u) true = .ofReal (normaliser d v (a.val + u) / N) :=
  (isSome_partly (tsum_roundTo_le hv h)).trans (tsum_roundTo hv (pos_of_normaliser_le hv h))
end

/-! ## Indices and points -/
namespace Row
variable {ρ : Row}
theorem dA_mul (h : (ρ.L : ℕ) ∣ 523776) : ρ.dA * ρ.L = 523776 := Nat.div_mul_cancel h
theorem dA_pos (h : (ρ.L : ℕ) ∣ 523776) : 0 < ρ.dA := Nat.pos_of_ne_zero fun z => by simpa [z] using dA_mul h
theorem dB_mul (h : (ρ.L * ρ.L' : ℕ) ∣ 523776) : ρ.dB * ρ.L' = ρ.dA := by
  refine Nat.div_mul_cancel ((Nat.dvd_div_iff_mul_dvd ((Dvd.intro _ rfl).trans h)).2 h)
theorem dB_pos (h : (ρ.L * ρ.L' : ℕ) ∣ 523776) : 0 < ρ.dB := Nat.pos_of_ne_zero fun z => by
  have := dB_mul h; have := dA_pos ((Dvd.intro _ rfl).trans h); simp_all
theorem card_index : Fintype.card ρ.Index = (16 * ρ.L) ^ 1536 := by simp [Index, ZMod.card]
theorem card_low : Fintype.card ρ.Low = ρ.L ^ 1536 := by simp [Low, ZMod.card]
theorem point_lt (h : (ρ.L : ℕ) ∣ 523776) (k : ρ.Index) (p : Place) : ρ.dA * (k p).val < q - 1 := by
  have := (k p).val_lt; have := dA_mul h; have := dA_pos h
  calc _ < ρ.dA * (16 * ρ.L) := by gcongr
    _ = _ := by rw [mul_left_comm, dA_mul h]; rfl
theorem val_point (h : (ρ.L : ℕ) ∣ 523776) (k : ρ.Index) (p : Place) : (point k p).val = ρ.dA * (k p).val :=
  ZMod.val_cast_of_lt ((point_lt h k p).trans_le (Nat.sub_le _ _))
theorem onGrid_point (h : (ρ.L : ℕ) ∣ 523776) (k : ρ.Index) (p : Place) : OnGrid ρ.dA (point k p) := by
  rw [OnGrid, val_point h]; exact ⟨Dvd.intro _ rfl, point_lt h k p⟩
theorem index_point (h : (ρ.L : ℕ) ∣ 523776) (k : ρ.Index) : index (point k) = k := funext fun p => by
  rw [index, val_point h, Nat.mul_div_cancel_left _ (dA_pos h), ZMod.natCast_zmod_val]
theorem point_injective (h : (ρ.L : ℕ) ∣ 523776) : Injective (point : ρ.Index → _) := LeftInverse.injective (index_point h)
theorem point_index (h : (ρ.L : ℕ) ∣ 523776) {g : Vec 6 Fq} (hg : ∀ p, OnGrid ρ.dA (g p)) : point (index g : ρ.Index) = g := funext fun p => by
  obtain ⟨⟨j, hj⟩, lt⟩ := hg p
  have : j < 16 * ρ.L := lt_of_mul_lt_mul_left (a := ρ.dA) (by rw [← hj, mul_left_comm, dA_mul h]; exact lt) (Nat.zero_le _)
  rw [point, index, hj, Nat.mul_div_cancel_left _ (dA_pos h), ZMod.val_cast_of_lt this, ← hj, ZMod.natCast_zmod_val]
/-- A vector is the point of k if and only if it lies on the grid and has the index k. -/
theorem eq_point_iff (h : (ρ.L : ℕ) ∣ 523776) {g : Vec 6 Fq} {k : ρ.Index} : g = point k ↔ (∀ p, OnGrid ρ.dA (g p)) ∧ index g = k :=
  ⟨fun e => e ▸ ⟨onGrid_point h k, index_point h k⟩, fun e => e.2 ▸ (point_index h e.1).symm⟩
theorem low_apply (k : ρ.Index) (p : Place) : low k p = ZMod.castHom (Dvd.intro_left 16 rfl) (ZMod ρ.L) (k p) := by
  rw [low, ZMod.castHom_apply, ZMod.cast_eq_val]
theorem low_add (k k' : ρ.Index) : low (k + k') = low k + low k' := funext fun p => by simp only [low_apply, Pi.add_apply, map_add]
theorem low_sub (k k' : ρ.Index) : low (k - k') = low k - low k' := funext fun p => by simp only [low_apply, Pi.sub_apply, map_sub]
theorem low_zero : low (0 : ρ.Index) = 0 := funext fun p => by simp [low]
theorem low_sum {ι : Type} (s : Finset ι) (k : ι → ρ.Index) : low (∑ l ∈ s, k l) = ∑ l ∈ s, low (k l) := funext fun p => by
  simp only [low_apply, Finset.sum_apply, map_sum]
theorem val_pad (x : ρ.Low) (x' : Top) (p : Place) : (pad x x' p).val = (x p).val + ρ.L * (x' p).val := by
  have := (x p).val_lt; have := (x' p).val_lt
  exact ZMod.val_cast_of_lt (by nlinarith)
theorem low_pad (x : ρ.Low) (x' : Top) : low (pad x x') = x := funext fun p => by rw [low, val_pad]; simp
/-- The top four bits of an index. -/
def top (k : ρ.Index) : Top := fun p => ((k p).val / ρ.L : ℕ)
theorem top_pad (x : ρ.Low) (x' : Top) : top (pad x x') = x' := funext fun p => by
  rw [top, val_pad, Nat.add_mul_div_left _ _ ρ.L.pos, Nat.div_eq_of_lt (x p).val_lt]; simp
theorem pad_low_top (k : ρ.Index) : pad (low k) (top k) = k := funext fun p => by
  have : (k p).val / ρ.L < 16 := Nat.div_lt_of_lt_mul ((k p).val_lt.trans_eq (mul_comm _ _))
  rw [pad, low, top, ZMod.val_natCast, ZMod.val_cast_of_lt this, Nat.mod_add_div, ZMod.natCast_zmod_val]
/-- An index is a pair of its value modulo L and its top four bits. -/
def padEquiv (ρ : Row) : ρ.Low × Top ≃ ρ.Index :=
  ⟨fun x => pad x.1 x.2, fun k => (low k, top k), fun x => by simp [low_pad, top_pad], pad_low_top⟩
theorem low_unif : low <$> unif ρ.Index = unif ρ.Low := by
  rw [← unif_map_equiv (padEquiv ρ), unif_prod]
  refine ext_mean fun g => ?_
  simp [padEquiv, low_pad]

/-! ## Places -/
theorem card_places {m : ℕ} (I : Places m) : #I.1 = 6 * m := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Place => p.divNat) (t := univ) fun _ _ => mem_univ _]
  simp [I.2]
theorem number_lt (I : Places ρ.m) {p : Place} (hp : p ∈ I.1) : number I p < 6 * ρ.m := by
  rw [← card_places I]; exact card_lt_card (filter_ssubset.2 ⟨p, hp, lt_irrefl p⟩)
theorem number_lt_number (I : Places ρ.m) {p p' : Place} (hp : p ∈ I.1) (h : p < p') : number I p < number I p' :=
  card_lt_card ⟨fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩, fun c => by simpa using c (mem_filter.2 ⟨hp, h⟩)⟩
theorem number_inj (I : Places ρ.m) {p p' : Place} (hp : p ∈ I.1) (hp' : p' ∈ I.1) (h : number I p = number I p') : p = p' := by
  rcases lt_trichotomy p p' with c | c | c
  exacts [absurd h (number_lt_number I hp c).ne, c, absurd h (number_lt_number I hp' c).ne']
theorem exists_number (I : Places ρ.m) (i : Fin (6 * ρ.m)) : ∃ p ∈ I.1, number I p = i := by
  have := surj_on_of_inj_on_of_card_le (s := I.1) (t := range (6 * ρ.m)) (fun p _ => number I p) (fun p hp => mem_range.2 (number_lt I hp))
    (fun p p' hp hp' => number_inj I hp hp') (by simp [card_places]) i (mem_range.2 i.2)
  obtain ⟨p, hp, e⟩ := this
  exact ⟨p, hp, e.symm⟩
theorem steps_number (I : Places ρ.m) (r : Vec 6 ℤ) {p : Place} (hp : p ∈ I.1) :
    steps I r ⟨number I p, number_lt I hp⟩ = (((r p + ρ.dB / 2) / ρ.dB : ℤ) : ZMod ρ.L'') := by
  refine sum_eq_single_of_mem p (by simp [hp]) fun p' hp' ne => absurd ?_ ne
  exact number_inj I (mem_filter.1 hp').1 hp (mem_filter.1 hp').2
theorem steps_congr (I : Places ρ.m) {r r' : Vec 6 ℤ} (h : ∀ p ∈ I.1, r p = r' p) : steps I r = steps I r' :=
  funext fun _ => sum_congr rfl fun p hp => by rw [h p (mem_filter.1 hp).1]
end Row
end RimeCapped
