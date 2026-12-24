import Refine.MoulinCore.Proof.Shamir.Fit
import Refine.MoulinCore.Proof.Shamir.Mix
import Refine.MoulinCore.Proof.Shamir.Product
/-! # What a test of fit opens, and where it fails -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Finset Polynomial
variable {K : Type} [Field K]

theorem mixApart_rows (length all : ℕ) : MixApart length all all 1 := by
  intro g r g' r' _ hr _ hr' e
  simp only [one_mul] at e
  rcases lt_trichotomy g g' with h | h | h
  · have := Nat.mul_le_mul_left all (show g + 1 ≤ g' by omega); rw [Nat.mul_succ] at this; omega
  · subst h; omega
  · have := Nat.mul_le_mul_left all (show g' + 1 ≤ g by omega); rw [Nat.mul_succ] at this; omega

theorem row_place_lt {length all g r : ℕ} (hg : g < length) (hr : r < all) : all * g + 1 * r < length * all := by
  have := Nat.mul_le_mul_left all (show g + 1 ≤ length by omega)
  rw [Nat.mul_succ] at this; rw [mul_comm length]; omega

theorem colL_take (rows : List K) {length n t g : ℕ} (hr : rows.length = length * n) (ht : t ≤ n) (hg : g < length) :
    colL (rows.take (length * t)) length g = (colL rows length g).take t := by
  have hpos : 0 < length := by omega
  have hlt : length * t ≤ rows.length := by rw [hr]; exact Nat.mul_le_mul_left _ ht
  apply List.ext_getElem
  · simp [colL_length, List.length_take, hr, Nat.mul_div_cancel_left _ hpos]
  · intro i h1 h2
    have hi : i < t := by simp [colL_length, Nat.min_eq_left hlt, Nat.mul_div_cancel_left _ hpos] at h1; exact h1
    have hin : length * i + g < length * t := by
      have := Nat.mul_le_mul_left length (show i + 1 ≤ t by omega); rw [Nat.mul_succ] at this; omega
    rw [List.getElem_take, ← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 (by simpa using h2.trans_le (by simp))]
    rw [colL_getD _ _ _ _ (by simp [Nat.min_eq_left hlt, Nat.mul_div_cancel_left _ hpos]; exact hi),
      colL_getD _ _ _ _ (by rw [hr, Nat.mul_div_cancel_left _ hpos]; omega)]
    simp [List.getD_eq_getElem?_getD, hin]

variable [DecidableEq K]

theorem read_eq (F : FitL K) (rows : List K) {length base : ℕ} (hl : rows.length / F.parties = length)
    (hb : F.parties + F.opens - F.weights.length = base) :
    F.read rows =
      ((List.range length).flatMap fun g => (List.range F.opens).map fun r =>
          (mixL (rows.take (length * base)) length F.weights (List.replicate (length * F.weights.length) 0)
            F.weights.length 1).getD (F.weights.length * g + r) 0,
        (List.range length).find? fun g => (List.range F.weights.length).any fun r =>
          decide (F.opens ≤ r ∧ (mixL (rows.take (length * base)) length F.weights
            (List.replicate (length * F.weights.length) 0) F.weights.length 1).getD (F.weights.length * g + r) 0 ≠
              rows.getD (length * (base + r - F.opens) + g) 0)) := by
  subst hl hb; rfl

structure FitShape (F : FitL K) (ps : List K) (f : ℕ) : Prop where
  parties : F.parties = ps.length
  le : f + 1 ≤ ps.length
  count : F.weights.length = F.opens + (ps.length - (f + 1))
  later : ∀ r < F.weights.length, F.opens ≤ r →
    F.weights.getD r [] = lagrL (ps.take (f + 1)) (ps.getD (f + 1 + (r - F.opens)) 0)

theorem read_mixed {F : FitL K} {ps : List K} {f : ℕ} (hF : FitShape F ps f) {rows : List K} {length : ℕ}
    (hr : rows.length = length * ps.length) {g r : ℕ} (hg : g < length) (hrw : r < F.weights.length) :
    (mixL (rows.take (length * (f + 1))) length F.weights (List.replicate (length * F.weights.length) 0)
      F.weights.length 1).getD (F.weights.length * g + r) 0 =
        weighL (F.weights.getD r []) ((colL rows length g).take (f + 1)) := by
  have h := mixL_getD_at (rows.take (length * (f + 1))) length F.weights
    (List.replicate (length * F.weights.length) 0) F.weights.length 1 (mixApart_rows _ _) hg hrw
    (by simpa using row_place_lt hg hrw)
  rw [one_mul] at h
  rw [h, colL_take rows hr hF.le hg]

theorem read_shape {F : FitL K} {ps : List K} {f : ℕ} (hF : FitShape F ps f) {rows : List K} {length : ℕ}
    (hr : rows.length = length * ps.length) :
    rows.length / F.parties = length ∧ F.parties + F.opens - F.weights.length = f + 1 :=
  ⟨by have := hF.le; rw [hF.parties, hr, Nat.mul_div_cancel _ (by omega)],
   by have := hF.le; rw [hF.parties, hF.count]; omega⟩

theorem read_fst {F : FitL K} {ps : List K} {f : ℕ} (hF : FitShape F ps f) {rows : List K} {length : ℕ}
    (hr : rows.length = length * ps.length) :
    (F.read rows).1 = (List.range length).flatMap fun g =>
      (List.range F.opens).map fun r => weighL (F.weights.getD r []) ((colL rows length g).take (f + 1)) := by
  rw [read_eq F rows (read_shape hF hr).1 (read_shape hF hr).2]
  refine List.flatMap_congr fun g hg => List.map_congr_left fun r hr' => ?_
  simp only [List.mem_range] at hg hr'
  exact read_mixed hF hr hg (by rw [hF.count]; omega)

theorem read_test {F : FitL K} {ps : List K} {f : ℕ} (hF : FitShape F ps f) (hps : ps.Nodup) {rows : List K}
    {length : ℕ} (hr : rows.length = length * ps.length) {g : ℕ} (hg : g < length) :
    ((List.range F.weights.length).any fun r => decide (F.opens ≤ r ∧
      (mixL (rows.take (length * (f + 1))) length F.weights (List.replicate (length * F.weights.length) 0)
        F.weights.length 1).getD (F.weights.length * g + r) 0 ≠ rows.getD (length * (f + 1 + r - F.opens) + g) 0)) =
      true ↔ ¬ FitsL ps (colL rows length g) f := by
  have hpos : 0 < length := by omega
  have hn : rows.length / length = ps.length := by rw [hr, Nat.mul_div_cancel_left _ hpos]
  have hcl : (colL rows length g).length = ps.length := by rw [colL_length, hn]
  rw [fitsL_iff hps hF.le (by rw [hcl]; exact hF.le)]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  push Not
  constructor
  · rintro ⟨r, hrw, hor, hne⟩
    have hc := hF.count
    refine ⟨f + 1 + (r - F.opens), by omega, by omega, ?_⟩
    rw [read_mixed hF hr hg hrw, hF.later r hrw hor, show f + 1 + r - F.opens = f + 1 + (r - F.opens) by omega,
      ← colL_getD rows length g _ (by rw [hn]; omega)] at hne
    exact hne
  · rintro ⟨k, hk1, hk2, hne⟩
    have hc := hF.count
    have hrw : F.opens + (k - (f + 1)) < F.weights.length := by omega
    refine ⟨F.opens + (k - (f + 1)), hrw, by omega, ?_⟩
    rw [read_mixed hF hr hg hrw, hF.later _ hrw (by omega), show f + 1 + (F.opens + (k - (f + 1)) - F.opens) = k by omega,
      show f + 1 + (F.opens + (k - (f + 1))) - F.opens = k by omega, ← colL_getD rows length g k (by rw [hn]; exact hk2)]
    exact hne

/-- read names no column just when all columns fit. -/
theorem read_none {F : FitL K} {ps : List K} {f : ℕ} (hF : FitShape F ps f) (hps : ps.Nodup) {rows : List K}
    {length : ℕ} (hr : rows.length = length * ps.length) :
    (F.read rows).2 = none ↔ ∀ g < length, FitsL ps (colL rows length g) f := by
  rw [read_eq F rows (read_shape hF hr).1 (read_shape hF hr).2]
  simp only [List.find?_eq_none, List.mem_range]
  exact forall_congr' fun g => imp_congr_right fun hg => by rw [read_test hF hps hr hg, not_not]

/-- Else it names the first column that does not fit. -/
theorem read_some {F : FitL K} {ps : List K} {f : ℕ} (hF : FitShape F ps f) (hps : ps.Nodup) {rows : List K}
    {length : ℕ} (hr : rows.length = length * ps.length) (g : ℕ) :
    (F.read rows).2 = some g ↔
      g < length ∧ ¬ FitsL ps (colL rows length g) f ∧ ∀ g' < g, FitsL ps (colL rows length g') f := by
  rw [read_eq F rows (read_shape hF hr).1 (read_shape hF hr).2]
  simp only [List.find?_range_eq_some, List.mem_range]
  constructor
  · rintro ⟨hp, hg, hlt⟩
    refine ⟨hg, (read_test hF hps hr hg).1 hp, fun g' hg' => ?_⟩
    have e := read_test hF hps hr (g := g') (by omega)
    have h := hlt g' hg'
    by_contra hn
    rw [e.2 hn] at h
    exact absurd h (by decide)
  · rintro ⟨hg, hn, hlt⟩
    refine ⟨(read_test hF hps hr hg).2 hn, hg, fun g' hg' => ?_⟩
    have e := read_test hF hps hr (g := g') (by omega)
    have : ¬ _ := fun h => e.1 h (hlt g' hg')
    simpa using this

omit [DecidableEq K] in
theorem numL_length (parties : List ℕ) : (numL parties : List K).length = parties.length := by simp [numL]

omit [DecidableEq K] in
theorem numL_take (parties : List ℕ) (t : ℕ) : (numL (parties.take t) : List K) = (numL parties).take t := by
  simp [numL, List.map_take]

theorem fitShape_new (parties : List ℕ) (f : ℕ) (ws : List (List K)) (hf : f + 1 ≤ parties.length) :
    FitShape (FitL.new parties f ws) (numL parties) f where
  parties := by simp [FitL.new, numL_length]
  le := by rw [numL_length]; exact hf
  count := by simp [FitL.new, numL_length]
  later := by
    intro r hr hor
    simp only [FitL.new, List.length_append, List.length_map, List.length_drop, numL_length] at hr hor ⊢
    rw [List.getD_append_right _ _ _ _ hor]
    have hi : f + 1 + (r - ws.length) < (numL parties : List K).length := by rw [numL_length]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem hi]

theorem read_atZero_fst (parties : List ℕ) (f : ℕ) (hf : f + 1 ≤ parties.length) {rows : List K} {length : ℕ}
    (hr : rows.length = length * parties.length) :
    ((FitL.atZero parties f : FitL K).read rows).1 =
      (List.range length).map fun g => weighL (lagrL ((numL parties).take (f + 1)) 0) ((colL rows length g).take (f + 1)) := by
  rw [FitL.atZero, read_fst (fitShape_new parties f _ hf) (by rw [numL_length]; exact hr)]
  simp [FitL.new, numL_take]
  rw [List.map_eq_flatMap]

theorem read_coefficients_fst (parties : List ℕ) (f : ℕ) (hf : f + 1 ≤ parties.length) {rows : List K} {length : ℕ}
    (hr : rows.length = length * parties.length) :
    ((FitL.coefficients parties f : FitL K).read rows).1 = (List.range length).flatMap fun g =>
      (List.range (f + 1)).map fun r =>
        weighL ((coefL ((numL parties : List K).take (f + 1)) f).getD r []) ((colL rows length g).take (f + 1)) := by
  rw [FitL.coefficients, read_fst (fitShape_new parties f _ hf) (by rw [numL_length]; exact hr)]
  simp only [FitL.new, numL_take, coefL_length]
  refine List.flatMap_congr fun g _ => List.map_congr_left fun r hr => ?_
  simp only [List.mem_range] at hr
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show r < (coefL ((numL parties : List K).take (f + 1)) f).length by rw [coefL_length]; exact hr)]

theorem open_eq (F : FitL K) (rows : List K) :
    F.open rows = if (F.read rows).2 = none then some (F.read rows).1 else none := rfl

theorem weighL_zero_of_curve {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) (hv : f + 1 ≤ vs.length)
    {c : ℕ → K} (hc : ∀ j < f + 1, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c m) :
    weighL (lagrL (ps.take (f + 1)) 0) (vs.take (f + 1)) = c 0 := by
  rw [weighL_of_curve hps hf hv hc, Finset.sum_range_succ']
  simp

theorem coefL_row {ps : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) {r : ℕ} (hr : r ≤ f) :
    (coefL (ps.take (f + 1)) f).getD r [] = (List.finRange (f + 1)).map fun i =>
      (Lagrange.basis univ (fun i : Fin (f + 1) => ps.getD i 0) i).coeff r := by
  have hinj := getD_injective hps hf
  rw [take_eq_finRange ps hf]
  apply List.ext_getElem
  · rw [coefL_get_length _ _ _ hr]; simp
  · intro k h1 h2
    have hk : k < f + 1 := by simpa using h2
    rw [← List.getD_eq_getElem _ 0 h1, coefL_getD (List.finRange (f + 1)) (List.nodup_finRange _) _ hinj.injOn
      (by simp) hr (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_finRange]
    congr 3
    ext j; simp

theorem weighL_coefL {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) (hv : f + 1 ≤ vs.length)
    {r : ℕ} (hr : r ≤ f) : weighL ((coefL (ps.take (f + 1)) f).getD r []) (vs.take (f + 1)) =
      (Lagrange.interpolate univ (fun i : Fin (f + 1) => ps.getD i 0) fun i => vs.getD i 0).coeff r := by
  rw [coefL_row hps hf hr, take_eq_finRange vs hv, weighL_map, ← Fin.sum_univ_def, Lagrange.interpolate_apply,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, mul_comm]

theorem weighL_coefL_of_curve {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length)
    (hv : f + 1 ≤ vs.length) {c : ℕ → K} (hc : ∀ j < f + 1, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c m)
    {r : ℕ} (hr : r ≤ f) : weighL ((coefL (ps.take (f + 1)) f).getD r []) (vs.take (f + 1)) = c r := by
  rw [weighL_coefL hps hf hv hr, ← curveP_eq_interpolate hps hf hc, curveP_coeff, if_pos (by omega)]

end Refine.Moulin
