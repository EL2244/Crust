import Ml87.Glaze.Common.KeyOnly.Proof.Fixed
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `JointTest.Proof.LoopLaw`, cut to what is used here, with no constant changed.
/-! # A loop that keeps a round, against the draw that it imitates -/
noncomputable section
namespace JointTest.Proof.Loop
open Common Common.KeyOnly Function Classical Finset
open scoped ENNReal

/-- The chance that a round is kept. -/
def kept {α : Type} (ρ : PMF (Option α)) : ℝ≥0∞ := mean ρ fun o => ind (o ≠ none)
theorem kept_add {α : Type} (ρ : PMF (Option α)) : ρ none + kept ρ = 1 := by
  rw [← mean_ind_eq]; exact mean_ind_add_not ρ (· = none)
theorem kept_eq {α : Type} (ρ : PMF (Option α)) : kept ρ = ∑' a, ρ (some a) := by
  rw [kept, mean, ← (Option.some_injective α).tsum_eq]
  · simp [ind]
  · rintro (_ | a) h
    · simp [ind] at h
    · exact ⟨a, rfl⟩
theorem geometric {P n : ℝ≥0∞} (e : n + P = 1) : ∀ L, P * ∑ i ∈ range L, n ^ i + n ^ L = 1
  | 0 => by simp
  | L + 1 => by
    have := geometric e L
    calc _ = n * (P * ∑ i ∈ range L, n ^ i + n ^ L) + P := by rw [geom_sum_succ]; ring
      _ = 1 := by rw [this, mul_one, e]

section First
variable {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V (Option α))
theorem first_some (a : α) :
    ∀ L, (∑ i ∈ range L, fixed g p none ^ i) * fixed g p (some a) ≤ fixed g (firstSome p L) (some a)
  | 0 => by simp
  | L + 1 => by
    rw [geom_sum_succ, add_mul, one_mul, mul_assoc, firstSome_succ, fixed_bind, PMF.bind_apply]
    refine le_trans ?_ (ENNReal.sum_le_tsum {none, some a})
    rw [sum_pair (by simp)]
    exact add_le_add (mul_le_mul_right (first_some a L) _) (by simp [fixed_pure])
/-- The loop gives each value all but `ρ(none) ^ L` of its mass given that a round is kept. -/
theorem first_ratio {t κ d : ℝ≥0∞} {a : α} {L : ℕ} (band : t * kept (fixed g p) ≤ κ * fixed g p (some a))
    (cap : d + fixed g p none ^ L ≤ 1) : t * d ≤ κ * fixed g (firstSome p L) (some a) := by
  have l : d ≤ kept (fixed g p) * ∑ i ∈ range L, fixed g p none ^ i :=
    ENNReal.le_of_add_le_add_right (ENNReal.pow_ne_top (PMF.apply_ne_top _ _)) (cap.trans (geometric (kept_add _) L).ge)
  calc t * d ≤ t * kept (fixed g p) * ∑ i ∈ range L, fixed g p none ^ i := by rw [mul_assoc]; exact mul_le_mul_right l _
    _ ≤ κ * fixed g p (some a) * ∑ i ∈ range L, fixed g p none ^ i := mul_le_mul_left band _
    _ ≤ _ := by rw [mul_assoc, mul_comm (fixed g p _)]; exact mul_le_mul_right (first_some g p a L) _
end First

section Round
variable {J W Y S : Type} (pJ : PMF J) (D : PMF S) (im : S → W) (ins : PMF W) (In : W → Prop) (ν : PMF Y) (N : J → PMF Y)
  (pk : W → Y → Option J) (sd : J → Y → Prop)
/-- One round: a place, a response with its image, and values that hold a given part at the place. -/
def turn : PMF (Option (W × Y × S)) := pJ.bind fun j => D.bind fun s => (N j).map fun y =>
  if In (im s) ∧ pk (im s) y = some j then some (im s, y, s) else none
/-- The picked place holds the given part. -/
def Hit (r : W × Y) : Prop := ∃ j, pk r.1 r.2 = some j ∧ sd j r.2
/-- An image and values given a hit, and then a response given the image. -/
def aim : PMF (W × Y × S) := (given (ins.bind fun w => ν.map (w, ·)) (Hit pk sd)).bind fun r =>
  (given D (im · = r.1)).map fun s => (r.1, r.2, s)
variable {pJ D im ins In ν N pk sd} {a b c c' : ℝ≥0∞}
theorem turn_some (hJ : ∀ j, pJ j = a) (hN : ∀ j y, N j y = if sd j y then b else 0) (w : W) (y : Y) (s : S) :
    turn pJ D im In N pk (some (w, y, s)) = if im s = w ∧ In w ∧ Hit pk sd (w, y) then a * (D s * b) else 0 := by
  have one (j : J) : (D.bind fun s => (N j).map fun y => if In (im s) ∧ pk (im s) y = some j then some (im s, y, s) else none)
      (some (w, y, s)) = if im s = w ∧ In w ∧ pk w y = some j ∧ sd j y then D s * b else 0 := by
    rw [PMF.bind_apply, tsum_eq_single s, PMF.map_apply, tsum_eq_single y, hN]
    · by_cases e : im s = w
      · subst e; by_cases In (im s) <;> by_cases pk (im s) y = some j <;> by_cases sd j y <;> simp [*]
      · rw [if_neg, if_neg fun h => e h.1, mul_zero]
        split_ifs <;> simp [Ne.symm e]
    · intro y' hy; rw [if_neg]; split_ifs <;> simp [hy.symm]
    · intro s' hs
      rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
      intro y'; rw [if_neg]; split_ifs <;> simp [hs.symm]
  rw [turn, PMF.bind_apply]
  simp only [one, hJ]
  split_ifs with h
  · obtain ⟨e, i, j, hj, hs⟩ := h
    rw [tsum_eq_single j, if_pos ⟨e, i, hj, hs⟩]
    intro j' hj'
    rw [if_neg, mul_zero]
    exact fun h => hj' (Option.some_injective _ (h.2.2.1.symm.trans hj))
  · exact ENNReal.tsum_eq_zero.2 fun j => by rw [if_neg fun x => h ⟨x.1, x.2.1, j, x.2.2⟩, mul_zero]
theorem pair_apply (w : W) (y : Y) : (ins.bind fun w => ν.map (w, ·)) (w, y) = ins w * ν y := by
  rw [PMF.bind_apply, tsum_eq_single w, PMF.map_apply, tsum_eq_single y, if_pos rfl]
  · intro y' hy; simp [hy.symm]
  · intro w' hw; simp [PMF.map_apply, hw.symm]
theorem map_event (w : W) : D.toOuterMeasure {s | im s = w} = D.map im w := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
theorem aim_apply (w : W) (y : Y) (s : S) : aim D im ins ν pk sd (w, y, s) =
    given (ins.bind fun w => ν.map (w, ·)) (Hit pk sd) (w, y) * given D (im · = w) s := by
  rw [aim, PMF.bind_apply, tsum_eq_single (w, y), PMF.map_apply, tsum_eq_single s, if_pos rfl]
  · intro s' hs; simp [hs.symm]
  · rintro ⟨w', y'⟩ hr
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    intro s'; rw [if_neg]; rintro ⟨⟩; exact hr rfl
/-- A kept round is within the width of the band of images of the target. -/
theorem turn_band (hJ : ∀ j, pJ j = a) (hN : ∀ j y, N j y = if sd j y then b else 0) (hi : ∀ w, ins w = if In w then c else 0)
    (hν : ∀ y, ν y = c') (hit : ∃ w y, In w ∧ Hit pk sd (w, y)) {lo up κ : ℝ≥0∞} (band : ∀ w, lo ≤ D.map im w ∧ D.map im w ≤ up)
    (l0 : lo ≠ 0) (width : up ≤ κ * lo) (x : W × Y × S) :
    aim D im ins ν pk sd x * kept (turn pJ D im In N pk) ≤ κ * turn pJ D im In N pk (some x) := by
  have c0 : c ≠ 0 := by
    obtain ⟨w, hw⟩ := ins.support_nonempty
    rintro rfl; exact hw (by simp [hi])
  have c0' : c' ≠ 0 := by
    obtain ⟨y, hy⟩ := ν.support_nonempty
    rintro rfl; exact hy (hν y)
  obtain ⟨w₀, y₀, i₀, h₀⟩ := hit
  have ct : c ≠ ⊤ := by have := ins.apply_ne_top w₀; rwa [hi, if_pos i₀] at this
  have ct' : c' ≠ ⊤ := hν y₀ ▸ ν.apply_ne_top y₀
  set π := (ins.bind fun w => ν.map (w, ·)).toOuterMeasure {r | Hit pk sd r} with hπ
  have π0 : π ≠ 0 := event_ne_zero_iff.2 ⟨(w₀, y₀), h₀, by simp [PMF.mem_support_iff, pair_apply, hi, hν, i₀, c0, c0']⟩
  have πt : π ≠ ⊤ := event_ne_top _ _
  have e (x : W × Y × S) : turn pJ D im In N pk (some x) =
      aim D im ins ν pk sd x * (a * b * π * c⁻¹ * c'⁻¹ * D.map im x.1) := by
    obtain ⟨w, y, s⟩ := x
    have I0 : D.map im w ≠ 0 := fun z => l0 (nonpos_iff_eq_zero.1 (z ▸ (band w).1))
    rw [turn_some hJ hN, aim_apply, given_apply π0, given_apply (by rwa [map_event]), map_event, pair_apply, hi, hν, ← hπ]
    by_cases h1 : im s = w <;> by_cases h2 : In w <;> by_cases h3 : Hit pk sd (w, y) <;> simp only [h1, h2, h3] <;>
      try simp [-PMF.map_apply]
    calc a * (D s * b) = a * (D s * b) * (c * c⁻¹) * (c' * c'⁻¹) * (π⁻¹ * π) * ((D.map im w)⁻¹ * D.map im w) := by
          rw [ENNReal.mul_inv_cancel c0 ct, ENNReal.mul_inv_cancel c0' ct', ENNReal.inv_mul_cancel π0 πt,
            ENNReal.inv_mul_cancel I0 (PMF.apply_ne_top _ _)]; simp
      _ = _ := by ring
  set k := a * b * π * c⁻¹ * c'⁻¹
  have P : kept (turn pJ D im In N pk) ≤ k * up := by
    rw [kept_eq, ← one_mul (k * up), ← (aim D im ins ν pk sd).tsum_coe, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun x => by rw [e]; gcongr; exact (band _).2
  calc _ ≤ aim D im ins ν pk sd x * (k * (κ * lo)) := by gcongr; exact P.trans (by gcongr)
    _ = κ * (aim D im ins ν pk sd x * (k * lo)) := by ring
    _ ≤ _ := by rw [e]; gcongr; exact (band _).1
/-- A round is kept at least when the first place is drawn and the image forces it. -/
theorem turn_kept (j₀ : J) (low : W → Prop) (first : ∀ w, ∀ y ∈ (N j₀).support, low w → pk w y = some j₀)
    (hi : ∀ w, ins w = if In w then c else 0) {lo : ℝ≥0∞} (band : ∀ w, lo ≤ D.map im w) :
    pJ j₀ * (lo * mean ins fun w => ind (low w)) ≤ c * kept (turn pJ D im In N pk) := by
  have l : lo * mean ins (fun w => ind (low w)) ≤ c * mean (D.map im) fun w => ind (In w ∧ low w) := by
    rw [mean, mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [hi]
    split_ifs with i
    · rw [ind_and, ind_pos i, one_mul, mul_left_comm]; gcongr; exact band w
    · simp
  refine (mul_le_mul_right l _).trans ?_
  rw [mul_left_comm, kept, turn, mean_bind]
  refine mul_le_mul_right (le_trans (mul_le_mul_right ?_ _) (le_of_eq_of_le (by rfl) (ENNReal.le_tsum j₀))) _
  simp only [mean_map, mean_bind]
  refine mean_mono _ fun s _ => ?_
  exact le_mean _ fun y hy => ind_mono fun h => by rw [if_pos ⟨h.1, first _ y hy h.2⟩]; simp
end Round
end JointTest.Proof.Loop
