import Refine.MoulinUnaided.Proof.Engine.Bridge
/-! # The lift of a list as products of parts in the base subring -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Link
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)

/-- The factors w_0 - sum of w_k Y^(128 - k) of the parts of elements of degree 128 w, for the weights W. -/
def turn (w : ℕ) (W : ℕ → ℤ) (r : ℕ) : ℤ :=
  let e := r / (128 * w); let u := r % (128 * w) / w; let t := r % (128 * w) % w
  if u = 0 then W (w * (128 * e) + t) else -W (w * (128 * e + (128 - u)) + t)
/-- The same for four links in turn, each on L places. -/
def turns (w L : ℕ) (W : ℕ → ℕ → ℤ) (j : ℕ) : ℤ := turn w (W (j / L)) (j % L)
variable {w L e u t c : ℕ}
theorem part_lt (hu : u < 128) (ht : t < w) : w * u + t < 128 * w := by nlinarith
theorem turn_at (W : ℕ → ℤ) (hu : u < 128) (ht : t < w) : turn w W (128 * w * e + (w * u + t)) =
    if u = 0 then W (w * (128 * e) + t) else -W (w * (128 * e + (128 - u)) + t) := by
  simp only [turn, (at_row (part_lt hu ht)).1, (at_row (part_lt hu ht)).2, (at_row ht).1, (at_row ht).2]
theorem place_lt {n : ℕ} (he : e < n) (hu : u < 128) (ht : t < w) : 128 * w * e + (w * u + t) < 128 * w * n := by
  have := part_lt hu ht
  have := Nat.mul_le_mul_left (128 * w) (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ] at this; omega
theorem turns_at {r : ℕ} (W : ℕ → ℕ → ℤ) (hr : r < L) : turns w L W (L * c + r) = turn w (W c) r := by
  rw [turns, (at_row hr).1, (at_row hr).2]
theorem turns_modEq {m : ℤ} {W W' : ℕ → ℕ → ℤ} (h : ∀ c t, W c t ≡ W' c t [ZMOD m]) (j) : turns w L W j ≡ turns w L W' j [ZMOD m] := by
  simp only [turns, turn]
  split_ifs
  exacts [h _ _, (h _ _).neg]
theorem turns_le {b : ℤ} {W : ℕ → ℕ → ℤ} (h : ∀ c t, |W c t| ≤ b) (j) : |turns w L W j| ≤ b := by
  simp only [turns, turn]
  split_ifs
  exacts [h _ _, (abs_neg _).trans_le (h _ _)]
theorem inner_modEq {m : ℤ} {M M' v v' : ℕ → ℤ} (hM : ∀ j, M j ≡ M' j [ZMOD m]) (hv : ∀ j, v j ≡ v' j [ZMOD m]) (i) :
    innerParts w L M v i ≡ innerParts w L M' v' i [ZMOD m] :=
  Int.ModEq.sum fun _ _ => Int.ModEq.sum fun _ _ => nega_modEq (fun _ _ => hM _) (fun _ _ => hv _) (Nat.mod_lt _ (by norm_num))
theorem inner_le {n : ℕ} (hw : 0 < w) {a b : ℤ} {M v : ℕ → ℤ} (hM : ∀ j, |M j| ≤ a) (hv : ∀ j, |v j| ≤ b) (i) :
    |innerParts w (128 * w * n) M v i| ≤ (128 * w * n : ℕ) * (a * b) := by
  rw [innerParts, Nat.mul_div_cancel_left _ (by omega)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (w * (128 * (a * b))) fun _ _ => ?_).trans_eq (by simp; ring))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (128 * (a * b)) fun _ _ => ?_).trans_eq (by simp))
  exact nega_abs_le (d := 128) (fun _ _ => hM _) (fun _ _ => hv _) (Nat.mod_lt _ (by norm_num))
theorem sum_multiples {d : ℕ} (hd : 0 < d) (g : ℕ → ℤ) (h : ∀ j, ¬ d ∣ j → g j = 0) :
    ∑ j ∈ range (d * w), g j = ∑ t ∈ range w, g (d * t) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, sum_eq_single_of_mem 0 (mem_range.2 hd)]
    · rfl
    · refine fun j hj ne => h _ fun z => ne (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_right d w)).1 z) (mem_range.1 hj))
theorem h128 : 128 ∣ 16384 := by norm_num
theorem in_lift (φ y) : In 128 (Moulin.Engine.lift φ y) := In_sum h128 _ _ fun _ _ => (In_poly h128 _).mul h128 (In_strand h128 _ _)
/-- The coefficients of one lift, for an element of stride d, where d w = 128. -/
theorem co_lift {d : ℕ} (hw : d * w = 128) (φ : ℕ → ℤ) {y : O} (hy : In d y) {κ : ℕ} (hκ : κ < 128) :
    co (Moulin.Engine.lift (fun t => φ (t / d)) y) (128 * κ) = ∑ t ∈ range w,
      nega 128 (fun u => if u = 0 then φ t else -φ (w * (128 - u) + t)) (fun u => co y (d * (w * u + t))) κ := by
  have d0 : 0 < d := Nat.pos_of_mul_pos_right (hw ▸ (by norm_num : 0 < 128))
  have dd : d ∣ 128 := ⟨w, hw.symm⟩
  have one (j) : co (poly 128 (fun k => if k = 0 then φ (j / d) else -φ ((128 * (128 - k) + j) / d)) * strand 128 j y) (128 * κ) =
      nega 128 (fun k => if k = 0 then φ (j / d) else -φ ((128 * (128 - k) + j) / d)) (fun u => co y (128 * u + j)) κ := by
    rw [co_mul (d := 128) (.inr (.inr rfl)) (In_poly h128 _) (In_strand h128 _ _) hκ]
    refine nega_congr (d := 128) (fun i hi => ?_) (fun i hi => ?_) hκ
    · rw [co_poly, Nat.mul_div_cancel_left _ (by norm_num), if_pos ⟨dvd_mul_right _ _, hi⟩]
    · rw [co_strand h128, if_pos ⟨dvd_mul_right _ _, by omega⟩]
  rw [Moulin.Engine.lift, co_sum, sum_congr rfl fun j _ => one j, show range 128 = range (d * w) by rw [hw], sum_multiples d0]
  · refine sum_congr rfl fun t _ => nega_congr (fun k _ => ?_) (fun k _ => ?_) hκ
    · rw [Nat.mul_div_cancel_left _ d0, show 128 * (128 - k) + d * t = d * (w * (128 - k) + t) by rw [mul_add, ← mul_assoc, hw],
        Nat.mul_div_cancel_left _ d0]
    · rw [mul_add, ← mul_assoc, hw]
  · intro j hj
    have z (u) : co y (128 * u + j) = 0 :=
      (In_iff (dd.trans h128)).1 hy _ fun z => hj ((Nat.dvd_add_right (dd.mul_right u)).1 z)
    simp [nega, z]
/-- The sums that the code adds are the coefficients of the lifts. -/
theorem inner_lift {d n : ℕ} (hw : d * w = 128) (φ : ℕ → ℕ → ℤ) {v : ℕ → O} (hv : ∀ e < n, In d (v e)) {κ : ℕ} (hκ : κ < 128) :
    innerParts w (128 * w * n) (turns w (128 * w * n) φ) (coefs d v) (128 * c + κ) =
      co (∑ e ∈ range n, Moulin.Engine.lift (fun t => φ c (16384 / d * e + t / d)) (v e)) (128 * κ) := by
  have w0 : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ (by norm_num : 0 < 128))
  have D : 16384 / d = 128 * w := Nat.div_eq_of_eq_mul_right (Nat.pos_of_mul_pos_right (hw ▸ (by norm_num : 0 < 128)))
    (by rw [mul_left_comm, hw]; norm_num)
  rw [innerParts, Nat.mul_div_cancel_left _ (by omega), co_sum, (at_row hκ).1, (at_row hκ).2]
  refine sum_congr rfl fun e he => ?_
  rw [co_lift hw (fun t => φ c (16384 / d * e + t)) (hv e (mem_range.1 he)) hκ]
  refine sum_congr rfl fun t ht => nega_congr (fun u hu => ?_) (fun u hu => ?_) hκ
  · have ht := mem_range.1 ht
    rw [add_assoc, add_assoc, turns_at _ (place_lt (mem_range.1 he) hu ht), turn_at _ hu ht, D]
    split_ifs
    · congr 1; ring
    · congr 2; ring
  · have := part_lt hu (mem_range.1 ht)
    rw [coefs, D, add_assoc, (at_row this).1, (at_row this).2]
end Refine.MoulinUnaided.Engine.Link
