import MoulinTables.Proof.Two.Scatter
import Common.Tools.RingConj

/-! # The known error in two rounds -/
noncomputable section
namespace MoulinTables.Two
open Common Common.Negacyclic Finset Real Classical Scatter
open MoulinCores (Chal sideSquares)
variable {c : Chal} {r : Row} {m : ℕ}

theorem side_eq (a : Fin 256 → ℤ) : sideSquares a = ∑ i ∈ univ.erase (0 : Fin 128), a (i.castLE (by norm_num)) ^ 2 := by
  symm
  refine sum_bij (fun (i : Fin 128) _ => i.castLE (by norm_num)) (fun i hi => ?_) (fun _ _ _ _ e => Fin.castLE_injective _ e)
    (fun k hk => ?_) fun _ _ => rfl
  · have : i.val ≠ 0 := fun e => ne_of_mem_erase hi (Fin.ext e)
    simp only [mem_filter, mem_univ, true_and, Fin.val_castLE]; omega
  · simp only [mem_filter, mem_univ, true_and] at hk
    exact ⟨⟨k, by omega⟩, mem_erase.2 ⟨fun e => by have := congrArg Fin.val e; simp at this; omega, mem_univ _⟩, rfl⟩
theorem squares_le (hc : Fit c) : ∑ i, c i * c i ≤ 49 :=
  (sum_le_sum fun i _ => by have := abs_le.1 (hc.2.1 i); rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (c i), hc.2.1 i]).trans hc.2.2
theorem weight_zero (hc : Fit c) : 0 ≤ weight c 0 ∧ weight c 0 ≤ 49 := by
  have e : weight c 0 = ∑ i, c i * c i := by rw [dot_eq, weight, if_pos rfl, one_mul]; rfl
  exact ⟨e ▸ sum_nonneg fun i _ => mul_self_nonneg _, e ▸ squares_le hc⟩
theorem weight_side (hc : Fit c) : ∑ i ∈ univ.erase (0 : Fin 128), weight c i ^ 2 ≤ 5000 := by
  have h : sideSquares (mul c (conj c)) ≤ 1250 := hc.1
  rw [side_eq] at h
  rw [sum_congr rfl (g := fun i : Fin 128 => 4 * mul c (conj c) (i.castLE (by norm_num)) ^ 2) fun i hi => by
    rw [weight, if_neg (ne_of_mem_erase hi)]; ring, ← mul_sum]
  omega
/-- The squares of the weights sum to at most 7,450. -/
theorem weights_sq (hc : Fit c) : ∑ i, (c i : ℝ) ^ 2 + ∑ i, (weight c i : ℝ) ^ 2 ≤ 7450 := by
  have a := squares_le hc; have b := weight_zero hc; have d := weight_side hc
  have : ∑ i, c i ^ 2 + ∑ i, weight c i ^ 2 ≤ 7450 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 128))]
    simp only [sq (c _)]
    nlinarith [b.1, b.2]
  exact_mod_cast this
/-- Their sizes sum to at most 895. -/
theorem weights_abs (hc : Fit c) : ∑ i, |(c i : ℝ)| + ∑ i, |(weight c i : ℝ)| ≤ 895 := by
  have b := weight_zero hc; have d := weight_side hc
  have s := sum_mul_sq_le_sq_mul_sq (univ.erase (0 : Fin 128)) (fun i => |weight c i|) fun _ => 1
  simp only [mul_one, sq_abs, one_pow, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have : ∑ i, |c i| + ∑ i, |weight c i| ≤ 895 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 128)), abs_of_nonneg b.1]
    have := hc.2.2
    generalize ∑ i ∈ univ.erase (0 : Fin 128), |weight c i| = y at *
    have : y ≤ 797 := by push_cast at s; nlinarith
    omega
  exact_mod_cast this
/-- A weighted sum of values of size at most `e`. -/
theorem abs_weigh (hc : Fit c) {u : Fin 256 → ℝ} {g : Fin 128 → ℝ} {e : ℝ} (he : 0 ≤ e) (hu : ∀ i, |u i| ≤ e) (hg : ∀ i, |g i| ≤ e) :
    |weigh c u g| ≤ 895 * e := by
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_sum_le_sum_abs ..).trans (sum_le_sum (g := fun i => |(c i : ℝ)| * e) fun i _ => ?_))
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum (g := fun i => |(weight c i : ℝ)| * e) fun i _ => ?_))) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)
  · rw [← sum_mul, ← sum_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right (weights_abs hc) he

theorem modulus_pos (m : ℕ) : (0 : ℝ) < modulus m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
/-- The errors of one piece, over its uniform `υ`. -/
theorem sub_error (hc : Fit c) (x : Piece r m) : Sub (unif (Piece r m)) (fun υ => x.error υ c) (1 / 2 ^ 44 + 7450 / modulus m ^ 2) := by
  have M := modulus_pos m
  have a := (Sub.pi fun i => (sub_slip (modulus m) (x.1 i)).scale (c i / modulus m)).pair
    ((Sub.pi fun i => (sub_slip (modulus m) (x.2.1 i)).scale (weight c i / modulus m)).pair ((sub_slip (2 ^ 22) x.2.2).scale (-(1 / 2 ^ 22))))
  refine (a.congr fun υ => ?_).mono ?_
  · simp only [Piece.error, weigh, add_div, sum_div, div_mul_eq_mul_div]; ring
  · simp only [mul_one, div_pow, ← sum_div]
    rw [← add_assoc, ← add_div, add_comm]
    exact add_le_add (by norm_num) (div_le_div_of_nonneg_right (weights_sq hc) (by positivity))

theorem circle_pos (r : Row) : 0 < r.circle := by cases r <;> norm_num [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n]
theorem margin_ge (r : Row) (m : ℕ) : scatter m + 448 / modulus m ≤ margin r m / r.circle := by
  have L := circle_pos r
  have := Int.le_ceil (2 ^ 40 * (r.level / r.circle + scatter m + 448 / modulus m))
  rw [margin, sub_div, mul_div_cancel_left₀ _ L.ne', lead, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

theorem knownErrors : KnownErrors := by
  intro r m c hc
  have M := modulus_pos m
  refine ⟨fun a e => ?_, fun φ small => ?_⟩
  · have h := (Sub.pi fun U => sub_error hc (a U)).mono (w' := (m + 1) * (1 / 2 ^ 44 + 7450 / modulus m ^ 2)) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr; linarith)
    exact h.far (by positivity)
  · refine (abs_add_le _ _).trans ((add_le_add small ?_).trans (margin_ge r m))
    rw [abs_div, abs_of_pos M]
    gcongr
    refine (abs_add_le _ _).trans ((add_le_add (abs_weigh hc (by norm_num) (fun i => abs_off _ _) fun i => abs_off _ _) (abs_off _ _)).trans ?_)
    norm_num

end MoulinTables.Two
