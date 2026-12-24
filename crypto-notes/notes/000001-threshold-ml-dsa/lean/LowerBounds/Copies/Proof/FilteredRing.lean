import LowerBounds.Copies.Statement.Filtered
import LowerBounds.Copies.Proof.Recovery
/-! # Sums over the places of a turned challenge -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak Function
variable {a u : ℕ}

/-- The place that a symmetry reads. -/
def spot (a u : ℕ) (k : Fin 256) : Fin 256 := ⟨(u * k + a) % 256, Nat.mod_lt _ (by norm_num)⟩

theorem spot_bij (hu : Odd u) : Bijective (spot a u) := by
  refine Finite.injective_iff_bijective.1 fun k k' h => Fin.ext ?_
  have h1 : u * k + a ≡ u * k' + a [MOD 256] := congrArg Fin.val h
  have h2 : Nat.gcd 256 u = 1 := (Nat.coprime_two_left.2 hu).pow_left 8
  exact ((h1.add_right_cancel' a).cancel_left_of_coprime h2).eq_of_lt_of_lt k.2 k'.2

theorem cast_split (x : ℕ) : (x : ZMod 512) = (x % 256 : ℕ) + if x % 512 < 256 then 0 else 256 := by
  split_ifs with h
  · rw [add_zero, ZMod.natCast_eq_natCast_iff']; omega
  · rw [show (256 : ZMod 512) = (256 : ℕ) by rfl, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; omega

/-- A sum against a function that changes sign under `X^256` does not see the turn. -/
theorem sum_turn {R : Type} [CommRing R] (hu : Odd u) (c : Poly) (T : ZMod 512 → R) (hT : ∀ x, T (x + 256) = -T x) :
    ∑ k, (turn a u c k : R) * T (u * ix k + a) = ∑ e, (c e : R) * T (ix e) := by
  rw [← (spot_bij (a := a) hu).sum_comp fun e => (c e : R) * T (ix e)]
  refine sum_congr rfl fun k _ => ?_
  have h := cast_split (u * k + a)
  push_cast at h
  rw [ix, h, turn, spot, ix]
  split_ifs <;> simp [hT]

/-- The coefficient of `X^x` in `c`. -/
def ex (c : Poly) (x : ZMod 512) : ℤ := (if x.val < 256 then 1 else -1) * c (place x)

theorem turn_ex (c : Poly) (k : Fin 256) : turn a u c k = ex c (u * ix k + a) := by
  have h : (u * ix k + a : ZMod 512) = (u * k + a : ℕ) := by rw [ix]; push_cast; rfl
  rw [h, turn, ex, place]
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (show 256 ∣ 512 by norm_num)]

theorem val_add_half : ∀ x : ZMod 512, place (x + 256) = place x ∧ ((x + 256).val < 256 ↔ ¬ x.val < 256) := by
  decide +kernel

theorem ex_half (c : Poly) (x : ZMod 512) : ex c (x + 256) = -ex c x := by
  rw [ex, ex, (val_add_half x).1]
  by_cases h : x.val < 256 <;> simp [(val_add_half x).2, h]

theorem coef_half {ℓ : ℕ} (v : Vec ℓ ℤ) (j : Fin ℓ) (x : ZMod 512) : coef v j (x + 256) = -coef v j x := by
  rw [coef, coef, (val_add_half x).1]
  by_cases h : x.val < 256 <;> simp [(val_add_half x).2, h]

theorem ex_ix (c : Poly) (k : Fin 256) : ex c (ix k) = c k := by
  have : place (ix k) = k := Fin.ext (by simp only [place, ix_val]; have := k.2; omega)
  simp [ex, this, ix_val]

theorem odd_half (hu : Odd u) : (u : ZMod 512) * 256 = 256 := by
  obtain ⟨n, rfl⟩ := hu
  have : (512 : ZMod 512) = 0 := rfl
  push_cast
  linear_combination n * this

theorem ex_turn (hu : Odd u) (c : Poly) (x : ZMod 512) : ex (turn a u c) x = ex c (u * x + a) := by
  have key : ∀ x : ZMod 512, x = ix (place x) ∨ x = ix (place x) + 256 := by decide +kernel
  rcases key x with h | h <;> rw [h]
  · rw [ex_ix, turn_ex]
  · rw [ex_half, ex_ix, turn_ex, mul_add, odd_half hu, add_right_comm, ex_half]

theorem auto_eq (c : Poly) (d : Fin 256) : auto c d = ∑ e, c e * ex c (ix e + ix d) := by
  simp [auto, turn_ex, ix]

/-- For each exponent but 0, some automorphism negates that coefficient of `c* c`. -/
theorem exists_turn {d : Fin 256} (h : d ≠ 0) : ∃ u, Odd u ∧ ∀ c, auto (turn 0 u c) d = -auto c d := by
  have key : ∀ d < 256, d ≠ 0 → ∃ u ∈ [3, 5, 9, 17, 33, 65, 129, 257], u % 2 = 1 ∧ u * d % 512 = d + 256 := by
    decide +kernel
  obtain ⟨u, -, hu, hd⟩ := key d d.2 fun x => h (Fin.ext x)
  have hj : (u : ZMod 512) * ix d = ix d + 256 := by
    rw [ix, show (256 : ZMod 512) = (256 : ℕ) by rfl, ← Nat.cast_add, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', hd]
    have := d.2; omega
  have hu := Nat.odd_iff.2 hu
  refine ⟨u, hu, fun c => ?_⟩
  have := sum_turn (a := 0) hu c (fun x => ex c (x + ix d + 256)) fun x => by
    rw [add_right_comm x 256, ex_half]
  simp only [Int.cast_id, ex_half, mul_neg, sum_neg_distrib] at this
  rw [auto_eq, auto_eq, ← this, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [ex_turn hu, mul_add, hj, Nat.cast_zero, add_zero, add_zero, ← add_assoc, ex_half, mul_neg]

/-- The part of the error over pairs of places reads `c* c` alone. -/
theorem quad_auto (g : ZMod 512 → ℝ) (hg : ∀ x, g (x + 256) = -g x) (c : Poly) :
    quad (fun e f => g (ix e - ix f)) c = ∑ d ∈ univ.erase 0, g (-ix d) * auto c d := by
  have h1 : ∀ e : Fin 256, ∑ f, (c f : ℝ) * g (ix e - ix f) = ∑ d, (ex c (ix e + ix d) : ℝ) * g (-ix d) := fun e => by
    have half : (256 : ZMod 512) = -256 := by decide
    rw [← sum_turn (a := e) odd_one c (fun x => g (ix e - x)) fun x => by
      rw [← hg]; congr 1; linear_combination -half]
    refine sum_congr rfl fun d _ => ?_
    rw [turn_ex]
    congr 2 <;> simp [ix, add_comm]
  have h0 : ix 0 = 0 := rfl
  rw [quad, sum_offDiag fun e f => (c e : ℝ) * c f * g (ix e - ix f)]
  simp only [auto_eq, Int.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h2 := congrArg ((c e : ℝ) * ·) (h1 e)
  simp only [mul_sum] at h2
  rw [← add_sum_erase _ _ (mem_univ e), ← add_sum_erase _ _ (mem_univ (0 : Fin 256)), h0, add_zero, ex_ix, sub_self,
    neg_zero, add_right_inj] at h2
  refine (sum_congr rfl fun f _ => mul_assoc ..).trans (h2.trans (sum_congr rfl fun d _ => ?_))
  push_cast; ring
end LowerBounds.Copies
