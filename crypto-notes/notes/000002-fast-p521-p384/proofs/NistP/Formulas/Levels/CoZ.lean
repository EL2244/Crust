import NistP.Formulas.Levels.Round
import NistP.Spec.Curve

/-!
# Chains of co-Z additions of any length, batches of affine sums, and paired windows

`cozChain` adds one point `D` again and again to `T`. Each step moves `D` to the denominator of the new sum;
on the way back every entry is lifted to the last denominator. With `T = P` and `D = 2 P` this is the table
of odd multiples of any length. Co-Z addition is from Meloni, "New point addition formulae for ECC
applications" (WAIFI 2007), and the table from Longa and Miri (ePrint 2008/051).
-/
namespace NistP

section
variable {R : Type*} [CommRing R]

/-- `cozChain n d t` returns the `n + 1` entries `T, T + D, …, T + n D` over the last denominator, and the factor
by which the denominator has grown. A step is 4M + 2S on the way down and 4M + 1S on the way back. -/
def cozChain : ℕ → Co R → Co R → List (Co R) × R
  | 0, _, t => ([t], 1)
  | n + 1, d, t =>
    let c := 2 * (d.1 - t.1)
    let C := c ^ 2
    let w₁ := d.1 * C
    let w₂ := t.1 * C
    let m := d.2 - t.2
    let x := m ^ 2 - w₁ - w₂
    let e := 2 * (d.2 * (w₁ - w₂))
    let r := cozChain n (w₁, e) (x, 2 * (m * (w₁ - x)) - e)
    let l := c * r.2
    let k := l ^ 2
    ((t.1 * k, t.2 * (l * k)) :: r.1, l)

end

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

private theorem coz_step (h2 : (2 : F) ≠ 0) {f : F} {D T : Pt a b} {d t : Co F} (hD : CoOver f D d)
    (hT : CoOver f T t) (hf : f * (2 * (d.1 - t.1)) ≠ 0) :
    let c := 2 * (d.1 - t.1)
    let e := 2 * (d.2 * (d.1 * c ^ 2 - t.1 * c ^ 2))
    let x := (d.2 - t.2) ^ 2 - d.1 * c ^ 2 - t.1 * c ^ 2
    CoOver (f * c) D (d.1 * c ^ 2, e) ∧
      CoOver (f * c) (T + D) (x, 2 * ((d.2 - t.2) * (d.1 * c ^ 2 - x)) - e) := by
  intro c e x
  refine ⟨Over.lift hD c rfl rfl (by simp only [e, c]; ring), ?_⟩
  rw [add_comm T D]
  exact (Over.chord h2 hD hT 2 c _ hf rfl (by ring) rfl (by simp only [x]; ring)
    (by simp only [e, c]; ring)).1

/-- STATUS: A chain of `n` co-Z additions of `D` to `T`: if the last denominator is nonzero, entry `i` is `T + i D`
over that one denominator, for every `i ≤ n`. -/
theorem cozChain_correct (h2 : (2 : F) ≠ 0) (n : ℕ) {f : F} {D T : Pt a b} {d t : Co F}
    (hD : CoOver f D d) (hT : CoOver f T t) (hf : f * (cozChain n d t).2 ≠ 0) :
    List.Forall₂ (CoOver (f * (cozChain n d t).2))
      ((List.range (n + 1)).map fun i => T + i • D) (cozChain n d t).1 := by
  induction n generalizing f T d t with
  | zero => simpa [cozChain] using hT
  | succ n ih =>
    simp only [cozChain] at hf ⊢
    rw [← mul_assoc] at hf
    obtain ⟨h₁, h₃⟩ := coz_step h2 hD hT (left_ne_zero_of_mul hf)
    have := ih h₁ h₃ hf
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine .cons ?_ ?_
    · simpa using Over.lift hT _ rfl rfl (by ring)
    · rw [mul_assoc] at this
      convert this using 2
      ext i
      simp only [Function.comp, Nat.succ_eq_add_one, succ_nsmul]
      abel

/-- STATUS: The last denominator of the chain is nonzero exactly if the first one is and no entry
`T + i D`, `i < n`, equals `D` or `-D`. -/
theorem cozChain_ne_zero_iff (h2 : (2 : F) ≠ 0) (n : ℕ) {f : F} {D T : Pt a b} {d t : Co F}
    (hD : CoOver f D d) (hT : CoOver f T t) :
    f * (cozChain n d t).2 ≠ 0 ↔ f ≠ 0 ∧ ∀ i < n, D - (T + i • D) ≠ 0 ∧ D + (T + i • D) ≠ 0 := by
  induction n generalizing f T d t with
  | zero => simp [cozChain]
  | succ n ih =>
    simp only [cozChain, Nat.forall_lt_succ_left, zero_smul, add_zero]
    rw [← mul_assoc]
    have e : ∀ i : ℕ, T + (i + 1) • D = T + D + i • D := fun i => by rw [succ_nsmul]; abel
    simp only [e]
    constructor
    · intro hf
      have h0 := left_ne_zero_of_mul hf
      obtain ⟨h₁, h₃⟩ := coz_step h2 hD hT h0
      have hf0 := left_ne_zero_of_mul h0
      exact ⟨hf0, (Over.sub_ne_zero_iff hf0 hD hT).1 (right_ne_zero_of_mul (right_ne_zero_of_mul h0)),
        ((ih h₁ h₃).1 hf).2⟩
    · rintro ⟨hf0, h₀, hn⟩
      have h0 : f * (2 * (d.1 - t.1)) ≠ 0 :=
        mul_ne_zero hf0 (mul_ne_zero h2 ((Over.sub_ne_zero_iff hf0 hD hT).2 h₀))
      obtain ⟨h₁, h₃⟩ := coz_step h2 hD hT h0
      exact (ih h₁ h₃).2 ⟨h0, hn⟩

/-- STATUS: The table of odd multiples by co-Z additions, for any length: from `P` and `2 P` over one
denominator, entry `i` is `(2 i + 1) P` if the last denominator is nonzero. -/
theorem cozTable_correct (h2 : (2 : F) ≠ 0) (n : ℕ) {f : F} {P : Pt a b} {d t : Co F}
    (hD : CoOver f (P + P) d) (hT : CoOver f P t) (hf : f * (cozChain n d t).2 ≠ 0) :
    List.Forall₂ (CoOver (f * (cozChain n d t).2))
      ((List.range (n + 1)).map fun i => (2 * i + 1) • P) (cozChain n d t).1 := by
  convert cozChain_correct h2 n hD hT hf using 2
  ext i
  module

/-- On `y^2 = x^3 + 17`: `(2, 5) + (-2, 3) = (1/4, -33/8)`, over the denominator `-8`. -/
example : cozChain 1 ((-2 : ℤ), 6) (2, 10) = ([(2 * 64, 10 * -512), (16, 33 * 128)], -8) := by decide

/-- One affine sum from the inverse `v` of the difference of the x-coordinates: 2M + 1S. -/
def affineSum {R : Type*} [CommRing R] (v : R) (x : (R × R) × (R × R)) : R × R :=
  let l := (x.1.2 - x.2.2) * v
  let X := l ^ 2 - x.1.1 - x.2.1
  (X, l * (x.1.1 - X) - x.1.2)

/-- STATUS: Any number of affine sums with one inversion, by the variant `others_inv` of simultaneous
inversion: if `i` inverts the product of the differences of the x-coordinates, each result is the affine sum of
its pair. -/
theorem affineSums_correct {ps : List (Pt a b × Pt a b)} {cs : List ((F × F) × (F × F))}
    (h : List.Forall₂ (fun p c => IsAff p.1 c.1.1 c.1.2 ∧ IsAff p.2 c.2.1 c.2.2) ps cs) {i : F}
    (hi : i * (others (cs.map fun c => c.1.1 - c.2.1)).2 = 1) :
    List.Forall₂ (fun p s => IsAff (p.1 + p.2) s.1 s.2) ps
      (List.zipWith affineSum ((others (cs.map fun c => c.1.1 - c.2.1)).1.map (i * ·)) cs) := by
  have hv := others_inv _ i hi
  generalize List.map (i * ·) _ = vs at hv
  clear hi
  induction h generalizing vs with
  | nil => simp
  | @cons p c _ _ hp _ ih =>
    cases hv with
    | @cons v _ _ _ e hv =>
      refine .cons (hp.1.add hp.2 (fun h0 => ?_) ?_) (ih _ hv)
      · simp [h0] at e
      · linear_combination (c.1.2 - c.2.2) * e

namespace Curve
variable (C : Curve)

theorem zsmul_ne_zero_of_abs_lt {P : C.Point} (hP : P ≠ 0) {k : ℤ} (h0 : k ≠ 0)
    (hk : |k| ≤ 2 ^ 255) : k • P ≠ 0 := by
  rw [ne_eq, C.zsmul_eq_zero_iff hP]
  intro hd
  have h1 := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have h3 : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
  have h4 : ((2 ^ 255 : ℕ) : ℤ) < C.n := by exact_mod_cast lt_of_le_of_lt h3 C.n_lower
  push_cast at h4
  omega

/-- STATUS: On a curve of large prime order, such as P-521 and P-384, `k P ≠ O` for a finite point `P` and
`0 < k ≤ 2^255`. -/
theorem small_multiple_ne_zero {P : C.Point} (hP : P ≠ 0) {k : ℤ} (h0 : 0 < k) (hk : k ≤ 2 ^ 255) :
    k • P ≠ 0 :=
  C.zsmul_ne_zero_of_abs_lt hP h0.ne' (by rwa [abs_of_pos h0])

/-- STATUS: Merged digits: for `1 ≤ w ≤ 100` and odd digits `u`, `v` below `2^w` in size, the points
`2^w u P` and `v P` are finite and neither equal nor opposite, so the level that makes all windows'
points `(2^w u + v) P` has no exceptional sum. -/
theorem merged_digits_ok {P : C.Point} (hP : P ≠ 0) {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 100) {u v : ℤ}
    (hu : Odd u) (hv : Odd v) (hu' : |u| < 2 ^ w) (hv' : |v| < 2 ^ w) :
    (2 ^ w * u) • P ≠ 0 ∧ v • P ≠ 0 ∧ (PtJob.add ((2 ^ w * u) • P) (v • P)).Ok := by
  have he : Even (2 ^ w * u) := (Int.even_pow.2 ⟨even_two, by omega⟩).mul_right u
  have hb : (2 : ℤ) ^ w ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) hw'
  have hm : |2 ^ w * u| ≤ 2 ^ 100 * 2 ^ 100 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul hb (hu'.le.trans hb) (abs_nonneg _) (by positivity)
  have hs : |2 ^ w * u| + |v| ≤ 2 ^ 255 := by
    have : (2 : ℤ) ^ 100 * 2 ^ 100 + 2 ^ 100 ≤ 2 ^ 255 := by norm_num
    omega
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  refine ⟨C.zsmul_ne_zero_of_abs_lt hP (mul_ne_zero (by positivity) hu0)
      (le_trans (le_add_of_nonneg_right (abs_nonneg v)) hs),
    C.zsmul_ne_zero_of_abs_lt hP hv0 (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hs), ?_, ?_⟩
  · rw [← sub_smul]
    exact C.zsmul_ne_zero_of_abs_lt hP (fun h => by
      have := he.sub_odd hv; rw [h] at this; simp at this) ((abs_sub _ _).trans hs)
  · rw [← add_zsmul]
    exact C.zsmul_ne_zero_of_abs_lt hP (fun h => by
      have := he.add_odd hv; rw [h] at this; simp at this) ((abs_add_le _ _).trans hs)

end Curve
end NistP
