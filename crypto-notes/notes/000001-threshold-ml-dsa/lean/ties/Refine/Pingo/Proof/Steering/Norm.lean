import Refine.Glaze.Proof.Rotation.Expand
import Rust.Pingo.Types
/-! # The norm of a pair -/
noncomputable section
namespace Refine.Pingo.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical pingo Finset
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs retry roundedUp draws firstKept two)
open Refine.Glaze.Rotation

theorem tdiv_le {a d B : ℤ} (e : ℤ) (he : 0 < e) (hd : e ≤ d) (ha : |a| ≤ B) : e * |a.tdiv d| ≤ B := by
  have h : |a.tdiv d| = |a| / d := by
    have e : (a.tdiv d).natAbs = a.natAbs / d.natAbs := Int.natAbs_tdiv a d
    rw [← Int.natCast_natAbs, e, Int.natCast_div, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by omega : 0 ≤ d)]
  have := Int.ediv_mul_le |a| (show d ≠ 0 by omega)
  have : 0 ≤ |a| / d := Int.ediv_nonneg (abs_nonneg a) (by omega)
  rw [h]; nlinarith
theorem tail {a : ℤ} (h0 : 0 ≤ a) (h : a ≤ 2 ^ 48) (n : ℕ) :
    11 * |(waves a (n + 1)).1 - (waves a 1).1| + |(waves a (n + 1)).2.2.1| ≤ |(waves a 1).2.2.1| ∧
    19 * |(waves a (n + 1)).2.1 - (waves a 1).2.1| + |(waves a (n + 1)).2.2.2| ≤ |(waves a 1).2.2.2| := by
  obtain ⟨s0, s1⟩ := square_range h0 h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [waves_succ a (n + 1)]
    generalize waves a (n + 1) = p at ih ⊢
    have j : (0 : ℤ) ≤ n := by positivity
    have u := tdiv_le (a := -mul p.2.2.1 (mul a a)) (d := (2 * ((n + 1 + 1 : ℕ) : ℤ) - 1) * (2 * ((n + 1 + 1 : ℕ) : ℤ))) (B := |p.2.2.1|) 12
      (by norm_num) (by push_cast; nlinarith) (by rw [abs_neg]; exact mul_abs le_rfl s0 s1)
    have v := tdiv_le (a := -mul p.2.2.2 (mul a a)) (d := 2 * ((n + 1 + 1 : ℕ) : ℤ) * (2 * ((n + 1 + 1 : ℕ) : ℤ) + 1)) (B := |p.2.2.2|) 20
      (by norm_num) (by push_cast; nlinarith) (by rw [abs_neg]; exact mul_abs le_rfl s0 s1)
    unfold terms
    dsimp only
    generalize (-mul p.2.2.1 (mul a a)).tdiv _ = x at u ⊢
    generalize (-mul p.2.2.2 (mul a a)).tdiv _ = y at v ⊢
    have := abs_add_le (p.1 - (waves a 1).1) x
    have := abs_add_le (p.2.1 - (waves a 1).2.1) y
    rw [show p.1 + x - (waves a 1).1 = p.1 - (waves a 1).1 + x by ring, show p.2.1 + y - (waves a 1).2.1 = p.2.1 - (waves a 1).2.1 + y by ring]
    omega
theorem waves_norm {a : ℤ} (h0 : 0 ≤ a) (h : a ≤ 221069929750889) : 50 * ((waves a 8).1 ^ 2 + (waves a 8).2.1 ^ 2) ≤ 57 * 2 ^ 96 := by
  obtain ⟨t1, t2⟩ := tail h0 (by omega) 7
  obtain ⟨s0, s1⟩ := square_range h0 (by omega)
  have m : 0 ≤ mul a (mul a a) := (mul_mono h0 le_rfl s0 le_rfl).1
  have m' : mul a (mul a a) ≤ a := (le_abs_self _).trans (mul_abs (by rw [abs_of_nonneg h0]) s0 s1)
  have e : waves a 1 = (2 ^ 48 - mul a a / 2, a - mul a (mul a a) / 6, -(mul a a / 2), -(mul a (mul a a) / 6)) := by
    have one : mul (2 ^ 48) (mul a a) = mul a a := by unfold mul roundedUp at *; omega
    rw [waves_succ a 0]
    simp only [waves, List.range'_zero, List.foldl_nil, terms, one, Int.neg_tdiv]
    norm_num
    rw [Int.tdiv_eq_ediv_of_nonneg s0, Int.tdiv_eq_ediv_of_nonneg m]
    simp [sub_eq_add_neg]
  rw [e] at t1 t2
  dsimp only at t1 t2
  have q : a * a ≤ mul a a * 2 ^ 48 + 2 ^ 47 := by unfold mul roundedUp; omega
  have q' : mul a a ≤ 173627920000000 := by
    have : a * a ≤ 221069929750889 * 221069929750889 := mul_le_mul h h h0 (by norm_num)
    unfold mul roundedUp; omega
  generalize (waves a (7 + 1)).1 = c, (waves a (7 + 1)).2.1 = s, (waves a (7 + 1)).2.2.1 = u, (waves a (7 + 1)).2.2.2 = v,
    mul a (mul a a) = w at *
  generalize mul a a = z at *
  rw [abs_neg, abs_of_nonneg (a := z / 2) (by omega)] at t1
  rw [abs_neg, abs_of_nonneg (a := w / 6) (by omega)] at t2
  have := abs_nonneg u; have := abs_nonneg v
  have c1 := abs_le.1 (le_refl |c - (2 ^ 48 - z / 2)|)
  have c2 := abs_le.1 (le_refl |s - (a - w / 6)|)
  have cl : 0 ≤ c := by omega
  have cu : 11 * c ≤ 11 * 2 ^ 48 - 5 * z + 11 := by omega
  have sl : 0 ≤ s := by omega
  have su : s ≤ a := by omega
  have : s ^ 2 ≤ a * a := by nlinarith
  have : (11 * c) ^ 2 ≤ (11 * 2 ^ 48 - 5 * z + 11) ^ 2 := pow_le_pow_left₀ (by omega) cu 2
  have : z * z ≤ 173627920000000 * z := mul_le_mul_of_nonneg_right q' s0
  nlinarith
theorem angle_le (v : ℕ) : angle v ≤ 221069929750889 := by
  have : ∀ w : ℤ, 0 ≤ w → w ≤ 2 ^ 45 → mul w 1768559438007110 ≤ 221069929750889 := fun w a b =>
    (mul_mono a b (by norm_num) le_rfl).2.trans (by decide)
  unfold angle
  split <;> exact this _ (by omega) (by omega)
theorem cossin_eq (v : ℕ) : cossin v = (let (c, s) := if v / 2 ^ 45 % 2 = 1 then ((waves (angle v) 8).2.1, (waves (angle v) 8).1)
      else ((waves (angle v) 8).1, (waves (angle v) 8).2.1)
    match v / 2 ^ 45 / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)) := rfl
theorem cossin_norm (v : ℕ) : 50 * ((cossin v).1 ^ 2 + (cossin v).2 ^ 2) ≤ 57 * 2 ^ 96 := by
  have := waves_norm (angle_range v).1 (angle_le v)
  rw [cossin_eq]
  split_ifs <;> dsimp only <;> split <;> simp only [neg_sq] <;> omega
theorem twice_le (y : ℤ) : 2 ^ 68 * |roundedUp (roundedUp y 48) 20| ≤ |y| + 2 ^ 68 := by
  unfold roundedUp
  rcases abs_cases y with h | h <;> rcases abs_cases (((y + 2 ^ (48 - 1)) / 2 ^ 48 + 2 ^ (20 - 1)) / 2 ^ 20) with g | g <;> omega
/-- The two rounded values of a pair have squares that sum to at most 63 * 2^56. -/
theorem box_norm {x : ℕ} (y : ℕ) (h1 : 2 ^ 28 ≤ x) (h2 : x < 2 ^ 64) :
    roundedUp (box x y).1 20 ^ 2 + roundedUp (box x y).2 20 ^ 2 ≤ 63 * 2 ^ 56 := by
  obtain ⟨a, b⟩ := lnf_range (x := x + 1) (by omega) (by omega)
  have r2 : radius x ^ 2 ≤ 50 * 2 ^ 96 := by
    have := Nat.sqrt_le' ((-2 * lnf (x + 1)).toNat * 2 ^ 48)
    have : ((Nat.sqrt ((-2 * lnf (x + 1)).toNat * 2 ^ 48) : ℤ)) ^ 2 ≤ ((-2 * lnf (x + 1)).toNat * 2 ^ 48 : ℕ) := by exact_mod_cast this
    unfold radius; omega
  have n := cossin_norm (y / 2 ^ 16)
  have p := twice_le (radius x * (cossin (y / 2 ^ 16)).1)
  have q := twice_le (radius x * (cossin (y / 2 ^ 16)).2)
  show roundedUp (roundedUp (radius x * (cossin (y / 2 ^ 16)).1) 48) 20 ^ 2 + roundedUp (roundedUp (radius x * (cossin (y / 2 ^ 16)).2) 48) 20 ^ 2 ≤ _
  generalize radius x = r, (cossin (y / 2 ^ 16)).1 = c, (cossin (y / 2 ^ 16)).2 = s at *
  have t : (r * c) ^ 2 + (r * s) ^ 2 ≤ 57 * 2 ^ 192 := by
    have := mul_le_mul r2 n (by positivity) (by positivity)
    nlinarith
  have k (u v : ℤ) (h : 2 ^ 68 * |v| ≤ |u| + 2 ^ 68) : 16 * 2 ^ 136 * v ^ 2 ≤ 17 * u ^ 2 + 272 * 2 ^ 136 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [← sq_abs u, ← sq_abs v]
    nlinarith [sq_nonneg (|u| - 16 * 2 ^ 68)]
  have := k _ _ p; have := k _ _ q
  omega
theorem flat_sq {ps : List (ℤ × ℤ)} (h : ∀ g ∈ ps, roundedUp g.1 20 ^ 2 + roundedUp g.2 20 ^ 2 ≤ 63 * 2 ^ 56) :
    Glaze.sq (flat ps) ≤ ps.length * (63 * 2 ^ 56) := by
  induction ps using List.reverseRecOn with
  | nil => simp [flat, Glaze.sq]
  | append_singleton ps g ih =>
    have := ih fun p hp => h p (by simp [hp])
    have := h g (by simp)
    rw [flat_snoc, sq_snoc, sq_snoc, List.length_append, List.length_singleton]
    push_cast; nlinarith
theorem pair_norm {f i p} (h : pair f i = some p) : roundedUp p.1.1 20 ^ 2 + roundedUp p.1.2 20 ^ 2 ≤ 63 * 2 ^ 56 := by
  obtain ⟨j, e, -⟩ := Glaze.firstKept_mem h
  split at e
  · rename_i c
    rw [← Option.some.inj e]
    refine box_norm _ c ((number_lt _).trans_le ?_)
    simp [Mldsa.read]
  · cases e
theorem sq_take (l : List ℤ) (m : ℕ) : Glaze.sq (l.take m) ≤ Glaze.sq l := by
  conv_rhs => rw [← List.take_append_drop m l]
  have := sq_nonneg' (l.drop m)
  unfold Glaze.sq at *; rw [List.map_append, List.sum_append]; omega
theorem entries_sq {m f i p} (h : entries m f i = some p) : Glaze.sq p.1 ≤ ((m + 1) / 2 : ℕ) * (63 * 2 ^ 56) := by
  obtain ⟨⟨ps, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have l := Glaze.draws_length e
  refine (sq_take _ _).trans ((flat_sq fun g hg => ?_).trans (by rw [l]))
  obtain ⟨a, b, e'⟩ := draws_mem e g hg
  exact pair_norm e'
theorem lnf_all {x : ℕ} (h1 : 0 < x) (h2 : x ≤ 2 ^ 64) : -64 * 195103586505167 ≤ lnf x ∧ lnf x ≤ 0 ∧ Nat.log 2 x ≤ 64 := by
  obtain ⟨a, b⟩ := arg_range h1
  obtain ⟨c, d, -⟩ := series_mono a b 16
  have := series_top
  rcases h2.lt_or_eq with h | rfl
  · have := Nat.lt_succ_iff.1 ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 h)
    rw [lnf_eq]; omega
  · decide +kernel

end Refine.Pingo.Turn
