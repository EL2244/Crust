import Pingo.Scores.Proof.Fixed.Plan
import Pingo.Scores.Proof.Fixed.Sphere
import Pingo.Squares.Proof.Programs

/-! # The error of the computed direction -/
noncomputable section
namespace Pingo.Scores.Fixed
open Real Finset Classical Glaze Pingo.Squares Pingo.Relation

/-- The words of a pair. -/
def cell (p : ℝ × ℝ) : ℤ × ℤ := (⌊2 ^ 104 * p.1⌋, ⌊2 ^ 104 * p.2⌋)
def InRing (p : ℤ × ℤ) : Prop := 2 ^ 204 + 2 ^ 106 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 208 - 2 ^ 106
/-- The direction at 80 bits, from the words. -/
def wordsOf (v : Fin 128 → ℤ) (p : Fin 129 → ℤ × ℤ) : Squares.Words :=
  ⟨Fin.cons 0 (Fin.snoc (α := fun _ => ℤ) (v ∘ Tuple.sort v) (2 ^ 192)), fun j => (p j).1, fun j => (p j).2, 0, 0, 0, 0, 0, 0, 0⟩

theorem floor_sq_near {X : ℝ} (h : X ^ 2 ≤ (2 ^ 105) ^ 2) : |(⌊X⌋ : ℝ) ^ 2 - X ^ 2| ≤ 2 ^ 106 + 1 := by
  have a := Int.floor_le X; have b := Int.lt_floor_add_one X
  have c := abs_le.1 (abs_le_of_sq_le_sq h (by positivity))
  rw [abs_le]; constructor <;> nlinarith

theorem cell_near {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 4) :
    |(((cell p).1 ^ 2 + (cell p).2 ^ 2 : ℤ) : ℝ) - 2 ^ 208 * (p.1 ^ 2 + p.2 ^ 2)| ≤ 2 ^ 107 + 2 := by
  have a := abs_le.1 (floor_sq_near (X := 2 ^ 104 * p.1) (by nlinarith [sq_nonneg p.2]))
  have b := abs_le.1 (floor_sq_near (X := 2 ^ 104 * p.2) (by nlinarith [sq_nonneg p.1]))
  simp only [cell]; push_cast
  rw [abs_le]; constructor <;> nlinarith [a.1, a.2, b.1, b.2]

theorem ring_sub : ring (1 / 16 + 2⁻¹ ^ 100) (1 - 2⁻¹ ^ 100) ⊆ {p | InRing (cell p)} := fun p ⟨a, b⟩ => by
  have c := abs_le.1 (cell_near (p := p) (by norm_num at b ⊢; linarith))
  constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast at c ⊢ <;> norm_num at a b c ⊢ <;> linarith [c.1, c.2]

theorem small_of {p : ℝ × ℝ} (h : InRing (cell p)) : p.1 ^ 2 + p.2 ^ 2 ≤ 4 := by
  have k : ∀ X : ℝ, ⌊2 ^ 104 * X⌋ ^ 2 ≤ (2 ^ 104) ^ 2 → X ^ 2 ≤ 2 := fun X e => by
    have e' := abs_le.1 (abs_le_of_sq_le_sq e (by positivity))
    have e1 : (-2 ^ 104 : ℝ) ≤ ⌊2 ^ 104 * X⌋ := by exact_mod_cast e'.1
    have e2 : (⌊2 ^ 104 * X⌋ : ℝ) ≤ 2 ^ 104 := by exact_mod_cast e'.2
    have a := Int.floor_le (2 ^ 104 * X); have b := Int.lt_floor_add_one (2 ^ 104 * X)
    have : -1 ≤ X := by nlinarith
    have : X ≤ 1.1 := by nlinarith
    nlinarith
  have h2 := h.2
  simp only [cell] at h2
  linarith [k p.1 (by nlinarith [sq_nonneg ⌊2 ^ 104 * p.2⌋]), k p.2 (by nlinarith [sq_nonneg ⌊2 ^ 104 * p.1⌋])]

theorem sub_ring : {p | InRing (cell p)} ⊆ ring (1 / 16 - 2⁻¹ ^ 100) (1 + 2⁻¹ ^ 100) := fun p h => by
  have c := abs_le.1 (cell_near (small_of h))
  have a := (Int.cast_le (R := ℝ)).2 h.1; have b := (Int.cast_le (R := ℝ)).2 h.2
  push_cast at a b c
  constructor <;> norm_num at a b c ⊢ <;> linarith [c.1, c.2]

theorem isqrt_near {G : ℤ} (h : 0 ≤ G) {x : ℝ} (hx : 0 ≤ x) {e : ℝ} (he : 0 ≤ e) (n : |G - x ^ 2| ≤ e ^ 2 + 2 * e * min x √G) :
    |isqrt G - x| ≤ e + 1 := by
  have a : (isqrt G : ℝ) ≤ √G := le_sqrt_of_sq_le (by exact_mod_cast isqrt_sq_le h)
  have b : √G ≤ isqrt G + 1 := sqrt_le_iff.2 ⟨by have := isqrt_nonneg G; positivity, by exact_mod_cast (lt_isqrt_succ_sq h).le⟩
  have s := sq_sqrt (show (0 : ℝ) ≤ G by exact_mod_cast h)
  have s0 := sqrt_nonneg (G : ℝ)
  have n' := abs_le.1 n
  have m1 := mul_le_mul_of_nonneg_left (min_le_left x √G) he
  have m2 := mul_le_mul_of_nonneg_left (min_le_right x √G) he
  have c : √G ≤ x + e := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have d : x ≤ √G + e := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  rw [abs_le]; constructor <;> linarith

theorem scaled_near {G c : ℤ} {γ C : ℝ} {p : ℝ × ℝ} (G0 : 0 ≤ G) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (hG : |G - 2 ^ 192 * γ| ≤ 1)
    (h : InRing (cell p)) (hc : c = ⌊2 ^ 104 * C⌋) (hC : C ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    |((c * isqrt G / (isqrt ((cell p).1 ^ 2 + (cell p).2 ^ 2) * 2 ^ 16) : ℤ) : ℝ) -
      2 ^ 80 * (√γ * (C / √(p.1 ^ 2 + p.2 ^ 2)))| ≤ 1.001 := by
  have r := isqrt_near G0 (x := 2 ^ 96 * √γ) (by positivity) zero_le_one (by
    rw [mul_pow, sq_sqrt γ0]
    exact (show |(G : ℝ) - (2 ^ 96) ^ 2 * γ| ≤ 1 by norm_num at hG ⊢; exact hG).trans (by rw [one_pow]; exact le_add_of_nonneg_right (by positivity)))
  have lo := (sub_ring h).1
  set ρ := √(p.1 ^ 2 + p.2 ^ 2)
  have ρ1 : 0.2 ≤ ρ := le_sqrt_of_sq_le (by norm_num at lo ⊢; linarith)
  have N0 : 0 ≤ (cell p).1 ^ 2 + (cell p).2 ^ 2 := by positivity
  have n1 : (2 ^ 102 : ℝ) ≤ √((cell p).1 ^ 2 + (cell p).2 ^ 2 : ℤ) := le_sqrt_of_sq_le (by
    exact_mod_cast (show ((2 : ℤ) ^ 102) ^ 2 ≤ _ by have := h.1; omega))
  have n := isqrt_near N0 (x := 2 ^ 104 * ρ) (by positivity) (e := 100) (by norm_num) (by
    rw [mul_pow, sq_sqrt (by positivity)]
    refine (show |_ - (2 ^ 104) ^ 2 * (p.1 ^ 2 + p.2 ^ 2)| ≤ 2 ^ 107 + 2 by have := cell_near (small_of h); norm_num at this ⊢; exact this).trans ?_
    have : (2 ^ 101 : ℝ) ≤ min (2 ^ 104 * ρ) √((cell p).1 ^ 2 + (cell p).2 ^ 2 : ℤ) := le_min (by linarith) (by linarith)
    linarith)
  have t1 : |C / ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < ρ), div_le_one (by linarith)]; exact abs_le_sqrt hC
  have c1 : |(c : ℝ) - 2 ^ 104 * C| ≤ 1 := by
    rw [hc, abs_le]; constructor <;> linarith [Int.floor_le (2 ^ 104 * C), Int.lt_floor_add_one (2 ^ 104 * C)]
  have s1 : √γ ≤ 1 := sqrt_le_one.2 γ1
  have eC : C = C / ρ * ρ := by field_simp
  generalize isqrt ((cell p).1 ^ 2 + (cell p).2 ^ 2) = m at *
  have r0 : (0 : ℝ) ≤ isqrt G := by exact_mod_cast isqrt_nonneg G
  generalize isqrt G = R at *
  generalize C / ρ = t at *
  have m1 : (2 ^ 101 : ℝ) ≤ m := by linarith [(abs_le.1 n).1]
  have mp : 0 < m * 2 ^ 16 := by have : (0 : ℝ) < m := by linarith
                                 have : 0 < m := by exact_mod_cast this
                                 positivity
  have f1 : ((c * R / (m * 2 ^ 16) : ℤ) : ℝ) * (m * 2 ^ 16) ≤ c * R := by exact_mod_cast Int.ediv_mul_le _ mp.ne'
  have f2 : (c * R : ℝ) ≤ ((c * R / (m * 2 ^ 16) : ℤ) + 1) * (m * 2 ^ 16) := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self _ mp).le
  generalize c * R / (m * 2 ^ 16) = z at *
  have a : |(c : ℝ) - t * m| ≤ 102 := by
    rw [show (c : ℝ) - t * m = (c - 2 ^ 104 * C) + t * (2 ^ 104 * ρ - m) by rw [eC]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm _ (m : ℝ)]
    nlinarith [abs_nonneg t, abs_nonneg ((m : ℝ) - 2 ^ 104 * ρ)]
  have b : |(c * R : ℝ) - 2 ^ 80 * (√γ * t) * (m * 2 ^ 16)| ≤ 0.001 * ((m : ℝ) * 2 ^ 16) := by
    rw [show (c * R : ℝ) - 2 ^ 80 * (√γ * t) * (m * 2 ^ 16) = (c - t * m) * R + t * (R - 2 ^ 96 * √γ) * m by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg r0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)]
    have : (R : ℝ) ≤ 2 ^ 97 := by linarith [(abs_le.1 r).2]
    have u := mul_le_mul a this r0 (by norm_num)
    have v := mul_le_mul_of_nonneg_right (mul_le_mul t1 r (abs_nonneg _) zero_le_one) (by linarith : (0 : ℝ) ≤ m)
    rw [show (0.001 : ℝ) = 1 / 1000 by norm_num]
    refine (add_le_add u v).trans ?_
    norm_num at m1 ⊢; linarith
  have M : (0 : ℝ) < m * 2 ^ 16 := by exact_mod_cast mp
  have b' := abs_le.1 b
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ M <;> linarith [b'.1, b'.2]

theorem normalize_sub {n : ℕ} {a : Vec n} (ha : a ≠ 0) (b : Vec n) (hb : b ≠ 0) : ‖‖b‖⁻¹ • b - ‖a‖⁻¹ • a‖ ≤ 2 * ‖b - a‖ / ‖a‖ := by
  have a0 := norm_pos_iff.2 ha; have b0 := norm_pos_iff.2 hb
  rw [show ‖b‖⁻¹ • b - ‖a‖⁻¹ • a = ‖a‖⁻¹ • (b - a) + (‖b‖⁻¹ - ‖a‖⁻¹) • b by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
    show ‖b‖⁻¹ - ‖a‖⁻¹ = (‖a‖ - ‖b‖) / (‖a‖ * ‖b‖) by field_simp, abs_div, abs_of_pos (mul_pos a0 b0), two_mul, add_div,
    div_mul_eq_mul_div, mul_div_mul_right _ _ b0.ne', inv_mul_eq_div]
  exact add_le_add_right (div_le_div_of_nonneg_right ((abs_norm_sub_norm_le a b).trans_eq (norm_sub_rev _ _)) a0.le) _

theorem sum_diff {n : ℕ} (T : Fin (n + 1) → ℝ) : ∑ j, diff T j = T (Fin.last n) := by
  have a := Fin.sum_univ_succ (Fin.cons 0 T : Fin (n + 2) → ℝ)
  have b := Fin.sum_univ_castSucc (Fin.cons 0 T : Fin (n + 2) → ℝ)
  simp only [Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last] at a b
  simp only [diff, sum_sub_distrib]; linarith

theorem norm_point {e : Fin 129 → ℝ} {c : Fin 129 → ℝ × ℝ} (he : ∀ j, 0 ≤ e j) (hc : ∀ j, (c j).1 ^ 2 + (c j).2 ^ 2 = 1) :
    ∑ j : Fin 128, e j.castSucc ≤ ‖point e c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256), ← (finProdFinEquiv (m := 128) (n := 2)).sum_comp,
    Fintype.sum_prod_type]
  refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun j _ => ?_)) (sq_nonneg _)
  have q (i : Fin 2) : (⟨(finProdFinEquiv (j, i)).castSucc / 2, by omega⟩ : Fin 129) = j.castSucc :=
    Fin.ext (by have := i.2; simp only [Fin.val_castSucc, finProdFinEquiv_apply_val]; omega)
  rw [Fin.sum_univ_two]
  simp only [point, q]
  rw [if_pos (by rw [Fin.val_castSucc, finProdFinEquiv_apply_val]; simp),
    if_neg (by rw [Fin.val_castSucc, finProdFinEquiv_apply_val]; simp), mul_pow, mul_pow, ← mul_add, hc, sq_sqrt (he _), mul_one]

theorem norm_le_coords {n : ℕ} {v : Vec n} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ √n * c := by
  simpa using norm_le_card (s := univ) (ρ := v.ofLp) hc fun i => (h i).trans_eq (if_pos (mem_univ i)).symm

theorem hat_of {w : Squares.Words} (kept : w.Kept) {Z : Vec 257} (Z1 : 0.7 ≤ ‖Z‖) (z : ‖real w.z - (2 ^ 80 : ℝ) • Z‖ ≤ 17 * 1.001) :
    ‖‖Z‖⁻¹ • Z‖ = 1 ∧ ‖at80 w.hat - ‖Z‖⁻¹ • Z‖ ≤ 2⁻¹ ^ 72 := by
  have Z0 : Z ≠ 0 := norm_pos_iff.1 (by linarith)
  have nZ : ‖(2 ^ 80 : ℝ) • Z‖ = 2 ^ 80 * ‖Z‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have z0 : real w.z ≠ 0 := fun e => by rw [e, zero_sub, norm_neg, nZ] at z; linarith
  have d := normalize_sub (a := (2 ^ 80 : ℝ) • Z) (smul_ne_zero (by positivity) Z0) _ z0
  rw [normalize_smul (by positivity), nZ] at d
  have d' : ‖‖real w.z‖⁻¹ • real w.z - ‖Z‖⁻¹ • Z‖ ≤ 50 / 2 ^ 80 := d.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_left_comm 50, mul_comm _ ((2 : ℝ) ^ 80)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left z zero_le_two).trans (by linarith)) (by positivity))
  obtain ⟨I, I0, hI⟩ : ∃ I : ℤ, 0 ≤ I ∧ w.hat = fun t => w.z t * I / 2 ^ 96 :=
    ⟨_, Int.ediv_nonneg (by norm_num) (isqrt_nonneg _), rfl⟩
  have f := (floor_vec (fun t => w.z t * I) 96).trans root257
  rw [← hI, show real (fun t => w.z t * I) = (I : ℝ) • real w.z by ext t; simp [real, mul_comm], smul_smul] at f
  have I0' : (0 : ℝ) ≤ (2 ^ 96)⁻¹ * I := by positivity
  have n0 := norm_pos_iff.2 z0
  have l := (abs_norm_sub_norm_le _ _).trans f
  have h := (Squares.Words.hat_mem kept).1
  rw [norm_smul, Real.norm_of_nonneg I0'] at l
  have k : ‖((2 ^ 96 : ℝ)⁻¹ * I) • real w.z - (2 ^ 80 : ℝ) • ‖real w.z‖⁻¹ • real w.z‖ ≤ 35 := by
    rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, ← abs_of_pos n0, ← abs_mul, abs_of_pos n0, sub_mul, mul_assoc (2 ^ 80),
      inv_mul_cancel₀ n0.ne', mul_one, abs_le]
    constructor <;> linarith [abs_le.1 l, abs_le.1 h, (abs_le.1 l).1, (abs_le.1 l).2, (abs_le.1 h).1, (abs_le.1 h).2]
  refine ⟨norm_smul_inv_norm Z0, (norm_sub_le_norm_sub_add_norm_sub _ (‖real w.z‖⁻¹ • real w.z) _).trans ?_⟩
  have e : at80 w.hat - ‖real w.z‖⁻¹ • real w.z = (2 ^ 80 : ℝ)⁻¹ • (real w.hat - (2 ^ 80 : ℝ) • ‖real w.z‖⁻¹ • real w.z) := by
    rw [smul_sub, inv_smul_smul₀ (by positivity), at80]
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add f k))
    (by positivity)) d').trans (by norm_num)

theorem hat_near {u : Fin 128 → ℝ} {p : Fin 129 → ℝ × ℝ} (hu : u ∈ cube 128) (big : ∃ j, 1 / 2 ≤ u j) (hp : ∀ j, InRing (cell (p j))) :
    let a := dirOf (gaps (sorted u)) fun j => unitDir (p j)
    ‖a‖ = 1 ∧ ‖at80 (wordsOf (fun j => ⌊2 ^ 192 * u j⌋) fun j => cell (p j)).hat - a‖ ≤ 2⁻¹ ^ 72 := by
  intro a
  set w := wordsOf (fun j => ⌊2 ^ 192 * u j⌋) fun j => cell (p j)
  let S : Fin 130 → ℝ := Fin.cons 0 (Fin.snoc (α := fun _ => ℝ) (sorted u) 1)
  have mono := Tuple.monotone_sort u
  have g0 : ∀ j, 0 ≤ gaps (sorted u) j := gaps_nonneg mono fun i => hu _ trivial
  have gs : ∀ j, gaps (sorted u) j = S j.succ - S j.castSucc := fun j => rfl
  have tot : ∑ j, gaps (sorted u) j = 1 := (sum_diff _).trans (Fin.snoc_last ..)
  have s : ∀ k, w.s k = ⌊2 ^ 192 * S k⌋ := fun k => by
    have e : (fun j => ⌊2 ^ 192 * u j⌋) ∘ Tuple.sort u = sorted fun j => ⌊2 ^ 192 * u j⌋ :=
      sorted_eq fun i j l => Int.floor_le_floor (mul_le_mul_of_nonneg_left (mono l) (by positivity))
    refine Fin.cases (by simp [w, wordsOf, S]) (fun k => ?_) k
    simp only [w, wordsOf, S, Fin.cons_succ]
    refine Fin.lastCases (by
      simp only [Fin.snoc_last, mul_one]; exact (Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩).symm)
      (fun k => ?_) k
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact (congrFun e k).symm
  have top : 1 / 2 ≤ S 128 := by
    obtain ⟨j, hj⟩ := big
    have : S 128 = sorted u (Fin.last 127) := Fin.snoc_castSucc (α := fun _ => ℝ) 1 (sorted u) (Fin.last 127)
    rw [this]
    exact hj.trans ((congrArg u ((Tuple.sort u).apply_symm_apply j)).symm.trans_le (mono (Fin.le_last _)))
  have s129 : S 129 = 1 := Fin.snoc_last (α := fun _ => ℝ) 1 (sorted u)
  have w129 : w.s 129 = 2 ^ 192 := by
    rw [s, s129, mul_one]; exact Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  have kept : w.Kept := by
    refine ⟨⟨?_, rfl, w129, ?_⟩, hp, ⟨le_rfl, by norm_num [w, wordsOf]⟩, ⟨le_rfl, by norm_num [w, wordsOf]⟩,
      ⟨le_rfl, by norm_num [w, wordsOf]⟩, le_rfl, by norm_num [w, wordsOf]⟩
    · refine Fin.monotone_iff_le_succ.2 fun j => ?_
      rw [s, s]; exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (sub_nonneg.1 (gs j ▸ g0 j)) (by positivity))
    · have : 2 ^ 191 ≤ w.s 128 := by rw [s]; exact Int.le_floor.2 (by push_cast; linarith)
      omega
  set Z := point (gaps (sorted u)) fun j => unitDir (p j)
  have pos : ∀ j, 0 < (p j).1 ^ 2 + (p j).2 ^ 2 := fun j => lt_of_lt_of_le (by norm_num) (sub_ring (hp j)).1
  have Z1 : 0.7 ≤ ‖Z‖ := by
    have a := norm_point (c := fun j => unitDir (p j)) g0 fun j => by
      simp only [unitDir, div_pow, sq_sqrt (pos j).le, ← add_div, div_self (pos j).ne']
    have b := Fin.sum_univ_castSucc (gaps (sorted u))
    have c : gaps (sorted u) (Fin.last 128) = S 129 - S 128 := rfl
    exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
  have z : ‖real w.z - (2 ^ 80 : ℝ) • Z‖ ≤ 17 * 1.001 := by
    refine (norm_le_coords (by norm_num) fun i => ?_).trans (mul_le_mul_of_nonneg_right root257 (by norm_num))
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, show real w.z i = w.z i from rfl]
    have key : ∀ (j : Fin 129) (c : ℤ) (C : ℝ), c = ⌊2 ^ 104 * C⌋ → C ^ 2 ≤ (p j).1 ^ 2 + (p j).2 ^ 2 →
        |(w.scaled j c : ℝ) - 2 ^ 80 * (√(gaps (sorted u) j) * (C / √((p j).1 ^ 2 + (p j).2 ^ 2)))| ≤ 1.001 := fun j c C h1 h2 => by
      refine scaled_near (sub_nonneg.2 (kept.sorted.1 j.castSucc_lt_succ.le)) (g0 j)
        ((single_le_sum (fun j _ => g0 j) (mem_univ j)).trans_eq tot) ?_ (hp j) h1 h2
      rw [s, s, gs, abs_le]; push_cast
      constructor <;> linarith [Int.floor_le (2 ^ 192 * S j.succ), Int.lt_floor_add_one (2 ^ 192 * S j.succ),
        Int.floor_le (2 ^ 192 * S j.castSucc), Int.lt_floor_add_one (2 ^ 192 * S j.castSucc)]
    simp only [Squares.Words.z, Z, point]
    split_ifs
    exacts [key _ _ _ rfl (le_add_of_nonneg_right (sq_nonneg _)), key _ _ _ rfl (le_add_of_nonneg_left (sq_nonneg _))]
  exact hat_of kept Z1 z

end Pingo.Scores.Fixed
