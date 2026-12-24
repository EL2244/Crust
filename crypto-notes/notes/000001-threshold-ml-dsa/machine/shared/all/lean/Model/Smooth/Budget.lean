import Model.Smooth.Chain
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 2000
set_option maxRecDepth 100000
namespace Sm.Gauss
open Lean.Grind Std Sig
attribute [local instance] Semiring.natCast Ring.intCast

/-- specs/moulin-signing.md, section 2.1: a_1 = 1, a_2 = 6 and a_{i+1} = 7a_i − a_{i−1}; aa i = (a_{i+1}, a_{i+2}). -/
def aa : Nat → Nat × Nat
  | 0 => (1, 6)
  | i + 1 => ((aa i).2, 7 * (aa i).2 - (aa i).1)
/-- The weights a_n, …, a_2 of Chain(n), last first. -/
def plain : Nat → List Nat
  | 0 => []
  | 1 => []
  | n + 2 => (aa (n + 1)).1 :: plain (n + 1)
/-- Chain(n; a). -/
def chainA (n a : Nat) : List Nat := a :: plain n
def setDither (part : Nat) : List Nat := if part = 0 then chainA 20 (715 * 2 ^ 44) else chainA 19 (925 * 2 ^ 41)

/-- (n_0, mantissa, shift) for f = 1, …, 63. -/
def tab0 : List (Nat × Nat × Nat) := [(20, 854, 43), (20, 539, 43), (20, 533, 42), (19, 717, 43), (19, 653, 43), (19, 603, 43), (19, 563, 43), (19, 530, 43), (19, 1002, 42), (19, 953, 42), (19, 910, 42), (19, 872, 42), (19, 838, 42), (19, 808, 42), (19, 780, 42), (19, 755, 42), (19, 732, 42), (19, 710, 42), (19, 691, 42), (19, 672, 42), (19, 655, 42), (19, 639, 42), (19, 624, 42), (19, 610, 42), (19, 596, 42), (19, 584, 42), (19, 571, 42), (19, 560, 42), (19, 549, 42), (19, 539, 42), (19, 529, 42), (19, 519, 42), (19, 1020, 41), (19, 1002, 41), (19, 985, 41), (19, 969, 41), (19, 954, 41), (19, 938, 41), (19, 924, 41), (19, 910, 41), (19, 896, 41), (19, 883, 41), (19, 871, 41), (19, 858, 41), (19, 846, 41), (19, 835, 41), (19, 824, 41), (19, 813, 41), (19, 802, 41), (19, 792, 41), (19, 781, 41), (19, 772, 41), (19, 762, 41), (19, 753, 41), (19, 744, 41), (19, 735, 41), (19, 726, 41), (19, 717, 41), (19, 709, 41), (19, 701, 41), (19, 693, 41), (19, 685, 41), (19, 677, 41)]
def tab1 : List (Nat × Nat × Nat) := [(19, 573, 41), (19, 780, 40), (19, 1012, 39), (19, 847, 38), (18, 829, 40), (18, 766, 40), (18, 715, 40), (18, 673, 40), (18, 637, 40), (18, 606, 40), (18, 579, 40), (18, 555, 40), (18, 534, 40), (18, 515, 40), (18, 994, 39), (18, 962, 39), (18, 933, 39), (18, 906, 39), (18, 882, 39), (18, 858, 39), (18, 837, 39), (18, 817, 39), (18, 798, 39), (18, 780, 39), (18, 763, 39), (18, 747, 39), (18, 732, 39), (18, 718, 39), (18, 704, 39), (18, 691, 39), (18, 678, 39), (18, 667, 39), (18, 655, 39), (18, 644, 39), (18, 634, 39), (18, 624, 39), (18, 614, 39), (18, 605, 39), (18, 596, 39), (18, 587, 39), (18, 578, 39), (18, 570, 39), (18, 562, 39), (18, 555, 39), (18, 547, 39), (18, 540, 39), (18, 533, 39), (18, 526, 39), (18, 520, 39), (18, 513, 39), (18, 1014, 38), (18, 1002, 38), (18, 990, 38), (18, 978, 38), (18, 967, 38), (18, 956, 38), (18, 945, 38), (18, 935, 38), (18, 924, 38), (18, 914, 38), (18, 905, 38), (18, 895, 38), (18, 885, 38)]
def entry (f part : Nat) : Nat × Nat × Nat := (if part = 0 then tab0 else tab1).getD (f - 1) (0, 0, 0)
def dith (f part : Nat) : List Nat := chainA (entry f part).1 ((entry f part).2.1 * 2 ^ (entry f part).2.2)

def Rule (f part : Nat) : Prop :=
  let sqf := (sq (setDither part) + f) / (f + 1)
  let n := (entry f part).1
  let m := (entry f part).2.1
  let sh := (entry f part).2.2
  let rest := sqf - sq (plain n)
  1 ≤ n ∧ n ≤ 20 ∧ sq (plain n) ≤ sqf ∧ (n = 20 ∨ sqf < sq (plain (n + 1))) ∧ 0 < rest ∧
    sh + 10 = (rest.log2 + 2) / 2 ∧ rest ≤ (m * 2 ^ sh) ^ 2 ∧ ((m - 1) * 2 ^ sh) ^ 2 < rest
instance (f part : Nat) : Decidable (Rule f part) := by unfold Rule; infer_instance

def steps : List Nat → Bool
  | [] => true
  | a :: ws => decide (19258 ^ 2 * 100 * sq (a :: ws) < 17424 * 10 ^ 8 * sq ws) && steps ws

theorem dithers_ok : ∀ f, f < 63 → ∀ part, part < 2 → Rule (f + 1) part ∧
    (dith (f + 1) part).length + 1 ≤ 21 ∧ supp (dith (f + 1) part) < 2 ^ 18 * 16476570255361 ∧
    (entry (f + 1) part).2.1 * 2 ^ (entry (f + 1) part).2.2 ≤ (aa (entry (f + 1) part).1).1 ∧
    steps (dith (f + 1) part) = true ∧
    sq (setDither part) + 2 ^ 84 ≤ (f + 2) * sq (dith (f + 1) part) ∧
    (2 * (f + 1) + 1) * sq (dith (f + 1) part) < 2 * sq (setDither part) := by decide +kernel

def S' : Nat := 2 ^ 330
def eH (a b : Nat) : Nat := negHi S' 40 (197392088 * a) (10000000 * b)
def epsHi (a b : Nat) : Nat := 2 * eH a b * 2 ^ 300 / (S' - eH a b) + 1
def xc : List Nat → Nat
  | [] => 66510513544 * 2 ^ 160
  | a :: ws => 66510513544 * 2 ^ 160 + xc ws + epsHi (17424 * sq ws) (100 * sq (a :: ws))
def okc : List Nat → Bool
  | [] => true
  | a :: ws => decide (100 * sq (a :: ws) ≤ 17424 * sq ws) &&
      decide (eH (17424 * sq ws) (100 * sq (a :: ws)) < S') && okc ws
def xs (ws : List Nat) (n : Nat) : Nat := (n + 1) * xc ws + n * epsHi 87 1
theorem ok_all : (∀ f, f < 63 → okc (dith (f + 1) 0) = true ∧ okc (dith (f + 1) 1) = true) ∧ eH 87 1 < S' := by
  decide +kernel
theorem eH16 : eH 16 1 < S' ∧ epsHi 16 1 = 1 := by decide +kernel
attribute [local irreducible] S' eH epsHi sumTo
section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def u : K := ((2 ^ 300 : Nat) : K)⁻¹
theorem u_pos : (0 : K) < u := inv_pos' _ (Nat.two_pow_pos 300)

variable {E G eps : K → K} (hE : IsExp E) (hP : Poisson E G eps)
include hE hP

theorem eps_bound0 (a b : Nat) (hb : 0 < b) (h1 : b ≤ a) (h2 : a ≤ 16 * b) (h3 : eH a b < S') :
    eps ((a : K) / (b : K)) ≤ (epsHi a b : K) * u := by
  have bp : (0 : K) < (b : K) := cast_pos hb
  have ib := inv_pos' (K := K) b hb
  have mb := mul_inv' (K := K) b hb
  have t1 : (1 : K) ≤ (a : K) / (b : K) := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (K := K) h1) (c := (b : K)⁻¹) (by grind)
    rw [Field.div_eq_mul_inv]; grind
  have t16 : (a : K) / (b : K) ≤ 16 := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (K := K) h2) (c := (b : K)⁻¹) (by grind)
    rw [cast_mul, cast_ofNat 16] at this
    rw [Field.div_eq_mul_inv]; grind
  have le := hP.eps_le _ t1 t16
  have e0 := hP.eps_nonneg ((a : K) / (b : K)) (by grind)
  have Sp : 0 < S' := by omega
  have en := (enc_neg hE (S := S') (k := 40) (a := 197392088 * a) (b := 10000000 * b) Sp (by omega) (by omega)).2
  have ee : ((197392088 * a : Nat) : K) / ((10000000 * b : Nat) : K)
      = ((197392088 : Nat) : K) / ((10000000 : Nat) : K) * ((a : K) / (b : K)) := by
    rw [cast_mul, cast_mul]
    simp only [Field.div_eq_mul_inv, Field.inv_mul]; grind
  rw [ee] at en
  have hh : negHi S' 40 (197392088 * a) (10000000 * b) = eH a b := by unfold eH; rfl
  rw [hh] at en
  have dv := le_div_succ (K := K) (2 * eH a b * 2 ^ 300) (S' - eH a b) (by omega)
  have hq : 2 * eH a b * 2 ^ 300 / (S' - eH a b) + 1 = epsHi a b := by unfold epsHi; rfl
  rw [hq, cast_sub (Nat.le_of_lt h3), cast_mul, cast_mul, cast_ofNat 2] at dv
  have lt := cast_lt (K := K) h3
  have Sp' : (0 : K) < (S' : K) := cast_pos Sp
  have mu := mul_inv' (K := K) _ (Nat.two_pow_pos 300)
  have up := u_pos (K := K)
  unfold u at *
  generalize E (-(((197392088 : Nat) : K) / ((10000000 : Nat) : K) * ((a : K) / (b : K)))) = e at *
  generalize eps ((a : K) / (b : K)) = x at *
  generalize ((eH a b : Nat) : K) = h at *
  generalize ((S' : Nat) : K) = s at *
  generalize ((epsHi a b : Nat) : K) = y at *
  generalize ((2 ^ 300 : Nat) : K)⁻¹ = j at *
  generalize ((2 ^ 300 : Nat) : K) = t at *
  have k1 := OrderedRing.mul_le_mul_of_nonneg_left le (c := s) (by grind)
  have k2 := OrderedRing.mul_le_mul_of_nonneg_left en e0
  have k3 : x * (s - h) ≤ 2 * h := by grind
  have k4 := OrderedRing.mul_le_mul_of_nonneg_right dv (c := j) (by grind)
  have k5 : 2 * h * t * j = 2 * h := by grind
  have k6 : y * (s - h) * j = y * j * (s - h) := by grind
  rw [k5, k6] at k4
  exact le_of_mul_le_mul_pos (Std.le_trans k3 k4) (by grind)

theorem eps_bound (a b : Nat) (hb : 0 < b) (h1 : b ≤ a) (_h2 : a ≤ 200 * b) (h3 : eH a b < S') :
    eps ((a : K) / (b : K)) ≤ (epsHi a b : K) * u := by
  rcases Nat.le_total a (16 * b) with h | h
  · exact eps_bound0 hE hP a b hb h1 h h3
  · have ib := inv_pos' (K := K) b hb
    have mb := mul_inv' (K := K) b hb
    have t16 : ((16 : Nat) : K) / ((1 : Nat) : K) ≤ (a : K) / (b : K) := by
      have := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (K := K) h) (c := (b : K)⁻¹) (by grind)
      rw [cast_mul, cast_ofNat 16] at this
      rw [cast_ofNat 16, cast_one, Field.div_eq_mul_inv (a : K)]; grind
    have e1 := hP.eps_anti _ _ (by rw [cast_ofNat 16, cast_one]; grind) t16
    have e2 := eps_bound0 hE hP 16 1 (by omega) (by omega) (by omega) eH16.1
    have e3 : epsHi 16 1 ≤ epsHi a b := by rw [eH16.2]; unfold epsHi; exact Nat.le_add_left 1 _
    have e4 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (K := K) e3) (c := u) (by have := u_pos (K := K); grind)
    exact Std.le_trans e1 (Std.le_trans e2 e4)

theorem Ft_le : (Ft : K) ≤ E (((66510513544 * 2 ^ 160 : Nat) : K) * u) := by
  refine Std.le_trans ?_ (hE.low _)
  have m1 := mul_inv' (K := K) _ (Nat.two_pow_pos 140)
  have m3 := mul_inv' (K := K) _ (Nat.two_pow_pos 300)
  have d : ((2 ^ 300 : Nat) : K) = ((2 ^ 160 : Nat) : K) * ((2 ^ 140 : Nat) : K) := by rw [← cast_mul, ← Nat.pow_add]
  unfold Ft u
  rw [cast_add, cast_mul]
  generalize ((2 ^ 300 : Nat) : K)⁻¹ = j3 at *
  generalize ((2 ^ 140 : Nat) : K)⁻¹ = j1 at *
  generalize ((2 ^ 300 : Nat) : K) = t3 at *
  generalize ((2 ^ 140 : Nat) : K) = t1 at *
  generalize ((2 ^ 160 : Nat) : K) = t6 at *
  generalize ((66510513544 : Nat) : K) = c at *
  have h1 : j1 = t6 * j3 := by grind
  have h2 : (t1 + c) * j1 = 1 + c * t6 * j3 := by grind
  rw [h2]; exact Std.le_refl _

theorem join {x y z a b c : K} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hx : x ≤ E a) (hy : y ≤ E b) (hz : z ≤ c) :
    x * y * (1 + z) ≤ E (a + b + c) := by
  rw [hE.add, hE.add]
  have := hE.low c
  exact mul_le_mul4 (mul_le_mul4 hx hy x0 y0) (by grind) (OrderedRing.mul_nonneg x0 y0) (by grind)

theorem fac_le (ws : List Nat) (h : okc ws = true) : fac eps ws ≤ E ((xc ws : K) * u) := by
  induction ws with
  | nil => exact Ft_le hE hP
  | cons a ws ih =>
    simp only [okc, Bool.and_eq_true, decide_eq_true_eq] at h
    have p1 := sq_pos ws
    have p2 := sq_pos (a :: ws)
    have p3 : sq ws ≤ sq (a :: ws) := by simp only [sq]; omega
    have eb := eps_bound hE hP (17424 * sq ws) (100 * sq (a :: ws)) (by omega) h.1.1 (by omega) h.1.2
    have et : (s2 * var ws / var (a :: ws) : K) = ((17424 * sq ws : Nat) : K) / ((100 * sq (a :: ws) : Nat) : K) := by
      have := Field.mul_inv_cancel (a := (s2 : K)) (by have := s2_pos (K := K); grind)
      have e : (s2 : K) = ((17424 : Nat) : K) * ((100 : Nat) : K)⁻¹ := Field.div_eq_mul_inv _ _
      unfold var
      rw [cast_mul, cast_mul]
      simp only [Field.div_eq_mul_inv, Field.inv_mul]
      generalize (s2 : K)⁻¹ = js at *
      grind
    have f := Ft_pos hE hP
    have g := fac_pos hE hP ws
    have z := hP.eps_nonneg _ (tau_pos hE hP s2_pos (var_pos ws) (var_pos (a :: ws)))
    have := join hE hP (by grind) (by grind) z (Ft_le hE hP) (ih h.2) (et ▸ eb)
    simp only [fac, xc]
    rw [cast_add, cast_add, Semiring.right_distrib, Semiring.right_distrib]
    exact this

theorem facSum_le (ws : List Nat) (h : okc ws = true) (n : Nat) : facSum eps ws n ≤ E ((xs ws n : K) * u) := by
  induction n with
  | zero => simpa only [xs, facSum, Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero] using fac_le hE hP ws h
  | succ n ih =>
    have eb := eps_bound hE hP 87 1 (by omega) (by omega) (by omega) ok_all.2
    have v := var_pos (K := K) ws
    have tp := tau_pos hE hP (var_pos ws) (nvar_pos hE hP n ws) (nvar_pos hE hP (n + 1) ws)
    have big : ((87 : Nat) : K) / ((1 : Nat) : K)
        ≤ var ws * (((n + 1 : Nat) : K) * var ws) / (((n + 2 : Nat) : K) * var ws) := by
      have w := nvar_pos hE hP (n + 1) ws
      have mw := Field.mul_inv_cancel (a := ((n + 1 + 1 : Nat) : K) * var ws) (by grind)
      have v1 : (174 : K) ≤ var ws := by
        have a := OrderedRing.mul_le_mul_of_nonneg_left (cast_le (K := K) (sq_pos ws)) (c := s2)
          (by have := s2_pos (K := K); grind)
        have b : (174 : K) ≤ s2 := by unfold s2; rw [cast_ofNat 17424, cast_ofNat 100]; grind
        rw [cast_one] at a; unfold var; grind
      have n0 := cast_nonneg (K := K) n
      apply le_of_mul_le_mul_pos _ w
      have c1 : ((n + 1 : Nat) : K) = (n : K) + 1 := by rw [cast_add, cast_one]
      have c2 : ((n + 1 + 1 : Nat) : K) = (n : K) + 2 := by rw [cast_add, c1, cast_one]; grind
      rw [Field.div_eq_mul_inv (var ws * _), show n + 2 = n + 1 + 1 by omega, cast_ofNat 87, cast_one]
      have e : var ws * (((n + 1 : Nat) : K) * var ws) * (((n + 1 + 1 : Nat) : K) * var ws)⁻¹
          * (((n + 1 + 1 : Nat) : K) * var ws) = var ws * (((n + 1 : Nat) : K) * var ws) := by grind
      rw [e, c1, c2]
      have k1 := OrderedRing.mul_le_mul_of_nonneg_right v1 (c := ((n : K) + 1) * var ws)
        (OrderedRing.mul_nonneg (by grind) (by grind))
      have k2 := OrderedRing.mul_nonneg n0 (show (0 : K) ≤ var ws by grind)
      grind
    have ea := hP.eps_anti _ _ (by rw [cast_ofNat 87, cast_one]; grind) big
    have f := fac_pos hE hP ws
    have g := facSum_pos hE hP ws n
    have := join hE hP (by grind) (by grind) (hP.eps_nonneg _ tp) (fac_le hE hP ws h) ih (Std.le_trans ea eb)
    have e : xs ws (n + 1) = xc ws + xs ws n + epsHi 87 1 := by unfold xs; grind
    rw [e, cast_add (xc ws + xs ws n), cast_add (xc ws), Semiring.right_distrib, Semiring.right_distrib]
    exact this

theorem honest_dithers_le (f part : Nat) (h1 : 1 ≤ f) (h2 : f ≤ 63) (hp : part < 2) (y : Int) :
    sumLaw (dith f part) f y ≤ E ((xs (dith f part) f : K) * u)
      * D E G eps (((f + 1 : Nat) : K) * var (dith f part)) y := by
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
  have ok : okc (dith (j + 1) part) = true := by
    have := ok_all.1 j (by omega)
    rcases (by omega : part = 0 ∨ part = 1) with rfl | rfl
    · exact this.1
    · exact this.2
  have d := D_pos hE hP (nvar_pos hE hP (j + 1) (dith (j + 1) part)) y
  exact Std.le_trans (sum_le hE hP _ _ y).2
    (OrderedRing.mul_le_mul_of_nonneg_right (facSum_le hE hP _ ok _) (by grind))

end
end Sm.Gauss
