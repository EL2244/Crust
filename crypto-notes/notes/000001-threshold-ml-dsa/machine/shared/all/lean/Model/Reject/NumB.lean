import Model.Reject.NumA
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Num
variable {n k : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ}

def selR (R m : Nat) : Bool := !(m % 2 == 0 && decide (m / 2 < R))
noncomputable def partR (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (k R T : Nat) (y : Nat → ℝ) : ℝ :=
  sumTo T (fun m => if selR R m then piece n U c k m y else 0)

theorem two120 : (0 : ℝ) < 2 ^ 120 := two_pos' 120
theorem eh_nonneg (c : Nat → ℝ) (j : Nat) : 0 ≤ e2 c (2 * j) := e2_nonneg c _
theorem pow120 (k : Nat) : ((2 ^ (120 * k) : Nat) : ℝ) = ((2 : ℝ) ^ 120) ^ k := by
  rw [cast_pow, Noise.cast_lit 2, Noise.pow_mul']
theorem total_le {e : Nat → ℝ} (h0 : ∀ d, 0 ≤ e d) {Q : ℝ} (h : ∀ L, sumTo L e * 2 ^ 120 ≤ Q) (k T : Nat) :
    sumTo T (cp e k) * ((2 : ℝ) ^ 120) ^ k ≤ Q ^ k := by
  have t := two120
  have d : Q / 2 ^ 120 * 2 ^ 120 = Q := Field.div_mul_cancel (by grind)
  have a := cp_total h0 (s := Q / 2 ^ 120) (fun L => Noise.le_of_mul_le t (by have := h L; grind)) k T
  have b := mul_le_right (pow_nonneg' (Std.le_of_lt t) k) a
  rwa [← CommSemiring.mul_pow, d] at b

noncomputable def Kg (ν m : Nat) : ℝ := ((dfact (min ((m + 1) / 2) 66) : Nat) : ℝ) / ((ν ^ min ((m + 1) / 2) 66 : Nat) : ℝ)
theorem Kg_nonneg (ν m : Nat) : 0 ≤ Kg ν m := div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
theorem kap_Kg {A : Nat → Nat → ℝ} {x : ℝ} (hA : Orth n k A) (hx : Rows n k A x) {ν : Nat} (hν : 0 < ν)
    (hxν : x * (ν : ℝ) ≤ 1) (m : Nat) : KapAt n k A m (fun _ => Kg ν m) := by
  unfold Kg
  by_cases c : (m + 1) / 2 ≤ 66
  · rw [Nat.min_eq_left c]; exact kap_gauss hA hx hν hxν m
  · rw [Nat.min_eq_right (by omega)]
    exact (kap_gauss hA hx hν hxν 132).from hA (by omega)
theorem Kg_mul {ν : Nat} (hν : 0 < ν) {j : Nat} (hj : j ≤ 66) :
    Kg ν (2 * j) * ((ν ^ 66 : Nat) : ℝ) = ((dfact j * ν ^ (66 - j) : Nat) : ℝ) := by
  have p : ((ν ^ j : Nat) : ℝ) ≠ 0 := Noise.cast_ne (Nat.pow_pos hν)
  rw [Kg, show (2 * j + 1) / 2 = j by omega, Nat.min_eq_left hj, show ν ^ 66 = ν ^ j * ν ^ (66 - j) by
    rw [← Nat.pow_add]; congr 1; omega, Noise.cast_mul, Noise.cast_mul]
  grind

def sGl (ν k R : Nat) (l : List Nat) : Nat :=
  sumTo 66 (fun j => if R ≤ j then dfact j * ν ^ (66 - j) * l.getD j 0 else 0) + dfact 66 * CHI ^ k
noncomputable def okG (n k R b : Nat) : Bool :=
  Nat.ble (n ^ (2 * k) * sGl (n / k) k R (cpN eH k) * 2 ^ 400) (b * b * (fact k * fact k) * ((n / k) ^ 66 * 2 ^ (120 * k)))

theorem sumG_le (hc : Coef c) {ν : Nat} (hν : 0 < ν) (k R T : Nat) :
    sumTo T (fun m => if selR R m then Kg ν m * cp (e2 c) k m else 0) * ((ν ^ 66 * 2 ^ (120 * k) : Nat) : ℝ)
      ≤ ((sGl ν k R (cpN eH k) : Nat) : ℝ) := by
  have g0 : ∀ m, 0 ≤ (if selR R m then Kg ν m else 0) := fun m => by
    split
    · exact Kg_nonneg ν m
    · exact Std.le_refl _
  have cn := fun j => cp_nonneg (eh_nonneg c) k j
  have a := sum_half (e2_nonneg c) (e2_odd hc) k T g0
  have b := sum_len (f := fun j => (if selR R (2 * j) then Kg ν (2 * j) else 0) * cp (fun i => e2 c (2 * i)) k j)
    (fun j => mul_nonneg' (g0 _) (cn j)) (show T ≤ 66 + T by omega)
  rw [sumTo_split] at b
  have S0 := pow_nonneg' (Std.le_of_lt two120) k
  have v0 := Noise.cast_nonneg (K := ℝ) (ν ^ 66)
  have l1 := sumTo_le (n := 66) (f := fun j => (if selR R (2 * j) then Kg ν (2 * j) else 0) * cp (fun i => e2 c (2 * i)) k j
      * (((ν ^ 66 : Nat) : ℝ) * ((2 : ℝ) ^ 120) ^ k))
    (g := fun j => ((if R ≤ j then dfact j * ν ^ (66 - j) * (cpN eH k).getD j 0 else 0 : Nat) : ℝ)) (fun j hj => by
      by_cases h : R ≤ j
      · have u := cp_list (eh_nonneg c) (Std.le_of_lt two120) hc.le k j (by omega)
        have w := mul_le_left (Noise.cast_nonneg (K := ℝ) (dfact j * ν ^ (66 - j))) u
        rw [if_pos h, if_pos (by simp [selR]; omega), Noise.cast_mul (dfact j * ν ^ (66 - j)), ← Kg_mul hν (by omega)]
        rw [← Kg_mul hν (by omega), at'] at w
        grind
      · rw [if_neg h, if_neg (by simp [selR]; omega), Noise.cast_zero]; grind)
  have l2 := sumTo_le (n := T) (f := fun j => (if selR R (2 * (66 + j)) then Kg ν (2 * (66 + j)) else 0)
      * cp (fun i => e2 c (2 * i)) k (66 + j)) (g := fun j => Kg ν (2 * 66) * cp (fun i => e2 c (2 * i)) k (66 + j)) (fun j _ => by
      refine mul_le_right (cn _) ?_
      split
      · rw [Kg, Kg, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; exact Std.le_refl _
      · exact Kg_nonneg _ _)
  have t := total_le (eh_nonneg c) hc.tot k (66 + T)
  have t0 := sumTo_nonneg (n := 66) (f := cp (fun i => e2 c (2 * i)) k) (fun j _ => cn j)
  have t1 := mul_nonneg' t0 S0
  have kk := Kg_mul hν (j := 66) (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at kk
  rw [sumTo_split] at t
  rw [sumTo_mul_left] at l2
  rw [sumTo_mul_right] at l1
  have l3 := mul_le_right (mul_nonneg' v0 S0) l2
  have l4 := mul_le_left (Noise.cast_nonneg (K := ℝ) (dfact 66))
    (show sumTo T (fun i => cp (fun i => e2 c (2 * i)) k (66 + i)) * ((2 : ℝ) ^ 120) ^ k ≤ (CHI : ℝ) ^ k by grind)
  have l5 := mul_le_right (mul_nonneg' v0 S0) (Std.le_trans a b)
  rw [sGl, Noise.cast_add, cast_sumTo, Noise.cast_mul (dfact 66), cast_pow CHI, Noise.cast_mul (ν ^ 66), pow120,
    sumTo_congr (g := fun m => (if selR R m then Kg ν m else 0) * cp (e2 c) k m) (fun m _ => by split <;> grind)]
  rw [← kk] at l4 ⊢
  generalize ((2 : ℝ) ^ 120) ^ k = S at *
  generalize ((ν ^ 66 : Nat) : ℝ) = v at *
  grind

theorem normG (h : Hada n U) (hc : Coef c) (g : GSeq) {R b : Nat} (hk : 0 < k) (hkn : k ≤ n) (ok : okG n k R b = true) (T : Nat) :
    NormEv g n 1 (fun _ => partR n U c k R T) ((b : ℝ) / 2 ^ 200) := by
  have hν : 0 < n / k := Nat.div_pos hkn hk
  exact (normEv_sel h g k T (selR R) (Kg (n / k)) (fun J hJ m => kap_Kg (orth_UJ h hJ) (rows_UJ h hJ) hν (nu_ok h.1) m)
    (aOf_nonneg n k b 200) (sq_of_check h.1 (Nat.mul_pos (Nat.pow_pos hν) (Nat.two_pow_pos _)) (sumG_le hc hν k R T) ok)).mono
    (choose_aOf h.1 k b 200)

noncomputable def horner (u v : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun e _ ih => Nat.add e (Nat.succ (Nat.div (Nat.mul ih u) v))) l
theorem horner_ge {u v : Nat} (hv : 0 < v) {z : ℝ} (hz0 : 0 ≤ z) (hz : z * (v : ℝ) = (u : ℝ)) (l : List Nat) :
    sumTo l.length (fun d => at' l d * z ^ d) ≤ ((horner u v l : Nat) : ℝ) := by
  induction l with
  | nil => rw [List.length_nil, sumTo_zero]; exact Noise.cast_nonneg _
  | cons e l ih =>
    have p := Noise.cast_pos (K := ℝ) hv
    have a := Noise.le_div_succ_mul_cast (K := ℝ) (horner u v l * u) hv
    have b := mul_le_left hz0 ih
    rw [show horner u v (e :: l) = e + (horner u v l * u / v + 1) from rfl, Noise.cast_add, List.length_cons, sumTo_succ',
      sumTo_congr (g := fun d => z * (at' l d * z ^ d)) (fun d _ => by
        rw [Semiring.pow_succ, show at' (e :: l) (d + 1) = at' l d from rfl]; grind), sumTo_mul_left, Semiring.pow_zero,
      show at' (e :: l) 0 = (e : ℝ) from rfl]
    rw [Noise.cast_mul, ← hz] at a
    have := Noise.le_of_mul_le p (show (v : ℝ) * (z * ((horner u v l : Nat) : ℝ)) ≤ v * ((horner u v l * u / v + 1 : Nat) : ℝ) by grind)
    grind

def eE : List Nat := eH.take 31 ++ [RESTN]
theorem eE_spec : eE.length = 32 ∧ eE.getD 31 0 = RESTN ∧ ∀ d, d < 31 → eE.getD d 0 = eH.getD d 0 := by decide +kernel

theorem major (hc : Coef c) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (L : Nat) :
    sumTo L (fun d => e2 c (2 * d) * z ^ d) * 2 ^ 120 ≤ sumTo eE.length (fun d => at' eE d * z ^ d) := by
  have a := sum_len (f := fun d => e2 c (2 * d) * z ^ d) (fun d => mul_nonneg' (eh_nonneg c d) (pow_nonneg' h0 d))
    (show L ≤ 31 + L by omega)
  rw [sumTo_split] at a
  have b := sumTo_le (n := 31) (f := fun d => e2 c (2 * d) * z ^ d * 2 ^ 120) (g := fun d => at' eE d * z ^ d) (fun d hd => by
    have := mul_le_right (pow_nonneg' h0 d) (hc.le d (by omega))
    rw [at', eE_spec.2.2 d hd]; rw [at'] at this; grind)
  have d := sumTo_le (n := L) (f := fun i => e2 c (2 * (31 + i)) * z ^ (31 + i)) (g := fun i => e2 c (2 * (31 + i)) * z ^ 31)
    (fun i _ => mul_le_left (eh_nonneg c _) (by
      have := mul_le_left (pow_nonneg' h0 31) (pow_le_pow_left' h0 h1 i)
      rw [Semiring.one_pow] at this; rw [Semiring.pow_add]; grind))
  have r := mul_le_right (pow_nonneg' h0 31) (hc.rest L)
  have t := two120
  rw [sumTo_mul_right] at b d
  have a' := mul_le_right (Std.le_of_lt t) a
  have d' := mul_le_right (Std.le_of_lt t) d
  rw [eE_spec.1, sumTo_succ 31, at', eE_spec.2.1]
  generalize (2 : ℝ) ^ 120 = S at *
  generalize z ^ 31 = w at *
  grind

noncomputable def loopE (ν k : Nat) (l : List Nat) (f : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ acc => acc) (fun _ ih j C acc =>
    force (Nat.add (Nat.sub ν (Nat.mul 2 j)) (Nat.sub (Nat.mul 2 j) ν)) fun w =>
    force (Nat.add acc (Nat.mul C (Nat.pow (horner (Nat.mul w w) (Nat.mul ν ν) l) k))) fun acc' =>
    force (Nat.div (Nat.mul C (Nat.sub ν j)) (Nat.succ j)) fun C' => ih (Nat.succ j) C' acc') f
def wOf (ν j : Nat) : Nat := ν - 2 * j + (2 * j - ν)
theorem loopE_eq (ν k : Nat) (l : List Nat) : ∀ f j acc, ((loopE ν k l f j (choose ν j) acc : Nat) : ℝ)
    = (acc : ℝ) + sumTo f (fun t => (choose ν (j + t) : ℝ) * ((horner (wOf ν (j + t) * wOf ν (j + t)) (ν * ν) l : Nat) : ℝ) ^ k)
  | 0, j, acc => by rw [sumTo_zero]; show (acc : ℝ) = _; grind
  | f + 1, j, acc => by
    have e : choose ν j * (ν - j) / (j + 1) = choose ν (j + 1) := by
      rw [← UrnAux.ch_step, Nat.mul_div_cancel _ (by omega)]
    have s : loopE ν k l (f + 1) j (choose ν j) acc = loopE ν k l f (j + 1) (choose ν j * (ν - j) / (j + 1))
        (acc + choose ν j * horner (wOf ν j * wOf ν j) (ν * ν) l ^ k) := by
      show (force (Nat.add (Nat.sub ν (Nat.mul 2 j)) (Nat.sub (Nat.mul 2 j) ν)) fun w =>
        force (Nat.add acc (Nat.mul (choose ν j) (Nat.pow (horner (Nat.mul w w) (Nat.mul ν ν) l) k))) fun acc' =>
        force (Nat.div (Nat.mul (choose ν j) (Nat.sub ν j)) (Nat.succ j)) fun C' => loopE ν k l f (Nat.succ j) C' acc') = _
      simp only [force_eq]; rfl
    rw [s, e, loopE_eq ν k l f, sumTo_succ', Noise.cast_add, Noise.cast_mul, cast_pow,
      sumTo_congr (f := fun t => (choose ν (j + 1 + t) : ℝ) * ((horner (wOf ν (j + 1 + t) * wOf ν (j + 1 + t)) (ν * ν) l : Nat) : ℝ) ^ k)
        (g := fun t => (choose ν (j + (t + 1)) : ℝ) * ((horner (wOf ν (j + (t + 1)) * wOf ν (j + (t + 1))) (ν * ν) l : Nat) : ℝ) ^ k)
        (fun t _ => by rw [show j + 1 + t = j + (t + 1) by omega])]
    grind
noncomputable def okE (n k b : Nat) : Bool :=
  Nat.ble (n ^ (2 * k) * loopE (n / k) k eE (n / k + 1) 0 1 0 * 2 ^ 400) (b * b * (fact k * fact k) * (2 ^ (n / k) * 2 ^ (120 * k)))

noncomputable def Ku (ν m : Nat) : ℝ := ((urnN ν ((m + 1) / 2) : Nat) : ℝ) / ((2 ^ ν * ν ^ (2 * ((m + 1) / 2)) : Nat) : ℝ)
noncomputable def zOf (ν i : Nat) : ℝ := ((wOf ν i * wOf ν i : Nat) : ℝ) / ((ν * ν : Nat) : ℝ)
theorem wOf_sq (ν i : Nat) : ((wOf ν i * wOf ν i : Nat) : ℝ) = ((ν : ℝ) - 2 * (i : ℝ)) * ((ν : ℝ) - 2 * (i : ℝ)) := by
  rw [Noise.cast_mul, wOf]
  by_cases h : 2 * i ≤ ν
  · rw [show 2 * i - ν = 0 by omega, Nat.add_zero, Noise.cast_sub h, Noise.cast_mul, Noise.cast_lit 2]
  · rw [show ν - 2 * i = 0 by omega, Nat.zero_add, Noise.cast_sub (by omega), Noise.cast_mul, Noise.cast_lit 2]; grind
theorem Ku_even {ν : Nat} (hν : 0 < ν) (j : Nat) :
    Ku ν (2 * j) * ((2 ^ ν : Nat) : ℝ) = sumTo (ν + 1) (fun i => (choose ν i : ℝ) * zOf ν i ^ j) := by
  have a := urnGo_eq ν j (ν + 1) 0
  rw [UrnAux.ch_zero] at a
  have p : (0 : ℝ) < ((ν * ν : Nat) : ℝ) ^ j := Noise.pow_pos' (Noise.cast_pos (Nat.mul_pos hν hν)) j
  have t : ((2 ^ ν : Nat) : ℝ) ≠ 0 := Noise.cast_ne (Nat.two_pow_pos ν)
  have e : sumTo (ν + 1) (fun i => (choose ν i : ℝ) * zOf ν i ^ j) * ((ν * ν : Nat) : ℝ) ^ j = ((urnN ν j : Nat) : ℝ) := by
    rw [urnN, a, ← sumTo_mul_right]
    refine sumTo_congr (fun i _ => ?_)
    have q : ((ν * ν : Nat) : ℝ) ≠ 0 := Noise.cast_ne (Nat.mul_pos hν hν)
    rw [Semiring.mul_assoc, ← CommSemiring.mul_pow, zOf, Field.div_mul_cancel q, wOf_sq, Nat.zero_add, Noise.pow_mul',
      Semiring.pow_two]
  rw [Ku, show (2 * j + 1) / 2 = j by omega, ← e, Noise.cast_mul (2 ^ ν), show ν ^ (2 * j) = (ν * ν) ^ j by
    rw [Nat.pow_mul, Nat.pow_two], cast_pow (ν * ν)]
  generalize ((ν * ν : Nat) : ℝ) ^ j = P at *
  have : P ≠ 0 := by grind
  grind

theorem sumE_le (hc : Coef c) {ν : Nat} (hν : 0 < ν) (k T : Nat) :
    sumTo T (fun m => if selR 0 m then Ku ν m * cp (e2 c) k m else 0) * ((2 ^ ν * 2 ^ (120 * k) : Nat) : ℝ)
      ≤ ((loopE ν k eE (ν + 1) 0 1 0 : Nat) : ℝ) := by
  have K0 : ∀ m, 0 ≤ Ku ν m := fun m => div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
  have a := sum_half (e2_nonneg c) (e2_odd hc) k T K0
  have S0 := pow_nonneg' (Std.le_of_lt two120) k
  have vp : (0 : ℝ) < ((ν * ν : Nat) : ℝ) := Noise.cast_pos (Nat.mul_pos hν hν)
  have l := loopE_eq ν k eE (ν + 1) 0 0
  rw [UrnAux.ch_zero, Noise.cast_zero] at l
  have b : sumTo T (fun j => Ku ν (2 * j) * cp (fun i => e2 c (2 * i)) k j) * ((2 ^ ν : Nat) : ℝ)
      = sumTo (ν + 1) (fun i => (choose ν i : ℝ) * sumTo T (cp (fun d => e2 c (2 * d) * zOf ν i ^ d) k)) := by
    rw [← sumTo_mul_right, sumTo_congr (g := fun j => sumTo (ν + 1) (fun i =>
      (choose ν i : ℝ) * cp (fun d => e2 c (2 * d) * zOf ν i ^ d) k j)) (fun j _ => by
        rw [show Ku ν (2 * j) * cp (fun i => e2 c (2 * i)) k j * ((2 ^ ν : Nat) : ℝ)
          = Ku ν (2 * j) * ((2 ^ ν : Nat) : ℝ) * cp (fun i => e2 c (2 * i)) k j by grind, Ku_even hν, ← sumTo_mul_right]
        exact sumTo_congr (fun i _ => by rw [← cp_scale]; grind)), sumTo_comm]
    exact sumTo_congr (fun i _ => sumTo_mul_left _ _ _)
  have d := sumTo_le (n := ν + 1)
    (f := fun i => (choose ν i : ℝ) * sumTo T (cp (fun d => e2 c (2 * d) * zOf ν i ^ d) k) * ((2 : ℝ) ^ 120) ^ k)
    (g := fun t => (choose ν (0 + t) : ℝ) * ((horner (wOf ν (0 + t) * wOf ν (0 + t)) (ν * ν) eE : Nat) : ℝ) ^ k) (fun i hi => by
      have z0 : 0 ≤ zOf ν i := div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
      have zm : zOf ν i * ((ν * ν : Nat) : ℝ) = ((wOf ν i * wOf ν i : Nat) : ℝ) := Field.div_mul_cancel (by grind)
      have z1 : zOf ν i ≤ 1 := by
        have w : wOf ν i ≤ ν := by unfold wOf; omega
        have := Noise.cast_le (K := ℝ) (Nat.mul_le_mul w w)
        exact Noise.le_of_mul_le vp (by grind)
      have := total_le (fun d => mul_nonneg' (eh_nonneg c d) (pow_nonneg' z0 d))
        (fun L => Std.le_trans (major hc z0 z1 L) (horner_ge (Nat.mul_pos hν hν) z0 zm eE)) k T
      rw [Nat.zero_add, Semiring.mul_assoc]
      exact mul_le_left (Noise.cast_nonneg _) this)
  rw [sumTo_mul_right, ← b] at d
  have f := mul_le_right (mul_nonneg' (Noise.cast_nonneg (K := ℝ) (2 ^ ν)) S0) a
  rw [l, Noise.cast_mul (2 ^ ν), pow120, sumTo_congr (g := fun m => Ku ν m * cp (e2 c) k m) (fun m _ => if_pos (by simp [selR]))]
  generalize ((2 : ℝ) ^ 120) ^ k = S at *
  generalize ((2 ^ ν : Nat) : ℝ) = v at *
  grind

theorem normE (h : Hada n U) (hc : Coef c) (g : GSeq) {b : Nat} (hk : 0 < k) (hkn : k ≤ n) (ok : okE n k b = true) (T : Nat) :
    NormEv g n 1 (fun _ => partR n U c k 0 T) ((b : ℝ) / 2 ^ 200) := by
  have hν : 0 < n / k := Nat.div_pos hkn hk
  exact (normEv_sel h g k T (selR 0) (Ku (n / k)) (fun J hJ m => kap_urn (orth_UJ h hJ) (rows_UJ h hJ) hν (nu_ok h.1) m)
    (aOf_nonneg n k b 200) (sq_of_check h.1 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (sumE_le hc hν k T) ok)).mono
    (choose_aOf h.1 k b 200)

end Num
end Rej
