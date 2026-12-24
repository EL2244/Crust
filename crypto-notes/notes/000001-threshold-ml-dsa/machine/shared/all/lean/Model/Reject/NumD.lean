import Model.Reject.NumB
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

set_option exponentiation.threshold 500
namespace Num
variable {n k : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ}

abbrev Ent := Nat × Nat × Nat × Nat
def okPl (n k r x : Nat) (p : Ent) : Bool :=
  Nat.ble 1 p.2.1 && Nat.ble ((dfact r * dfact r * x) ^ p.1 * muN k n (2 * p.1 * r) * (2 ^ p.2.2.1 * n ^ k) ^ (2 * p.1))
    (((p.2.1 - 1) * fact k) ^ (2 * p.1) * ((fact (2 * r) * 2 ^ (120 * k)) ^ p.1 * n ^ (2 * p.1 * r)))

theorem lowEv (h : Hada n U) (hc : Coef c) (g : GSeq) {r : Nat} (hr : r ≤ 65) {p : Ent} (hq : 0 < p.1)
    (ok : okPl n k r ((cpN eH k).getD r 0) p = true) :
    Ev (fun N => g.E n N (fun y => piece n U c k (2 * r) y ^ (2 * p.1)) ≤ ((p.2.1 : ℝ) / 2 ^ p.2.2.1) ^ (2 * p.1)) := by
  obtain ⟨q, am, ae, tn⟩ := p
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 ok
  have o1 := Nat.le_of_ble_eq_true o1
  have ck := of_ble o2
  dsimp only at hq o1 ck ⊢
  have np := Noise.cast_pos (K := ℝ) h.1
  have xm : (k : ℝ) / (n : ℝ) * n = k := Field.div_mul_cancel (by grind)
  have x0 : 0 ≤ (k : ℝ) / (n : ℝ) := div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
  have u := cp_list (eh_nonneg c) (Std.le_of_lt two120) hc.le k r hr
  rw [← cp_half (e2_odd hc), at'] at u
  have am' := aOf_mul h.1 k (am - 1) ae
  have fp := Noise.cast_pos (K := ℝ) (fact_pos (2 * r))
  have Sp := Noise.pow_pos' two120 k
  have tp := mul_pos' (two_pos' ae) (Noise.pow_pos' np k)
  have d0 := Noise.cast_nonneg (K := ℝ) (dfact r)
  have c0 := cp_nonneg (e2_nonneg c) k (2 * r)
  have m0 := mu_nonneg x0 (2 * q * r)
  have key : ((dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ)) ^ q * mu ((k : ℝ) / (n : ℝ)) (2 * q * r)
      ≤ aOf n k (am - 1) ae ^ (2 * q) := by
    simp only [Noise.cast_mul, cast_pow (_ * _), cast_pow n, muN_eq xm, pow120] at ck
    rw [cast_pow 2 ae, Noise.cast_lit 2, ← am'] at ck
    have dv : (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ) * (fact (2 * r) : ℝ)
        = (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) := Field.div_mul_cancel (by grind)
    have y0 : 0 ≤ (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ) :=
      div_nn (mul_nonneg' (mul_nonneg' d0 d0) c0) (Std.le_of_lt fp)
    have u2 := mul_le_left (mul_nonneg' d0 d0) u
    generalize (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ) = Y at *
    have u3 : Y * ((fact (2 * r) : ℝ) * ((2 : ℝ) ^ 120) ^ k) ≤ (dfact r : ℝ) * (dfact r : ℝ) * (((cpN eH k).getD r 0 : Nat) : ℝ) := by
      rw [← Semiring.mul_assoc, dv]; grind
    have u4 := pow_le_pow_left' (mul_nonneg' y0 (Std.le_of_lt (mul_pos' fp Sp))) u3 q
    have P1 := Noise.pow_pos' (mul_pos' fp Sp) q
    have P2 := Noise.pow_pos' np (2 * q * r)
    have P3 := Noise.pow_pos' tp (2 * q)
    rw [CommSemiring.mul_pow] at u4
    rw [CommSemiring.mul_pow (aOf n k (am - 1) ae)] at ck
    have u5 := mul_le_right (mul_nonneg' (mul_nonneg' m0 (Std.le_of_lt P2)) (Std.le_of_lt P3)) u4
    generalize ((fact (2 * r) : ℝ) * ((2 : ℝ) ^ 120) ^ k) ^ q = p1 at *
    generalize (n : ℝ) ^ (2 * q * r) = p2 at *
    generalize ((2 : ℝ) ^ ae * (n : ℝ) ^ k) ^ (2 * q) = p3 at *
    generalize ((dfact r : ℝ) * (dfact r : ℝ) * (((cpN eH k).getD r 0 : Nat) : ℝ)) ^ q = Z at *
    generalize aOf n k (am - 1) ae ^ (2 * q) = A at *
    generalize mu ((k : ℝ) / (n : ℝ)) (2 * q * r) = m at *
    generalize Y ^ q = Yq at *
    apply Noise.le_of_mul_le (mul_pos' (mul_pos' P1 P2) P3)
    calc p1 * p2 * p3 * (Yq * m) = Yq * p1 * (m * p2 * p3) := by grind
      _ ≤ Z * (m * p2 * p3) := u5
      _ = Z * (m * p2) * p3 := by grind
      _ ≤ A * p3 * (p1 * p2) := ck
      _ = p1 * p2 * p3 * A := by grind
  refine (normEv_piece h g hq k r (Std.le_refl _) (aOf_nonneg n k (am - 1) ae) key) _ ?_
  have a := choose_aOf h.1 k (am - 1) ae
  have t := two_pos' ae
  have i := Noise.inv_pos' t
  rw [Noise.cast_sub o1, Noise.cast_one] at a
  rw [Field.div_eq_mul_inv] at a ⊢
  grind

def TN (p : Ent) : Nat := (p.2.1 * 2 ^ 60) ^ (2 * p.1) * 2 ^ 330 / (p.2.2.2 * 2 ^ p.2.2.1) ^ (2 * p.1) + 1
theorem TN_spec (p : Ent) (ht : 0 < p.2.2.2) :
    ((p.2.1 : ℝ) / 2 ^ p.2.2.1) ^ (2 * p.1) ≤ (TN p : ℝ) / 2 ^ 330 * ((p.2.2.2 : ℝ) / 2 ^ 60) ^ (2 * p.1) := by
  obtain ⟨q, am, ae, tn⟩ := p
  dsimp only at ht ⊢
  have a := Noise.le_div_succ_mul_cast (K := ℝ) ((am * 2 ^ 60) ^ (2 * q) * 2 ^ 330)
    (Nat.pow_pos (n := 2 * q) (Nat.mul_pos ht (Nat.two_pow_pos ae)))
  rw [show (am * 2 ^ 60) ^ (2 * q) * 2 ^ 330 / (tn * 2 ^ ae) ^ (2 * q) + 1 = TN (q, am, ae, tn) from rfl] at a
  generalize TN (q, am, ae, tn) = T at *
  have t1 := two_pos' ae
  have t2 := two_pos' 60
  have t3 := two_pos' 330
  rw [Noise.cast_mul, cast_pow, cast_pow, cast_pow, Noise.cast_mul, Noise.cast_mul, cast_pow, cast_pow, Noise.cast_lit 2] at a
  have d1 : (am : ℝ) / 2 ^ ae * 2 ^ ae = am := Field.div_mul_cancel (by grind)
  have d2 : (tn : ℝ) / 2 ^ 60 * 2 ^ 60 = tn := Field.div_mul_cancel (by grind)
  have d3 : (T : ℝ) / 2 ^ 330 * 2 ^ 330 = T := Field.div_mul_cancel (by grind)
  rw [← d1, ← d2, ← d3] at a
  generalize (am : ℝ) / 2 ^ ae = x at *
  generalize (tn : ℝ) / 2 ^ 60 = y at *
  generalize (T : ℝ) / 2 ^ 330 = z at *
  generalize (2 : ℝ) ^ ae = s1 at *
  generalize (2 : ℝ) ^ 60 = s2 at *
  generalize (2 : ℝ) ^ 330 = s3 at *
  have P1 := Noise.pow_pos' t1 (2 * q)
  have P2 := Noise.pow_pos' t2 (2 * q)
  simp only [CommSemiring.mul_pow] at a
  apply Noise.le_of_mul_le (mul_pos' (mul_pos' P1 P2) t3)
  generalize s1 ^ (2 * q) = p1 at *
  generalize s2 ^ (2 * q) = p2 at *
  generalize x ^ (2 * q) = X at *
  generalize y ^ (2 * q) = Y at *
  grind

def BM : Nat := 294861736937259008
noncomputable def manyF (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (M : Nat) (y : Nat → ℝ) : ℝ :=
  sumTo n (fun k => if 34 ≤ k + 1 then ek n U c M (k + 1) y else 0)
theorem many_num : (((11264 : Nat) : Rat) * (368 / 10 ^ 8)) ^ 34
    * (1 + 2 * (((11264 : Nat) : Rat) * (368 / 10 ^ 8)) / (((34 : Nat) : Rat) + 1))
    ≤ (BM : Rat) / 2 ^ 200 * ((BM : Rat) / 2 ^ 200) * ((fact 34 : Nat) : Rat) := by decide +kernel
theorem normMany (g : GSeq) (M : Nat) : NormEv g 𝐧 1 (fun _ => manyF 𝐧 UH (ct M) M) ((BM : ℝ) / 2 ^ 200) := by
  have a := Real.ofRat_le.2 many_num
  simp only [Real.ofRat_mul, Real.ofRat_pow, Real.ofRat_div, Real.ofRat_add, Real.ofRat_natCast] at a
  have b := many_le 𝐧 34 (χ := 368 / 10 ^ 8) (by grind) (by rw [Noise.cast_lit 11264]; grind) (by decide) a
  have c0 : 0 ≤ chi (ct M) M := sumTo_nonneg (fun d _ => e2_nonneg _ d)
  refine normEv_many hada_UH (cut_ct M) g 34 (div_nn (Noise.cast_nonneg _) (Std.le_of_lt (two_pos' 200)))
    (Std.le_trans (sumTo_le (fun k _ => ?_)) b)
  split
  · exact mul_le_left (Noise.cast_nonneg _) (pow_le_pow_left' c0 (chi_le M) _)
  · exact Std.le_refl _

theorem sum_cut (f : Nat → ℝ) {R W : Nat} (h : R ≤ W) : sumTo W (fun r => if r < R then f r else 0) = sumTo R f := by
  rw [show W = R + (W - R) by omega, sumTo_split, sumTo_congr (g := f) (fun r hr => if_pos hr),
    sumTo_eq_zero (fun i _ => if_neg (by omega))]; grind
theorem split_sel (f : Nat → ℝ) {R T : Nat} (h : 2 * R ≤ T) :
    sumTo T f = sumTo T (fun m => if selR R m then f m else 0) + sumTo R (fun r => f (2 * r)) := by
  rw [← sum_cut (fun r => f (2 * r)) (show R ≤ (T + 1) / 2 by omega), ← sum_even, ← sumTo_add]
  refine sumTo_congr (fun m _ => ?_)
  by_cases a : m % 2 = 0
  · rw [if_pos a]
    by_cases b : m / 2 < R
    · rw [if_pos b, if_neg (by simp [selR]; omega), show 2 * (m / 2) = m by omega]; grind
    · rw [if_neg b, if_pos (by simp [selR]; omega)]; grind
  · rw [if_neg a, if_pos (by simp [selR]; omega)]; grind

noncomputable def remF (M : Nat) (Rf : Nat → Nat) (N : Nat) (y : Nat → ℝ) : ℝ :=
  LL (gr.h N) (gr.K N) y - 1 - sumTo 33 (fun k => sumTo (Rf (k + 1)) (fun r => piece 𝐧 UH (ct M) (k + 1) (2 * r) y))

theorem LM_split {M : Nat} (hc : Cut c M) (hM : 131 ≤ M) (hn : 33 ≤ n) {Rf : Nat → Nat} (hR : ∀ k, Rf k ≤ 66) (y : Nat → ℝ) :
    LM n U c M y = 1 + manyF n U c M y + sumTo 33 (fun k => partR n U c (k + 1) (Rf (k + 1)) ((k + 1) * M + 1) y)
      + sumTo 33 (fun k => sumTo (Rf (k + 1)) (fun r => piece n U c (k + 1) (2 * r) y)) := by
  have a : sumTo n (fun k => ek n U c M (k + 1) y) = manyF n U c M y + sumTo 33 (fun k => ek n U c M (k + 1) y) := by
    rw [← sum_cut (fun k => ek n U c M (k + 1) y) hn, manyF, ← sumTo_add]
    refine sumTo_congr (fun k _ => ?_)
    by_cases h : k < 33
    · rw [if_pos h, if_neg (by omega)]; grind
    · rw [if_neg h, if_pos (by omega)]; grind
  rw [LM_eq, a, sumTo_congr (f := fun k => ek n U c M (k + 1) y) (fun k _ => by
    rw [ek_eq hc, split_sel (R := Rf (k + 1)) _ (by have := hR (k + 1); have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (by omega); omega)]),
    sumTo_add]
  unfold partR; grind

theorem normRem {M : Nat} (hM : 131 ≤ M)
    (hT : NormEv gr 𝐧 1 (fun N y => LL (gr.h N) (gr.K N) y - LM 𝐧 UH (ct M) M y) (1 / 2 ^ 160))
    {Rf : Nat → Nat} (hR : ∀ k, Rf k ≤ 66) (bs : Nat → Nat)
    (hb : ∀ k, k < 33 → ∀ T, NormEv gr 𝐧 1 (fun _ => partR 𝐧 UH (ct M) (k + 1) (Rf (k + 1)) T) ((bs k : ℝ) / 2 ^ 200)) :
    NormEv gr 𝐧 1 (remF M Rf) (((2 ^ 40 + BM + sumTo 33 bs : Nat) : ℝ) / 2 ^ 200) := by
  have t := two_pos' 200
  have nn : ∀ b : Nat, 0 ≤ (b : ℝ) / 2 ^ 200 := fun b => div_nn (Noise.cast_nonneg _) (Std.le_of_lt t)
  have s := normEv_sumTo (by decide) 33 (fun k _ => nn (bs k)) (fun k hk => hb k hk ((k + 1) * M + 1))
  have s0 := sumTo_nonneg (n := 33) (f := fun k => (bs k : ℝ) / 2 ^ 200) (fun k _ => nn _)
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 160 := by grind
  have a := (hT.add (by decide) e0 (nn BM) (normMany gr M)).add (by decide) (by have := nn BM; grind) s0 s
  refine (a.congr (fun N y => ?_)).mono (Std.le_of_eq ?_)
  · rw [remF, LM_split (cut_ct M) hM (by decide) hR y]; grind
  · rw [Noise.cast_add, Noise.cast_add, cast_sumTo, cast_pow, Noise.cast_lit 2,
      sumTo_congr (g := fun k => (bs k : ℝ) * (1 / 2 ^ 200)) (fun k _ => by grind), sumTo_mul_right]
    grind

end Num
end Rej
