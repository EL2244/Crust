import Model.Lighter.PoNorm1
/-! Norms of terms and of their sums. -/
set_option exponentiation.threshold 700
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
variable {n k : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ} {e : List Nat} {tl : Nat}
theorem lowEv (h : Hada n U) (hc : Coef c e tl) (g : GSeq) {r : Nat} (hr : r < e.length) (hr' : r < 80) {p : Ent}
    (ok : okP n k r ((cpN (e.take 80) k).getD r 0) p = true) :
    Ev (fun N => g.E n N (fun y => piece n U c k (2 * r) y ^ (2 * p.1)) ≤ ((p.2.1 : ℝ) / 2 ^ p.2.2.1) ^ (2 * p.1)) := by
  obtain ⟨q, am, ae, tn⟩ := p
  simp only [okP, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hq, o1⟩, _⟩, o2⟩ := ok
  have o1 := Nat.le_of_ble_eq_true o1
  have hq : 0 < q := Nat.le_of_ble_eq_true hq
  have ck := of_ble o2
  clear o2
  dsimp only
  have np := Noise.cast_pos (K := ℝ) h.1
  have xm : (k : ℝ) / (n : ℝ) * n = k := Field.div_mul_cancel (by grind)
  have x0 : 0 ≤ (k : ℝ) / (n : ℝ) := div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
  have u := cp_tab hc k hr hr'
  have am' := aOf_mul h.1 k (am - 1) ae
  have fp := Noise.cast_pos (K := ℝ) (fact_pos (2 * r))
  have Sp := Noise.pow_pos' (two_pos' 200) k
  have tp := mul_pos' (two_pos' ae) (Noise.pow_pos' np k)
  have d0 := Noise.cast_nonneg (K := ℝ) (dfact r)
  have c0 := cp_nonneg (Num.e2_nonneg c) k (2 * r)
  have m0 := mu_nonneg x0 (2 * q * r)
  have key : ((dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ)) ^ q * mu ((k : ℝ) / (n : ℝ)) (2 * q * r)
      ≤ aOf n k (am - 1) ae ^ (2 * q) := by
    simp only [Noise.cast_mul, cast_pow (_ * _), cast_pow n, muN_eq xm, p200] at ck
    rw [cast_pow 2 ae, Noise.cast_lit 2, ← am'] at ck
    have dv : (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ) * (fact (2 * r) : ℝ)
        = (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) := Field.div_mul_cancel (by grind)
    have y0 : 0 ≤ (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ) :=
      div_nn (mul_nonneg' (mul_nonneg' d0 d0) c0) (Std.le_of_lt fp)
    have u2 := mul_le_left (mul_nonneg' d0 d0) u
    generalize (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ) = Y at *
    have u3 : Y * ((fact (2 * r) : ℝ) * ((2 : ℝ) ^ 200) ^ k) ≤ (dfact r : ℝ) * (dfact r : ℝ) * (((cpN (e.take 80) k).getD r 0 : Nat) : ℝ) := by
      rw [← Semiring.mul_assoc, dv]; grind
    have u4 := pow_le_pow_left' (mul_nonneg' y0 (Std.le_of_lt (mul_pos' fp Sp))) u3 q
    have P1 := Noise.pow_pos' (mul_pos' fp Sp) q
    have P2 := Noise.pow_pos' np (2 * q * r)
    have P3 := Noise.pow_pos' tp (2 * q)
    rw [CommSemiring.mul_pow] at u4
    rw [CommSemiring.mul_pow (aOf n k (am - 1) ae)] at ck
    have u5 := mul_le_right (mul_nonneg' (mul_nonneg' m0 (Std.le_of_lt P2)) (Std.le_of_lt P3)) u4
    generalize ((fact (2 * r) : ℝ) * ((2 : ℝ) ^ 200) ^ k) ^ q = p1 at *
    generalize (n : ℝ) ^ (2 * q * r) = p2 at *
    generalize ((2 : ℝ) ^ ae * (n : ℝ) ^ k) ^ (2 * q) = p3 at *
    generalize ((dfact r : ℝ) * (dfact r : ℝ) * (((cpN (e.take 80) k).getD r 0 : Nat) : ℝ)) ^ q = Z at *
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

theorem TN_spec (p : Ent) (ht : 0 < p.2.2.2) :
    ((p.2.1 : ℝ) / 2 ^ p.2.2.1) ^ (2 * p.1) ≤ (TN p : ℝ) / 2 ^ 420 * ((p.2.2.2 : ℝ) / 2 ^ 100) ^ (2 * p.1) := by
  obtain ⟨q, am, ae, tn⟩ := p
  dsimp only at ht ⊢
  have a := Noise.le_div_succ_mul_cast (K := ℝ) ((am * 2 ^ 100) ^ (2 * q) * 2 ^ 420)
    (Nat.pow_pos (n := 2 * q) (Nat.mul_pos ht (Nat.two_pow_pos ae)))
  rw [show (am * 2 ^ 100) ^ (2 * q) * 2 ^ 420 / (tn * 2 ^ ae) ^ (2 * q) + 1 = TN (q, am, ae, tn) from rfl] at a
  generalize TN (q, am, ae, tn) = T at *
  have t1 := two_pos' ae
  have t2 := two_pos' 100
  have t3 := two_pos' 420
  rw [Noise.cast_mul, cast_pow, cast_pow, cast_pow, Noise.cast_mul, Noise.cast_mul, cast_pow, cast_pow, Noise.cast_lit 2] at a
  have d1 : (am : ℝ) / 2 ^ ae * 2 ^ ae = am := Field.div_mul_cancel (by grind)
  have d2 : (tn : ℝ) / 2 ^ 100 * 2 ^ 100 = tn := Field.div_mul_cancel (by grind)
  have d3 : (T : ℝ) / 2 ^ 420 * 2 ^ 420 = T := Field.div_mul_cancel (by grind)
  rw [← d1, ← d2, ← d3] at a
  generalize (am : ℝ) / 2 ^ ae = x at *
  generalize (tn : ℝ) / 2 ^ 100 = y at *
  generalize (T : ℝ) / 2 ^ 420 = z at *
  generalize (2 : ℝ) ^ ae = s1 at *
  generalize (2 : ℝ) ^ 100 = s2 at *
  generalize (2 : ℝ) ^ 420 = s3 at *
  have P1 := Noise.pow_pos' t1 (2 * q)
  have P2 := Noise.pow_pos' t2 (2 * q)
  simp only [CommSemiring.mul_pow] at a
  apply Noise.le_of_mul_le (mul_pos' (mul_pos' P1 P2) t3)
  generalize s1 ^ (2 * q) = p1 at *
  generalize s2 ^ (2 * q) = p2 at *
  generalize x ^ (2 * q) = X at *
  generalize y ^ (2 * q) = Y at *
  grind

theorem term_ev (h : Hada n U) (hc : Coef c e tl) (g : GSeq) {r : Nat} (hr : r < e.length) (hr' : r < 80) {p : Ent}
    (ok : okP n k r ((cpN (e.take 80) k).getD r 0) p = true) :
    Ev fun N => g.E n N (fun y => piece n U c k (2 * r) y ^ (2 * p.1)) ≤ (TN p : ℝ) / 2 ^ 420 * ((p.2.2.2 : ℝ) / 2 ^ 100) ^ (2 * p.1) := by
  have a := lowEv h hc g hr hr' ok
  simp only [okP, Bool.and_eq_true] at ok
  exact a.mono fun N x => Std.le_trans x (TN_spec p (Nat.le_of_ble_eq_true ok.1.2))

noncomputable def KJ (ν J m : Nat) : ℝ := ((dfact (min ((m + 1) / 2) J) : Nat) : ℝ) / ((ν ^ min ((m + 1) / 2) J : Nat) : ℝ)
theorem KJ_nonneg (ν J m : Nat) : 0 ≤ KJ ν J m := div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
theorem kap_KJ {A : Nat → Nat → ℝ} {x : ℝ} (hA : Orth n k A) (hx : Rows n k A x) {ν : Nat} (hν : 0 < ν)
    (hxν : x * (ν : ℝ) ≤ 1) (J m : Nat) : KapAt n k A m (fun _ => KJ ν J m) := by
  unfold KJ
  by_cases c : (m + 1) / 2 ≤ J
  · rw [Nat.min_eq_left c]; exact kap_gauss hA hx hν hxν m
  · rw [Nat.min_eq_right (by omega)]
    have a := kap_gauss hA hx hν hxν (2 * J)
    rw [show (2 * J + 1) / 2 = J by omega] at a
    exact a.from hA (by omega)
theorem KJ_mul {ν J j : Nat} (hν : 0 < ν) (hj : j ≤ J) : KJ ν J (2 * j) * ((ν ^ J : Nat) : ℝ) = ((dfact j * ν ^ (J - j) : Nat) : ℝ) := by
  have p : ((ν ^ j : Nat) : ℝ) ≠ 0 := Noise.cast_ne (Nat.pow_pos hν)
  rw [KJ, show (2 * j + 1) / 2 = j by omega, Nat.min_eq_left hj, show ν ^ J = ν ^ j * ν ^ (J - j) by
    rw [← Nat.pow_add]; congr 1; omega, Noise.cast_mul, Noise.cast_mul]
  grind
theorem KJ_far {ν J j : Nat} (hν : 0 < ν) (hj : J ≤ j) : KJ ν J (2 * j) * ((ν ^ J : Nat) : ℝ) = ((dfact J : Nat) : ℝ) := by
  have p : ((ν ^ J : Nat) : ℝ) ≠ 0 := Noise.cast_ne (Nat.pow_pos hν)
  rw [KJ, Nat.min_eq_right (by omega)]
  exact Field.div_mul_cancel p

theorem low_norm (h : Hada n U) (hc : Coef c e tl) (g : GSeq) (hk : 0 < k) (hkn : k ≤ n) {R b : Nat} (hR : R ≤ e.length) (hR' : R ≤ 80)
    (ok : sqOk n k (sumTo R fun r => dfact r * (n / k) ^ (R - r) * (cpN (e.take 80) k).getD r 0) ((n / k) ^ R * 2 ^ (200 * k)) b = true) :
    NormEv g n 1 (fun _ y => sumTo R fun r => piece n U c k (2 * r) y) ((b : ℝ) / 2 ^ 300) := by
  have hν : 0 < n / k := Nat.div_pos hkn hk
  have ev : ∀ F : Nat → ℝ, sumTo (2 * R) (fun m => if (m % 2 == 0) = true then F m else 0) = sumTo R fun r => F (2 * r) := fun F => by
    have a := sum_even (fun r => F (2 * r)) (2 * R)
    rw [show (2 * R + 1) / 2 = R by omega] at a
    rw [← a]
    refine sumTo_congr fun m _ => ?_
    by_cases x : m % 2 = 0
    · rw [if_pos x, if_pos (by simp [x]), show 2 * (m / 2) = m by omega]
    · rw [if_neg x, if_neg (by simp [x])]
  refine ((normEv_sel h g k (2 * R) (fun m => m % 2 == 0) (KJ (n / k) R) (fun J hJ m => kap_KJ (orth_UJ h hJ) (rows_UJ h hJ) hν (nu_ok h.1) R m)
    (aOf_nonneg n k b 300) (sq_of_ok h.1 (Nat.mul_pos (Nat.pow_pos hν) (Nat.two_pow_pos _)) ?_ ok)).mono (choose_aOf h.1 k b 300)).congr
    fun _ y => ev fun m => piece n U c k m y
  rw [ev fun m => KJ (n / k) R m * cp (e2 c) k m, cast_sumTo, ← sumTo_mul_right]
  refine sumTo_le fun r hr => ?_
  have a := mul_le_left (Noise.cast_nonneg (K := ℝ) (dfact r * (n / k) ^ (R - r))) (cp_tab hc k (r := r) (by omega) (by omega))
  rw [Noise.cast_mul (dfact r * _), Noise.cast_mul ((n / k) ^ R), p200, ← KJ_mul hν (J := R) (by omega)]
  rw [← KJ_mul hν (J := R) (by omega)] at a
  generalize ((2 : ℝ) ^ 200) ^ k = S at *
  grind

theorem mid_term {ν u v J R i : Nat} (hν : 0 < ν) (hv : 0 < v) (hu : 0 < u) (hJ : dfact J * v ^ (J - R) ≤ dfact R * (ν * u) ^ (J - R)) (hi : R + i ≤ J) {z : ℝ} (hz : z * (v : ℝ) = (u : ℝ)) :
    KJ ν J (2 * (R + i)) * ((ν ^ J * u ^ R : Nat) : ℝ) ≤ ((dfact R * v ^ R * ν ^ (J - R) : Nat) : ℝ) * z ^ (R + i) := by
  have a := Noise.cast_le (K := ℝ) (Nat.mul_le_mul_right (ν ^ (J - (R + i)) * u ^ R) (dfact_mid (Nat.mul_pos hν hu) hJ hi))
  have p := Noise.pow_pos' (Noise.cast_pos (K := ℝ) hv) i
  rw [Noise.cast_mul (ν ^ J), ← Semiring.mul_assoc, KJ_mul hν hi, show J - R = i + (J - (R + i)) by omega, Nat.pow_add]
  simp only [Noise.cast_mul, cast_pow, Nat.mul_pow] at a ⊢
  rw [← hz] at a ⊢
  simp only [CommSemiring.mul_pow, Semiring.pow_add] at a ⊢
  apply Noise.le_of_mul_le p
  generalize (v : ℝ) ^ i = a1 at *
  generalize (v : ℝ) ^ R = a2 at *
  generalize z ^ i = a3 at *
  generalize z ^ R = a4 at *
  generalize (ν : ℝ) ^ i = a5 at *
  generalize (ν : ℝ) ^ (J - (R + i)) = a6 at *
  grind

theorem chern_sum (hc : Coef c e tl) (h0 : e.getD 0 1 = 0) (h1 : e.getD 1 1 = 0) {ν u v J R : Nat} (hν : 0 < ν) (hu : 1 ≤ u) (huv : u ≤ v)
    (hJ : dfact J * v ^ (J - max R (2 * k)) ≤ dfact (max R (2 * k)) * (ν * u) ^ (J - max R (2 * k))) (T : Nat) :
    sumTo T (fun m => if selR R m then KJ ν J m * cp (e2 c) k m else 0) * ((ν ^ J * u ^ max R (2 * k) * 2 ^ (200 * k) : Nat) : ℝ)
      ≤ ((dfact (max R (2 * k)) * v ^ max R (2 * k) * ν ^ (J - max R (2 * k)) * horner u v (e ++ [tl]) ^ k
        + dfact J * u ^ max R (2 * k) * (e.sum + tl) ^ k : Nat) : ℝ) := by
  have hv : 0 < v := by omega
  have vp := Noise.cast_pos (K := ℝ) hv
  have hz : (u : ℝ) / (v : ℝ) * (v : ℝ) = (u : ℝ) := Field.div_mul_cancel (Noise.cast_ne hv)
  have z0 : 0 ≤ (u : ℝ) / (v : ℝ) := div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)
  have z1 : (u : ℝ) / (v : ℝ) ≤ 1 := Noise.le_of_mul_le vp (by have := Noise.cast_le (K := ℝ) huv; grind)
  generalize (u : ℝ) / (v : ℝ) = z at *
  have zero : ∀ j, j < 2 → e2 c (2 * j) = 0 := fun j hj => by
    have l : j < e.length := by
      cases e with
      | nil => simp at h0
      | cons a e => cases e with
        | nil => simp at h1
        | cons b e => simp; omega
    have a := hc.le j l
    have b : at' e j = 0 := by
      rw [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]
      rw [List.getD_eq_getElem?_getD] at h0 h1
      have : j = 0 ∨ j = 1 := by omega
      rcases this with x | x
      · subst x; rw [List.getElem?_eq_getElem l] at h0; simp only [Option.getD_some] at h0 ⊢; rw [h0]; exact Noise.cast_zero
      · subst x; rw [List.getElem?_eq_getElem l] at h1; simp only [Option.getD_some] at h1 ⊢; rw [h1]; exact Noise.cast_zero
    have t := two_pos' 200
    have := eh0 c j
    rw [b] at a
    exact Std.le_antisymm (Noise.le_of_mul_le t (by generalize (2 : ℝ) ^ 200 = S at *; grind)) this
  have g0 : ∀ m, 0 ≤ (if selR R m then KJ ν J m else 0) := fun m => by
    split
    · exact KJ_nonneg ν J m
    · exact Std.le_refl _
  have cn := fun j => cp_nonneg (eh0 c) k j
  have a := sum_half (Num.e2_nonneg c) hc.e_odd k T g0
  generalize hR : max R (2 * k) = R' at *
  have A0 := Noise.cast_nonneg (K := ℝ) (dfact R' * v ^ R' * ν ^ (J - R'))
  have B0 := Noise.cast_nonneg (K := ℝ) (dfact J * u ^ R')
  have b := sumTo_le (n := T) (f := fun j => (if selR R (2 * j) then KJ ν J (2 * j) else 0) * cp (fun i => e2 c (2 * i)) k j * ((ν ^ J * u ^ R' : Nat) : ℝ))
    (g := fun j => ((dfact R' * v ^ R' * ν ^ (J - R') : Nat) : ℝ) * cp (fun i => e2 c (2 * i) * z ^ i) k j
      + ((dfact J * u ^ R' : Nat) : ℝ) * cp (fun i => e2 c (2 * i)) k j) (fun j _ => by
    rw [← cp_scale]
    have x1 := mul_nonneg' A0 (mul_nonneg' (cn j) (pow_nonneg' z0 j))
    have x2 := mul_nonneg' B0 (cn j)
    by_cases c1 : j < 2 * k
    · rw [cp_low (f := fun i => e2 c (2 * i)) (zero 0 (by omega)) (zero 1 (by omega)) k j c1]; grind
    by_cases c2 : j < R
    · rw [if_neg (by simp [selR]; omega)]; grind
    rw [if_pos (by simp [selR]; omega)]
    by_cases c3 : j ≤ J
    · have y := mul_le_right (cn j) (mid_term (R := R') (i := j - R') hν hv hu hJ (by omega) hz)
      rw [show R' + (j - R') = j by omega] at y
      grind
    · rw [Noise.cast_mul (ν ^ J), Noise.cast_mul (dfact J), ← KJ_far hν (j := j) (by omega)] at *
      grind)
  rw [sumTo_mul_right, sumTo_add, sumTo_mul_left, sumTo_mul_left] at b
  have t1 := total_le (f := fun i => e2 c (2 * i) * z ^ i) (fun d => mul_nonneg' (eh0 c d) (pow_nonneg' z0 d))
    (fun L => Std.le_trans (major hc z0 z1 L) (horner_ge hv z0 hz _)) k T
  have t2 := total_le (eh0 c) hc.tot k T
  have S0 := pow_nonneg' (Std.le_of_lt (two_pos' 200)) k
  have D0 := Noise.cast_nonneg (K := ℝ) (ν ^ J * u ^ R')
  have l1 := mul_le_right S0 b
  have l2 := mul_le_left A0 t1
  have l3 := mul_le_left B0 t2
  have l4 := mul_le_right (mul_nonneg' D0 S0) a
  rw [Noise.cast_add, Noise.cast_mul (dfact R' * _ * _), Noise.cast_mul (dfact J * _), cast_pow (horner _ _ _), cast_pow (e.sum + tl),
    Noise.cast_mul (ν ^ J * _), p200, sumTo_congr (g := fun m => (if selR R m then KJ ν J m else 0) * cp (e2 c) k m) (fun m _ => by split <;> grind)]
  generalize ((2 : ℝ) ^ 200) ^ k = S at *
  generalize ((ν ^ J * u ^ R' : Nat) : ℝ) = D at *
  generalize ((dfact R' * v ^ R' * ν ^ (J - R') : Nat) : ℝ) = A at *
  generalize ((dfact J * u ^ R' : Nat) : ℝ) = B at *
  grind

theorem chern_norm (h : Hada n U) (hc : Coef c e tl) (g : GSeq) (hk : 0 < k) (hkn : k ≤ n) (h0 : e.getD 0 1 = 0) (h1 : e.getD 1 1 = 0) {R : Nat}
    {x : Nat × Nat × Nat × Nat} (ok : chernOk n k R e tl x = true) (T : Nat) :
    NormEv g n 1 (fun _ => partR n U c k R T) ((x.2.2.2 : ℝ) / 2 ^ 300) := by
  have hν : 0 < n / k := Nat.div_pos hkn hk
  obtain ⟨u, v, J, b⟩ := x
  simp only [chernOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨o1, o2⟩, _⟩, o4⟩, o5⟩ := ok
  have o1 := Nat.le_of_ble_eq_true o1
  exact (normEv_sel h g k T (selR R) (KJ (n / k) J) (fun I hI m => kap_KJ (orth_UJ h hI) (rows_UJ h hI) hν (nu_ok h.1) J m)
    (aOf_nonneg n k b 300) (sq_of_ok h.1 (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hν) (Nat.pow_pos o1)) (Nat.two_pow_pos _))
      (chern_sum hc h0 h1 hν o1 (Nat.le_of_ble_eq_true o2) (Nat.le_of_ble_eq_true o4) T) o5)).mono (choose_aOf h.1 k b 300)

theorem many_norm (h : Hada n U) (hc : Coef c e tl) {M : Nat} (hM : Cut c M) (g : GSeq) {k0 b : Nat} (ok : manyOk n k0 (e.sum + tl) b = true) :
    NormEv g n 1 (fun _ y => sumTo n fun k => if k0 ≤ k + 1 then ek n U c M (k + 1) y else 0) ((b : ℝ) / 2 ^ 300) := by
  simp only [manyOk, Bool.and_eq_true] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  have o1 := Nat.le_of_ble_eq_true o1
  have o2 := of_ble o2
  have o3 := of_ble o3
  have t := two_pos' 200
  have t3 := two_pos' 300
  have tot := hc.tot ((M + 1 + 1) / 2)
  have ch : chi c M = sumTo ((M + 1 + 1) / 2) fun d => e2 c (2 * d) := by
    rw [← sum_even, chi]
    refine sumTo_congr fun m _ => ?_
    split
    · rw [show 2 * (m / 2) = m by omega]
    · exact hc.e_odd m (by omega)
  have c0 : 0 ≤ chi c M := sumTo_nonneg (fun d _ => Num.e2_nonneg _ d)
  rw [← ch] at tot
  rw [Noise.cast_mul, Noise.cast_mul, cast_pow, Noise.cast_lit 2] at o2
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, p200, cast_pow, cast_pow, Noise.cast_mul,
    show (600 : Nat) = 300 + 300 from rfl, Semiring.pow_add, Noise.cast_lit 2] at o3
  have d : (b : ℝ) / 2 ^ 300 * 2 ^ 300 = b := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt t3))
  have b0 : 0 ≤ (b : ℝ) / 2 ^ 300 := div_nn (Noise.cast_nonneg _) (Std.le_of_lt t3)
  have n0 := Noise.cast_nonneg (K := ℝ) n
  have k0' := Noise.cast_nonneg (K := ℝ) k0
  generalize (b : ℝ) / 2 ^ 300 = B at *
  generalize (2 : ℝ) ^ 200 = S at *
  generalize (2 : ℝ) ^ 300 = W at *
  generalize ((e.sum + tl : Nat) : ℝ) = Q at *
  have m1 := mul_le_left n0 tot
  have h1 : 2 * ((n : ℝ) * chi c M) ≤ 1 := Noise.le_of_mul_le t (by grind)
  have x0 := mul_nonneg' n0 c0
  refine normEv_many h hM g k0 b0 (many_le n k0 c0 h1 o1 ?_)
  have m2 := pow_le_pow_left' (mul_nonneg' x0 (Std.le_of_lt t)) (show (n : ℝ) * chi c M * S ≤ n * Q by grind) k0
  rw [CommSemiring.mul_pow _ S] at m2
  have P := Noise.pow_pos' t k0
  have X0 := pow_nonneg' x0 k0
  have q : 2 * ((n : ℝ) * chi c M) / ((k0 : ℝ) + 1) ≤ 1 := by
    have p : (0 : ℝ) < (k0 : ℝ) + 1 := by grind
    have e : 2 * ((n : ℝ) * chi c M) / ((k0 : ℝ) + 1) * ((k0 : ℝ) + 1) = 2 * ((n : ℝ) * chi c M) := Field.div_mul_cancel (by grind)
    exact Noise.le_of_mul_le p (by grind)
  have m3 := mul_le_left X0 q
  have m4 := mul_le_right (Std.le_of_lt (mul_pos' t3 t3)) m2
  rw [← d] at o3
  generalize 2 * ((n : ℝ) * chi c M) / ((k0 : ℝ) + 1) = y at *
  generalize ((n : ℝ) * chi c M) ^ k0 = X at *
  generalize ((n : ℝ) * Q) ^ k0 = Y at *
  generalize S ^ k0 = Z at *
  have m5 : 2 * X ≤ B * B * (fact k0 : ℝ) := Noise.le_of_mul_le (mul_pos' P (mul_pos' t3 t3)) (by grind)
  grind
end Lighter.Po
