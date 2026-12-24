import Model.Lighter.PoBase
/-! The shift of the main polynomial, with orthogonal degrees. -/
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
variable {n R : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ} {e : List Nat} {tl : Nat}

set_option exponentiation.threshold 700
namespace Sh
noncomputable def gr (n : Nat) (c : Nat → ℝ) (r : Nat) : ℝ := (n : ℝ) * (c (2 * r) / (fact (2 * r) : ℝ)) * (1 / (n : ℝ)) ^ r
noncomputable def co (n : Nat) (c : Nat → ℝ) (r d : Nat) : ℝ := gr n c r * (choose (2 * r) (2 * r - d) : ℝ)
noncomputable def psi (n R : Nat) (c δ : Nat → ℝ) (d : Nat) : List Nat → ℝ := fun w =>
  sumTo (R - (d / 2 + 1)) fun i => co n c (d / 2 + 1 + i) d * contrPow n δ (2 * (d / 2 + 1 + i) - d) (evenI n) w

theorem main_eq (h : Hada n U) (y : Nat → ℝ) : main n U c R y = sumTo R fun r => gr n c r * Am n (2 * r) y :=
  sumTo_congr fun r _ => piece_one h c r y

theorem am_diff (n m : Nat) (δ y : Nat → ℝ) : Am n m (fun i => y i + δ i) - Am n m y
    = sumTo m fun d => (choose m (m - d) : ℝ) * poly 1 n d (contrPow n δ (m - d) (evenI n)) y := by
  have r := sumTo_rev m (fun t => (choose m (t + 1) : ℝ) * poly 1 n (m - (t + 1)) (contrPow n δ (t + 1) (evenI n)) y)
  rw [sumTo_congr (g := fun d => (choose m (m - d) : ℝ) * poly 1 n d (contrPow n δ (m - d) (evenI n)) y) (fun d hd => by
    rw [show m - 1 - d + 1 = m - d by omega, show m - (m - d) = d by omega])] at r
  rw [r]
  unfold Am
  rw [poly_shift 1 n m (sym_even n), sumTo_succ', choose_zero, Noise.cast_one]
  show 1 * poly 1 n m (evenI n) y + _ - _ = _
  grind

theorem regroup (F : Nat → Nat → ℝ) (R : Nat) : sumTo R (fun r => sumTo (2 * r) (F r))
    = sumTo (2 * R) fun d => sumTo (R - (d / 2 + 1)) fun i => F (d / 2 + 1 + i) d := by
  induction R with
  | zero => rw [sumTo_zero, Nat.mul_zero, sumTo_zero]
  | succ R ih =>
    rw [sumTo_succ, ih, show 2 * (R + 1) = 2 * R + 1 + 1 by omega, sumTo_succ, sumTo_succ,
      show R + 1 - (2 * R / 2 + 1) = 0 by omega, show R + 1 - ((2 * R + 1) / 2 + 1) = 0 by omega, sumTo_zero, sumTo_zero,
      ← sumTo_add, Semiring.add_zero, Semiring.add_zero]
    refine sumTo_congr fun d hd => ?_
    rw [show R + 1 - (d / 2 + 1) = R - (d / 2 + 1) + 1 by omega, sumTo_succ,
      show d / 2 + 1 + (R - (d / 2 + 1)) = R by omega]

theorem diff_eq (h : Hada n U) (δ y : Nat → ℝ) : main n U c R (fun i => y i + δ i) - main n U c R y
    = sumTo (2 * R) fun d => poly 1 n d (psi n R c δ d) y := by
  rw [main_eq h, main_eq h, ← sumTo_sub, sumTo_congr (g := fun r => sumTo (2 * r) fun d =>
      co n c r d * poly 1 n d (contrPow n δ (2 * r - d) (evenI n)) y) (fun r _ => by
    have a := am_diff n (2 * r) δ y
    have b : gr n c r * Am n (2 * r) (fun i => y i + δ i) - gr n c r * Am n (2 * r) y
        = gr n c r * (Am n (2 * r) (fun i => y i + δ i) - Am n (2 * r) y) := by grind
    rw [b, a, ← sumTo_mul_left]
    exact sumTo_congr fun d _ => by rw [co, Semiring.mul_assoc]), regroup]
  exact sumTo_congr fun d _ => (WordsAux.poly_sumTo 1 n d _ _ _ y).symm

theorem sym_psi (n R : Nat) (c δ : Nat → ℝ) (d : Nat) : Sym (psi n R c δ d) := fun u u' p =>
  sumTo_congr fun i _ => by rw [ShiftAux.sym_contrPow n δ (sym_even n) _ u u' p]

theorem alg {G P C Q X A B E Dt K T s : ℝ} (h1 : G * G * (P * P) ≤ A * A) (h2 : X ≤ K * (T * Dt)) (h3 : K * s ≤ B * B)
    (h4 : T * s ≤ E * E) (hX : 0 ≤ X) (hK : 0 ≤ K) (hT : 0 ≤ T) (hD : 0 ≤ Dt) (hs : 0 ≤ s) :
    G * C * (G * C) * X * (P * Q * s * (P * Q * s)) ≤ B * (A * Q) * C * E * (B * (A * Q) * C * E) * Dt := by
  have a := Noise.mul_le_mul4 (mul_nonneg' hK hs) h3 (mul_nonneg' hT hs) h4
  have b := mul_le_right hD a
  have d := mul_le_right (sq_nn s) h2
  have f : X * (s * s) ≤ B * B * (E * E) * Dt := Std.le_trans d (Std.le_trans (Std.le_of_eq (by grind)) b)
  have g := Noise.mul_le_mul4 (mul_nonneg' (sq_nn G) (sq_nn P)) h1 (mul_nonneg' hX (sq_nn s)) f
  have k := mul_le_left (sq_nn (C * Q)) g
  exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans k (Std.le_of_eq (by grind)))

theorem g_sq (hn : 0 < n) (hc : Coef c e tl) {r : Nat} (hr : r < e.length) :
    gr n c r * gr n c r * (2 ^ 400 * (n : ℝ) ^ r * (2 ^ 400 * (n : ℝ) ^ r))
      ≤ (n : ℝ) * (csq (e.getD r 0 * 2 ^ 600) (fact (2 * r)) : ℝ) * ((n : ℝ) * (csq (e.getD r 0 * 2 ^ 600) (fact (2 * r)) : ℝ)) := by
  have a := csq_spec (e.getD r 0 * 2 ^ 600) (fact_pos (2 * r))
  rw [Noise.cast_mul, two_pow_cast, show (600 : Nat) = 200 + 400 from rfl, Semiring.pow_add] at a
  have b := hc.le r hr
  rw [at', e2] at b
  have q0 := Noise.cast_pos (K := ℝ) hn
  have q1 := Noise.cast_pos (K := ℝ) (fact_pos (2 * r))
  have e1 : (1 / (n : ℝ)) ^ r * (n : ℝ) ^ r = 1 := by
    rw [← CommSemiring.mul_pow, show 1 / (n : ℝ) * (n : ℝ) = 1 by grind, Semiring.one_pow]
  have e3 : c (2 * r) * c (2 * r) / (fact (2 * r) : ℝ)
      = c (2 * r) / (fact (2 * r) : ℝ) * (c (2 * r) / (fact (2 * r) : ℝ)) * (fact (2 * r) : ℝ) := by grind
  have e4 : (2 : ℝ) ^ 400 = 2 ^ 200 * 2 ^ 200 := by rw [← Semiring.pow_add]
  have t0 := two_pos' 200
  rw [e3] at b
  rw [gr, e4]
  rw [e4] at a
  clear e3 e4
  generalize c (2 * r) / (fact (2 * r) : ℝ) = u at *
  generalize (fact (2 * r) : ℝ) = F at *
  generalize (1 / (n : ℝ)) ^ r = I at *
  generalize (n : ℝ) ^ r = P at *
  generalize ((e.getD r 0 : Nat) : ℝ) = E at *
  generalize ((csq (e.getD r 0 * 2 ^ 600) (fact (2 * r)) : Nat) : ℝ) = A at *
  generalize (2 : ℝ) ^ 200 = t at *
  generalize (n : ℝ) = N at *
  have b' := mul_le_right (mul_nonneg' (Std.le_of_lt t0) (sq_nn t)) b
  have z : u * u * (t * t * (t * t)) ≤ A * A :=
    Noise.le_of_mul_le q1 (Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans b' (Std.le_trans a (Std.le_of_eq (by grind)))))
  have w := mul_le_left (sq_nn N) z
  have e5 : N * u * I * (N * u * I) * (t * t * P * (t * t * P)) = N * N * (u * u * (t * t * (t * t))) * ((I * P) * (I * P)) := by grind
  rw [e5, e1]
  exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans w (Std.le_of_eq (by grind)))

theorem k_sq (hn : 0 < n) (d : Nat) :
    (fact d : ℝ) * (((dfact ((d + 1) / 2) : Nat) : ℝ) / ((n ^ ((d + 1) / 2) : Nat) : ℝ) * (n : ℝ) ^ d) * 2 ^ 40
      ≤ (csq (fact d * dfact ((d + 1) / 2) * n ^ (d / 2) * 2 ^ 40) 1 : ℝ) * (csq (fact d * dfact ((d + 1) / 2) * n ^ (d / 2) * 2 ^ 40) 1 : ℝ) := by
  have a := csq_spec (fact d * dfact ((d + 1) / 2) * n ^ (d / 2) * 2 ^ 40) (show 0 < 1 by decide)
  rw [Noise.cast_one, Semiring.mul_one] at a
  refine Std.le_trans (Std.le_of_eq ?_) a
  have p : (n : ℝ) ^ ((d + 1) / 2) ≠ 0 := by
    have := Noise.pow_pos' (Noise.cast_pos (K := ℝ) hn) ((d + 1) / 2); grind
  have e1 : (n : ℝ) ^ d = (n : ℝ) ^ ((d + 1) / 2) * (n : ℝ) ^ (d / 2) := by
    rw [← Semiring.pow_add]; congr 1; omega
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, two_pow_cast, cast_pow n (d / 2), cast_pow n ((d + 1) / 2), e1]
  generalize (n : ℝ) ^ ((d + 1) / 2) = x at *
  generalize (2 : ℝ) ^ 40 = t
  grind

theorem t_sq (t : Nat) : (dfact t : ℝ) * 2 ^ 40 ≤ (csq (dfact t * 2 ^ 40) 1 : ℝ) * (csq (dfact t * 2 ^ 40) 1 : ℝ) := by
  have a := csq_spec (dfact t * 2 ^ 40) (show 0 < 1 by decide)
  rwa [Noise.cast_one, Semiring.mul_one, Noise.cast_mul, two_pow_cast] at a

theorem choose_quot {m d : Nat} (h : d ≤ m) : fact m / (fact d * fact (m - d)) = choose m (m - d) := by
  have a := WordsAux.choose_fact (show m - d ≤ m by omega)
  rw [show m - (m - d) = d by omega] at a
  rw [← a, Nat.mul_assoc, Nat.mul_comm (fact (m - d))]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (fact_pos _) (fact_pos _))

/-- The entry i of the row d. -/
def gN (n R : Nat) (e : List Nat) (d r : Nat) : Nat :=
  csq (fact d * dfact ((d + 1) / 2) * n ^ (d / 2) * 2 ^ 40) 1 * (n * csq (e.getD r 0 * 2 ^ 600) (fact (2 * r)) * n ^ (R - r))
    * choose (2 * r) (2 * r - d) * csq (dfact (2 * r - d) * 2 ^ 40) 1

theorem row_eq (n R : Nat) (e : List Nat) {d : Nat} (hd : d < 2 * R) :
    (gams n R e).getD d [] = (List.range (R - (d / 2 + 1))).map fun i => gN n R e d (d / 2 + 1 + i) := by
  unfold gams
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd, Option.map_some, Option.getD_some, gam, force_eq, normL_eq]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  dsimp only
  rw [CoefAux.getD_range _ _ hd, CoefAux.getD_range _ _ (show d / 2 + 1 + i < R by omega),
    CoefAux.getD_range _ _ (show 2 * (d / 2 + 1 + i) < 2 * R by omega),
    CoefAux.getD_range _ fact (show 2 * (d / 2 + 1 + i) - d < 2 * R by omega),
    CoefAux.getD_range _ _ (show 2 * (d / 2 + 1 + i) - d < 2 * R by omega), choose_quot (by omega), gN]

theorem term_le (hn : 0 < n) (hc : Coef c e tl) (δ : Nat → ℝ) {D : ℝ} (hD : sumTo n (fun i => δ i * δ i) ≤ D) {d r : Nat}
    (hr : r < e.length) (hR : r ≤ R) :
    co n c r d * co n c r d * ((fact d : ℝ) * nsq n d (contrPow n δ (2 * r - d) (evenI n))) * (2 ^ 440 * (n : ℝ) ^ R * (2 ^ 440 * (n : ℝ) ^ R))
      ≤ (gN n R e d r : ℝ) * (gN n R e d r : ℝ) * D ^ (2 * r - d) := by
  have hK : Share n (fun m => ((dfact ((m + 1) / 2) : Nat) : ℝ) / ((n ^ ((m + 1) / 2) : Nat) : ℝ)) :=
    fun m π hπ => count_par_le hn m π hπ
  have D0 : 0 ≤ D := Std.le_trans (sumTo_nonneg fun i _ => sq_nn _) hD
  have f0 := Noise.cast_nonneg (K := ℝ) (fact d)
  have a := mul_le_left f0 (ShiftAux.nsq_contrPow_le hK δ hD d (2 * r - d))
  rw [← Semiring.mul_assoc (fact d : ℝ) (_ * _)] at a
  have b := alg (C := (choose (2 * r) (2 * r - d) : ℝ)) (Q := (n : ℝ) ^ (R - r)) (g_sq hn hc hr) a (k_sq hn d) (t_sq (2 * r - d))
    (mul_nonneg' f0 (nsq_nonneg _ _ _))
    (mul_nonneg' f0 (mul_nonneg' (div_nn (Noise.cast_nonneg _) (Noise.cast_nonneg _)) (pow_nonneg' (Noise.cast_nonneg _) _)))
    (Noise.cast_nonneg _) (pow_nonneg' D0 _) (Std.le_of_lt (two_pos' 40))
  have e1 : (2 : ℝ) ^ 440 * (n : ℝ) ^ R = 2 ^ 400 * (n : ℝ) ^ r * (n : ℝ) ^ (R - r) * 2 ^ 40 := by
    have : (n : ℝ) ^ R = (n : ℝ) ^ r * (n : ℝ) ^ (R - r) := by rw [← Semiring.pow_add]; congr 1; omega
    rw [this, show (440 : Nat) = 400 + 40 from rfl, Semiring.pow_add]
    generalize (2 : ℝ) ^ 400 = x
    generalize (2 : ℝ) ^ 40 = y
    grind
  rw [e1, gN, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, cast_pow n (R - r)]
  exact b

theorem pow_par {w D : ℝ} (hw : w * w = D) (d i : Nat) :
    w ^ (2 * (d / 2 + 1 + i) - d) = w ^ (2 - d % 2) * D ^ i := by
  rw [show 2 * (d / 2 + 1 + i) - d = (2 - d % 2) + 2 * i by omega, Semiring.pow_add, Noise.pow_mul', Semiring.pow_two, hw]

theorem deg_le (hn : 0 < n) (hc : Coef c e tl) (hR : R ≤ e.length) (δ : Nat → ℝ) {u v : Nat} (hv : 0 < v)
    (hδ : sumTo n (fun i => δ i * δ i) * (v : ℝ) ≤ (u : ℝ)) {d : Nat} (hd : d < 2 * R) :
    (fact d : ℝ) * nsq n d (psi n R c δ d) * ((v : ℝ) * (2 ^ 440 * (n : ℝ) ^ R) * ((v : ℝ) * (2 ^ 440 * (n : ℝ) ^ R)))
      ≤ ((if d % 2 = 0 then u * u else u * v : Nat) : ℝ)
        * ((horner u v ((gams n R e).getD d []) : ℝ) * (horner u v ((gams n R e).getD d []) : ℝ)) := by
  have vp := Noise.cast_pos (K := ℝ) hv
  obtain ⟨D, hDv⟩ : ∃ D : ℝ, D * (v : ℝ) = (u : ℝ) := ⟨(u : ℝ) / (v : ℝ), Field.div_mul_cancel (by grind)⟩
  have hD : sumTo n (fun i => δ i * δ i) ≤ D := Noise.le_of_mul_le vp (by rw [← hDv] at hδ; grind)
  have D0 : 0 ≤ D := Std.le_trans (sumTo_nonneg fun i _ => sq_nn _) hD
  obtain ⟨w0, hw⟩ := sqrt_spec D0
  generalize sqrt D = w at w0 hw
  have Sp : (0 : ℝ) < 2 ^ 440 * (n : ℝ) ^ R := mul_pos' (two_pos' 440) (Noise.pow_pos' (Noise.cast_pos hn) R)
  have tl' := fun i (hi : i < R - (d / 2 + 1)) => term_le (R := R) hn hc δ hD (d := d) (r := d / 2 + 1 + i) (by omega) (by omega)
  have hz := horner_ge hv D0 hDv ((gams n R e).getD d [])
  have hz0 := Noise.cast_nonneg (K := ℝ) (horner u v ((gams n R e).getD d []))
  generalize ((horner u v ((gams n R e).getD d []) : Nat) : ℝ) = h at *
  rw [row_eq n R e hd, List.length_map, List.length_range, sumTo_congr (g := fun i => (gN n R e d (d / 2 + 1 + i) : ℝ) * D ^ i) (fun i hi => by
    rw [at', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some])] at hz
  generalize (2 : ℝ) ^ 440 * (n : ℝ) ^ R = S at *
  have P := (pos_sumVec n d).weight (w := fun _ => (fact d : ℝ) * (S * S)) (fun _ => mul_nonneg' (Noise.cast_nonneg _) (sq_nn S))
  have M := P.mink_sum 1 (by decide) (R - (d / 2 + 1))
    (fun i x => co n c (d / 2 + 1 + i) d * contrPow n δ (2 * (d / 2 + 1 + i) - d) (evenI n) x)
    (fun i => w ^ (2 - d % 2) * ((gN n R e d (d / 2 + 1 + i) : ℝ) * D ^ i))
    (fun i _ => mul_nonneg' (pow_nonneg' w0 _) (mul_nonneg' (Noise.cast_nonneg _) (pow_nonneg' D0 _))) (fun i hi => by
      have a := tl' i hi
      have b : D ^ (2 * (d / 2 + 1 + i) - d) = w ^ (2 - d % 2) * D ^ i * (w ^ (2 - d % 2) * D ^ i) := by
        rw [← pow_par hw, ← CommSemiring.mul_pow, hw]
      rw [b, nsq] at a
      show sumVec n d _ ≤ _
      rw [sq_eq, sumVec_congr (G := fun x => co n c (d / 2 + 1 + i) d * co n c (d / 2 + 1 + i) d * ((fact d : ℝ) * (S * S)) *
        (contrPow n δ (2 * (d / 2 + 1 + i) - d) (evenI n) x * contrPow n δ (2 * (d / 2 + 1 + i) - d) (evenI n) x))
        (fun x _ _ => by dsimp only; rw [sq_eq]; grind), sumVec_mul_left]
      exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans a (Std.le_of_eq (by grind))))
  have M' : (fact d : ℝ) * (S * S) * nsq n d (psi n R c δ d)
      ≤ sumTo (R - (d / 2 + 1)) (fun i => w ^ (2 - d % 2) * ((gN n R e d (d / 2 + 1 + i) : ℝ) * D ^ i)) ^ (2 * 1) := by
    refine Std.le_trans (Std.le_of_eq ?_) M
    rw [nsq, ← sumVec_mul_left]
    exact sumVec_congr fun x _ _ => by dsimp only; rw [sq_eq]; rfl
  rw [sumTo_mul_left, sq_eq] at M'
  have s0 : 0 ≤ sumTo (R - (d / 2 + 1)) (fun i => (gN n R e d (d / 2 + 1 + i) : ℝ) * D ^ i) :=
    sumTo_nonneg fun i _ => mul_nonneg' (Noise.cast_nonneg _) (pow_nonneg' D0 _)
  have hh := Noise.mul_le_mul4 s0 hz s0 hz
  have ww : w ^ (2 - d % 2) * w ^ (2 - d % 2) * ((v : ℝ) * (v : ℝ)) = ((if d % 2 = 0 then u * u else u * v : Nat) : ℝ) := by
    rw [← CommSemiring.mul_pow, hw]
    split
    · rw [show 2 - d % 2 = 2 by omega, Noise.cast_mul, ← hDv, Semiring.pow_two]; grind
    · rw [show 2 - d % 2 = 1 by omega, Noise.cast_mul, ← hDv, Semiring.pow_one]; grind
  rw [← ww]
  have k1 := mul_le_right (sq_nn (v : ℝ)) M'
  have k2 := mul_le_left (mul_nonneg' (sq_nn (w ^ (2 - d % 2))) (sq_nn (v : ℝ))) hh
  generalize w ^ (2 - d % 2) = x at *
  generalize sumTo (R - (d / 2 + 1)) (fun i => (gN n R e d (d / 2 + 1 + i) : ℝ) * D ^ i) = Z at *
  generalize nsq n d (psi n R c δ d) = X at *
  exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans k1 (Std.le_trans (Std.le_of_eq (by grind)) k2))

theorem rat_spec {s : Rat} (hs : 0 ≤ s) : ofRat s * (s.den : ℝ) = (s.num.toNat : ℝ) := by
  have a : s * (s.den : Rat) = ((s.num.toNat : Nat) : Rat) := by
    rw [← Rat.intCast_natCast s.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 hs)]
    have t := Rat.mkRat_eq_div s.num s.den
    rw [Rat.mkRat_self] at t
    have d : ((s.den : Nat) : Rat) ≠ 0 := by have := s.den_nz; simpa using this
    have u : (s.num : Rat) / (s.den : Rat) * (s.den : Rat) = (s.num : Rat) := Rat.div_mul_cancel d
    rwa [← t] at u
  rw [← Real.ofRat_natCast, ← Real.ofRat_natCast, ← Real.ofRat_mul, a]

theorem lim_polys (g : GSeq) (n T : Nat) (ψ : Nat → List Nat → ℝ) :
    IsLim (fun N => g.E n N fun y => sumTo T fun d => poly 1 n d (ψ d) y) (sumTo T fun d => if d = 0 then ψ d [] else 0) := by
  refine lim_congr (lim_sumTo T (x := fun N d => g.E n N (poly 1 n d (ψ d))) fun d _ => g.lim_one n d (ψ d)) (ev_of_forall fun N => ?_)
  exact ((g.mean_E n N).sumTo T fun d y => poly 1 n d (ψ d) y).symm
end Sh
open Sh

theorem main_mean (h : Hada n U) (h0 : c 0 = 0) (g : GSeq) (R : Nat) : IsLim (fun N => g.E n N (main n U c R)) 0 := by
  have a := lim_sumTo R (x := fun N r => Sh.gr n c r * g.E n N (Am n (2 * r))) (y := fun r => Sh.gr n c r * if 2 * r = 0 then evenI n [] else 0)
    fun r _ => IsLim.smul _ (g.lim_one n (2 * r) (evenI n))
  rw [sumTo_eq_zero (f := fun r => Sh.gr n c r * if 2 * r = 0 then evenI n [] else 0) (fun r _ => by
    split
    · rw [Sh.gr, show 2 * r = 0 by omega, h0]; grind
    · exact Semiring.mul_zero _)] at a
  refine lim_congr a (ev_of_forall fun N => ?_)
  rw [show main n U c R = fun y => sumTo R fun r => Sh.gr n c r * Am n (2 * r) y from funext (main_eq h),
    (g.mean_E n N).sumTo R fun r y => Sh.gr n c r * Am n (2 * r) y]
  exact sumTo_congr fun r _ => ((g.mean_E n N).smul _ _).symm

theorem shift_of (h : Hada n U) (hc : Coef c e tl) (hR : R ≤ e.length) (g : GSeq) {u v : Nat} (hv : 0 < v) {s z : Rat} (hs : 0 ≤ s) (hz : 0 ≤ z)
    (ok : shiftOk n R (gams n R e) u v s z = true) (δ : Nat → ℝ) (hδ : sumTo n (fun i => δ i * δ i) * (v : ℝ) ≤ (u : ℝ)) :
    NormEv g n 1 (fun _ y => main n U c R (fun i => y i + δ i) - main n U c R y) (ofRat s) ∧
    ∃ m, IsLim (fun N => g.E n N fun y => main n U c R (fun i => y i + δ i) - main n U c R y) m ∧ ab m ≤ ofRat z := by
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 ok
  have o1 := of_ble o1
  have o2 := of_ble o2
  have dl := fun d (hd : d < 2 * R) => deg_le h.1 hc hR δ hv hδ hd
  have Sp : (0 : ℝ) < (v : ℝ) * (2 ^ 440 * (n : ℝ) ^ R) :=
    mul_pos' (Noise.cast_pos hv) (mul_pos' (two_pos' 440) (Noise.pow_pos' (Noise.cast_pos h.1) R))
  have eS : ((v * (2 ^ 440 * n ^ R) : Nat) : ℝ) = (v : ℝ) * (2 ^ 440 * (n : ℝ) ^ R) := by
    rw [Noise.cast_mul, Noise.cast_mul, two_pow_cast, cast_pow n]
  rw [Noise.cast_mul, Noise.cast_mul, cast_pow s.den, cast_pow s.num.toNat, cast_pow (v * _), eS, cast_sumTo, ← rat_spec hs] at o1
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul z.num.toNat, eS, ← rat_spec hz] at o2
  simp only [diff_eq h]
  have s0 := ofRat_nonneg hs
  have z0 := ofRat_nonneg hz
  have sd := Noise.cast_pos (K := ℝ) s.den_pos
  have zd := Noise.cast_pos (K := ℝ) z.den_pos
  generalize (v : ℝ) * (2 ^ 440 * (n : ℝ) ^ R) = S at *
  refine ⟨normEv_orth g n (2 * R) _ (sym_psi n R c δ) s0 ?_, _, lim_polys g n (2 * R) _, ?_⟩
  · have a := sumTo_le dl
    rw [sumTo_mul_right] at a
    rw [sumTo_congr (g := fun d => ((if d % 2 = 0 then u * u else u * v : Nat) : ℝ)
        * ((horner u v ((gams n R e).getD d []) : ℝ) * (horner u v ((gams n R e).getD d []) : ℝ))) (fun d _ => by
      rw [force_eq, Noise.cast_mul, Noise.cast_mul (horner _ _ _)]), Semiring.pow_two, Semiring.pow_two, Semiring.pow_two] at o1
    have b := Std.le_trans (mul_le_right (sq_nn (s.den : ℝ)) a) o1
    apply Noise.le_of_mul_le (mul_pos' (mul_pos' Sp Sp) (mul_pos' sd sd))
    generalize sumTo (2 * R) (fun m => (fact m : ℝ) * nsq n m (psi n R c δ m)) = X at *
    exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans b (Std.le_of_eq (by grind)))
  · by_cases hR0 : R = 0
    · rw [hR0, Nat.mul_zero, sumTo_zero, ab_of_nonneg (Std.le_refl _)]; exact z0
    · rw [sumTo_single (2 * R) 0 _ (by omega) (fun i _ hi => if_neg hi), if_pos rfl]
      have a := dl 0 (by omega)
      rw [if_pos rfl, Noise.cast_mul u u, show fact 0 = 1 from rfl, Noise.cast_one, Semiring.one_mul, nsq, sumVec_zero, ← ab_sq] at a
      have h0 := Noise.cast_nonneg (K := ℝ) (horner u v ((gams n R e).getD 0 []))
      have u0 := Noise.cast_nonneg (K := ℝ) u
      generalize ((horner u v ((gams n R e).getD 0 []) : Nat) : ℝ) = x at *
      generalize ab (psi n R c δ 0 []) = m at *
      have b : m * S ≤ (u : ℝ) * x := le_of_pow_le 1 (mul_nonneg' u0 h0) (by
        rw [Semiring.pow_succ, Semiring.pow_one, Semiring.pow_succ, Semiring.pow_one]
        exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans a (Std.le_of_eq (by grind))))
      have d := Std.le_trans (mul_le_right (Std.le_of_lt zd) b) o2
      apply Noise.le_of_mul_le (mul_pos' Sp zd)
      exact Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans d (Std.le_of_eq (by grind)))
end Lighter.Po
