import Model.Reject.Model
import Model.Reject.Chi2
import Model.Smooth.ThetaNum
set_option linter.unusedSectionVars false
namespace Rej.ChiAux
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp

set_option exponentiation.threshold 400
attribute [local irreducible] tabN allN

noncomputable def SS : ℝ := ((2 ^ 128 : Nat) : ℝ)
theorem SS_pos : 0 < SS := Noise.cast_pos (Nat.two_pow_pos 128)
theorem SS_eq : SS = 340282366920938463463374607431768211456 := Noise.cast_lit 340282366920938463463374607431768211456

theorem mulU_ge {x y : ℝ} {a b : Nat} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x * SS ≤ (a : ℝ)) (hb : y * SS ≤ (b : ℝ)) :
    x * y * SS ≤ ((mulU a b : Nat) : ℝ) := by
  have p := SS_pos
  have h1 := Noise.mul_le_mul4 (mul_nonneg' hx (Std.le_of_lt p)) ha (mul_nonneg' hy (Std.le_of_lt p)) hb
  have h2 := Noise.le_div_succ_mul_cast (K := ℝ) (a * b) (Nat.two_pow_pos 128)
  rw [Noise.cast_mul] at h2
  apply Noise.le_of_mul_le p
  unfold mulU
  rw [show ((2 ^ 128 : Nat) : ℝ) = SS from rfl] at h2
  generalize ((a * b / 2 ^ 128 + 1 : Nat) : ℝ) = U at *
  grind

theorem RR_ge {lam : ℝ} {l : Nat} (h0 : 0 ≤ lam) (h : lam * SS ≤ (l : ℝ)) (j : Nat) :
    lam ^ (2 * j + 1) * SS ≤ ((RR l j : Nat) : ℝ) := by
  induction j with
  | zero => rw [show 2 * 0 + 1 = 1 from rfl, Semiring.pow_one]; exact h
  | succ j ih =>
    have := mulU_ge (pow_nonneg' h0 _) (mul_nonneg' h0 h0) ih (mulU_ge h0 h0 h h)
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, Semiring.mul_assoc (lam ^ _)]
    exact this

theorem GG_ge {lam : ℝ} {l : Nat} (h0 : 0 ≤ lam) (h : lam * SS ≤ (l : ℝ)) (j : Nat) :
    lam ^ (j * j) * SS ≤ ((GG l j : Nat) : ℝ) := by
  induction j with
  | zero => rw [show 0 * 0 = 0 from rfl, Semiring.pow_zero, Semiring.one_mul]; exact Std.le_refl _
  | succ j ih =>
    have := mulU_ge (pow_nonneg' h0 _) (pow_nonneg' h0 _) ih (RR_ge h0 h j)
    rw [show (j + 1) * (j + 1) = j * j + (2 * j + 1) by grind, Semiring.pow_add]
    exact this

theorem lam_le : exp (-(182 / 167767695 : ℝ)) * SS ≤ ((lamN : Nat) : ℝ) := by
  have a := (exp_neg_bounds (x := (182 / 167767695 : ℝ)) (by grind) (by grind)).2
  have b := mul_le_right (Std.le_of_lt SS_pos) a
  rw [show ((lamN : Nat) : ℝ) = 340281997771459554606705594037025887460 from Noise.cast_lit _]
  refine Std.le_trans b ?_
  rw [SS_eq]; grind

theorem mu_le : exp (21039200 / 15434627940 : ℝ) * SS ≤ ((muN : Nat) : ℝ) := by
  have a := (exp_neg_bounds (x := (21039200 / 15434627940 : ℝ)) (by grind) (by grind)).1
  have e := exp_mul_exp_neg (21039200 / 15434627940 : ℝ)
  have p := exp_pos (21039200 / 15434627940 : ℝ)
  have b := mul_le_left (Std.le_of_lt p) a
  rw [show ((muN : Nat) : ℝ) = 340746527798686713862509514540430921046 from Noise.cast_lit _, SS_eq]
  rw [e] at b
  generalize exp (21039200 / 15434627940 : ℝ) = E at *
  grind

theorem natAbs_sq (j : Int) : ((j.natAbs * j.natAbs : Nat) : ℝ) = (j : ℝ) * (j : ℝ) := by
  rw [← Ring.intCast_natCast, Int.natAbs_mul_self, Ring.intCast_mul]

noncomputable def gw (j : Int) : ℝ := exp (-(182 / 167767695 * ((j : ℝ) * (j : ℝ))))
noncomputable def ww (k : Int) : ℝ := exp (21039200 / 15434627940 * ((k : ℝ) * (k : ℝ)))

theorem gw_pow (j : Int) : gw j = exp (-(182 / 167767695 : ℝ)) ^ (j.natAbs * j.natAbs) := by
  rw [← exp_nat_mul, natAbs_sq, gw]; congr 1; grind
theorem ww_le (k : Int) : ww k * SS ≤ ((GG muN k.natAbs : Nat) : ℝ) := by
  have := GG_ge (Std.le_of_lt (exp_pos _)) mu_le k.natAbs
  rw [← exp_nat_mul, natAbs_sq] at this
  rw [ww, CommSemiring.mul_comm (21039200 / 15434627940 : ℝ)]; exact this

noncomputable def ext (f : Nat → Nat) (z : Int) : ℝ := if 0 ≤ z then ((f z.toNat : Nat) : ℝ) else 0
theorem ext_nonneg (f : Nat → Nat) (z : Int) : 0 ≤ ext f z := by
  unfold ext; split
  · exact Noise.cast_nonneg _
  · exact Std.le_refl _
theorem ext_shf (a : Nat) (f : Nat → Nat) (z : Int) : ext (shf a f) z = ext f (z - a) := by
  unfold ext shf
  by_cases h : 0 ≤ z - a
  · rw [if_pos (by omega), if_pos h, if_pos (by omega), show z.toNat - a = (z - a).toNat by omega]
  · rw [if_neg h]; split
    · rw [if_neg (by omega)]; exact Noise.cast_zero
    · rfl
theorem ext_add (f g : Nat → Nat) (z : Int) : ext (fun i => f i + g i) z = ext f z + ext g z := by
  unfold ext; split
  · exact Noise.cast_add _ _
  · grind

theorem gw_le (j : Int) : gw j * 18446744073709551616 ≤ ext tabF (j + 6000) + 256 := by
  have p : 0 < gw j := exp_pos _
  by_cases h : j.natAbs ≤ 6000
  · have t := Noise.cast_le (K := ℝ) (le_tabF h)
    have g := GG_ge (Std.le_of_lt (exp_pos _)) lam_le j.natAbs
    rw [← gw_pow, SS_eq] at g
    have one : gw j ≤ 1 := by
      have := sq_nn (j : ℝ)
      rw [← exp_zero]; exact exp_le_exp (by grind)
    have d := Noise.le_div_succ_mul_cast (K := ℝ) (GG lamN j.natAbs) (Nat.two_pow_pos 64)
    have e64 : ((2 ^ 64 : Nat) : ℝ) = 18446744073709551616 := Noise.cast_lit 18446744073709551616
    have c : gw j * 18446744073709551616 ≤ ((TT j.natAbs : Nat) : ℝ) := by
      unfold TT clamp
      rcases Nat.le_total (GG lamN j.natAbs / 2 ^ 64 + 1) (2 ^ 64) with m | m
      · rw [Nat.min_eq_left m]; rw [e64] at d
        generalize ((GG lamN j.natAbs / 2 ^ 64 + 1 : Nat) : ℝ) = U at *
        grind
      · rw [Nat.min_eq_right m, e64]; grind
    unfold ext; rw [if_pos (by omega)]; grind
  · have s : ((36000000 : Nat) : ℝ) ≤ ((j.natAbs * j.natAbs : Nat) : ℝ) :=
      Noise.cast_le (Nat.mul_le_mul (show 6000 ≤ j.natAbs by omega) (show 6000 ≤ j.natAbs by omega))
    rw [natAbs_sq, Noise.cast_lit] at s
    have b := exp_neg_le_two_pow (x := 182 / 167767695 * ((j : ℝ) * (j : ℝ))) 56 (by rw [Noise.cast_lit]; grind)
    rw [show ((2 ^ 56 : Nat) : ℝ) = 72057594037927936 from Noise.cast_lit 72057594037927936] at b
    have := ext_nonneg tabF (j + 6000)
    unfold gw; grind

def chs (a : Nat → Int) : List Int → Int
  | [] => 0
  | s :: l => (a 0 * s + (a 0).natAbs) / 2 + chs (fun i => a (i + 1)) l
def absS (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => (a 0).natAbs + absS (fun i => a (i + 1)) n

theorem two_chs (sg : List Int) : ∀ a : Nat → Int, (∀ x ∈ sg, IsSign x) → 2 * chs a sg = ipL a sg + absS a sg.length := by
  induction sg with
  | nil => intro _ _; rfl
  | cons s l ih =>
    intro a h
    have := ih (fun i => a (i + 1)) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [chs, ipL, List.length_cons, absS]
    rcases h s (List.mem_cons_self ..) with e | e <;> subst e <;> omega

theorem sgn_ext (n : Nat) : ∀ (a : Nat → Int) (f : Nat → Nat) (z : Int),
    expPow sgnR n (fun sg => ext f (z - chs a sg)) * 2 ^ n = ext (sgnF a n f) z := by
  induction n with
  | zero => intro a f z; simp only [expPow, chs, sgnF]; rw [Int.sub_zero, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih =>
    intro a f z
    have h := ih (fun i => a (i + 1)) (fun i => f i + shf (a 0).natAbs f i) z
    simp only [ext_add, ext_shf] at h
    rw [(mean_sgn.pow n).add] at h
    simp only [expPow, sgnR, chs, sgnF]
    rw [← h, Semiring.pow_succ]
    rcases Int.le_total 0 (a 0) with c | c
    · have e1 : ∀ w : Int, z - ((a 0 * 1 + (a 0).natAbs) / 2 + w) = z - w - (a 0).natAbs := fun w => by omega
      have e2 : ∀ w : Int, z - ((a 0 * -1 + (a 0).natAbs) / 2 + w) = z - w := fun w => by omega
      simp only [e1, e2]; grind
    · have e1 : ∀ w : Int, z - ((a 0 * 1 + (a 0).natAbs) / 2 + w) = z - w := fun w => by omega
      have e2 : ∀ w : Int, z - ((a 0 * -1 + (a 0).natAbs) / 2 + w) = z - w - (a 0).natAbs := fun w => by omega
      simp only [e1, e2]; grind

theorem row_le (m : Int) (off : Nat) (h : absS (wAt m) 14 = 2 * (33843 - off)) (y : Int) :
    expPow sgnR 14 (fun sg => gw (y - en (sg.getD · 0) m)) * (18446744073709551616 * 16384)
      ≤ ext (rowF m off) (y + 39843) + 256 * 16384 := by
  have a := expPow_mono_supp IsSign sgnR_mono (n := 14)
    (F := fun sg => 18446744073709551616 * gw (y - en (sg.getD · 0) m))
    (G := fun sg => ext tabF (y + 39843 - off - chs (wAt m) sg) + 256) (fun l hl hs => by
      have t := two_en hl hs m
      have c := two_chs l (wAt m) hs
      rw [hl, h] at c
      have := gw_le (y - en (l.getD · 0) m)
      rw [show y - en (l.getD · 0) m + 6000 = y + 39843 - off - chs (wAt m) l by omega] at this
      grind)
  rw [(mean_sgn.pow 14).smul, (mean_sgn.pow 14).add, (mean_sgn.pow 14).const] at a
  have b := sgn_ext 14 (wAt m) tabF (y + 39843 - off)
  rw [rowF, ext_shf, ← b]
  generalize expPow sgnR 14 (fun sg => ext tabF (y + 39843 - off - chs (wAt m) sg)) = X at *
  generalize expPow sgnR 14 (fun sg => gw (y - en (sg.getD · 0) m)) = Y at *
  grind

noncomputable def pR (y : Int) : ℝ := enR (fun e => gw (y - e))
theorem pR_nonneg (y : Int) : 0 ≤ pR y := (Pos.of_mean mean_en).nonneg (fun _ => Std.le_of_lt (exp_pos _))

theorem pR_le (i : Nat) : pR ((i : Int) - 39843) * 38685626227668133590597632 ≤ ((dig (allN tabN) i : Nat) : ℝ) := by
  have e : pR ((i : Int) - 39843) = _ :=
    bits_seven (fun nb => expPow sgnR 14 (fun sg => gw ((i : Int) - 39843 - en (sg.getD · 0) nb)))
  have r0 := row_le 0 5798 (by decide) ((i : Int) - 39843)
  have r1 := row_le 1 10772 (by decide) ((i : Int) - 39843)
  have r2 := row_le 2 13840 (by decide) ((i : Int) - 39843)
  have r3 := row_le 3 15200 (by decide) ((i : Int) - 39843)
  have r4 := row_le 4 15448 (by decide) ((i : Int) - 39843)
  have r5 := row_le 5 13726 (by decide) ((i : Int) - 39843)
  have r6 := row_le 6 7364 (by decide) ((i : Int) - 39843)
  have r7 := row_le 7 0 (by decide) ((i : Int) - 39843)
  have z : ∀ f, ext f ((i : Int) - 39843 + 39843) = ((f i : Nat) : ℝ) := fun f => by
    unfold ext; rw [if_pos (by omega), show ((i : Int) - 39843 + 39843).toNat = i by omega]
  rw [z] at r0 r1 r2 r3 r4 r5 r6 r7
  rw [e, dig, rep_all.digit allF_lt, allF]
  simp only [Noise.cast_add, Noise.cast_mul]
  rw [show ((2 ^ 29 : Nat) : ℝ) = 536870912 from Noise.cast_lit 536870912, Noise.cast_lit 1, Noise.cast_lit 7, Noise.cast_lit 21, Noise.cast_lit 35]
  grind

theorem symSum_succ (K : Nat) (f : Int → ℝ) : symSum (K + 1) f = symSum K f + (f ((K + 1 : Nat) : Int) + f (-((K + 1 : Nat) : Int))) := by
  unfold symSum
  rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by omega, sumTo_succ, sumTo_succ',
    sumTo_congr (g := fun i : Nat => f ((i : Int) - K)) (fun i _ => by congr 1; omega),
    show ((2 * K + 1 + 1 : Nat) : Int) - ((K + 1 : Nat) : Int) = ((K + 1 : Nat) : Int) by omega,
    show ((0 : Nat) : Int) - ((K + 1 : Nat) : Int) = -((K + 1 : Nat) : Int) by omega]
  grind

theorem term_le (k : Int) (i : Nat) (h : (i : Int) - 39843 = 340 * k) :
    ww k * (pR (340 * k) * pR (340 * k)) * (SS * (38685626227668133590597632 * 38685626227668133590597632))
      ≤ ((GG muN k.natAbs : Nat) : ℝ) * (((dig (allN tabN) i : Nat) : ℝ) * ((dig (allN tabN) i : Nat) : ℝ)) := by
  have a := pR_le i
  rw [h] at a
  have p := mul_nonneg' (pR_nonneg (340 * k)) (show (0 : ℝ) ≤ 38685626227668133590597632 by grind)
  have b := Noise.mul_le_mul4 p a p a
  have w : 0 ≤ ww k * SS := mul_nonneg' (Std.le_of_lt (exp_pos _)) (Std.le_of_lt SS_pos)
  have c := Noise.mul_le_mul4 w (ww_le k) (mul_nonneg' p p) b
  refine Std.le_trans ?_ c
  generalize pR (340 * k) = P; generalize ww k = Wk; generalize SS = S
  grind

theorem quad_real (K : Nat) (hK : K ≤ 110) :
    symSum K (fun k => ww k * (pR (340 * k) * pR (340 * k))) * (SS * (38685626227668133590597632 * 38685626227668133590597632))
      ≤ ((quadS (allN tabN) K : Nat) : ℝ) := by
  induction K with
  | zero =>
    have t := term_le 0 39843 (by decide)
    unfold symSum
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, sumTo_succ, sumTo_zero, Semiring.add_comm, Semiring.add_zero, quadS, Noise.cast_mul, Noise.cast_mul]
    exact t
  | succ K ih =>
    have a := ih (by omega)
    have b := term_le ((K + 1 : Nat) : Int) (39843 + 340 * (K + 1)) (by omega)
    have c := term_le (-((K + 1 : Nat) : Int)) (39843 - 340 * (K + 1)) (by omega)
    rw [Int.natAbs_neg] at c
    rw [Int.natAbs_natCast] at b c
    rw [symSum_succ, quadS, term2, Noise.cast_add, Noise.cast_mul, Noise.cast_add, Noise.cast_mul, Noise.cast_mul]
    generalize SS * (38685626227668133590597632 * 38685626227668133590597632) = Z at *
    generalize ww ((K + 1 : Nat) : Int) * _ = A at *
    generalize ww (-((K + 1 : Nat) : Int)) * _ = B at *
    grind

theorem quad_bound : symSum 110 (fun k => ww k * (pR (340 * k) * pR (340 * k))) ≤ 52182175 / 100000000 := by
  have a := quad_real 110 (Nat.le_refl _)
  have b := Noise.cast_le (K := ℝ) quad_le
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_lit 52182175, show ((10 ^ 8 : Nat) : ℝ) = 100000000 from Noise.cast_lit 100000000,
    show ((2 ^ 298 : Nat) : ℝ) = 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
      from Noise.cast_lit 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344] at b
  rw [SS_eq] at a
  generalize ((quadS (allN tabN) 110 : Nat) : ℝ) = Q at *
  generalize symSum 110 _ = X at *
  grind

end Rej.ChiAux
