import Model.Lighter.PoBase
import Model.Lighter.PoCoef1
import Model.Lighter.Trunc
/-! From the checks to the bounds on the coefficients. -/
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
set_option exponentiation.threshold 500
variable {p : Part} {L : Rat}
/-- The scale from vd times an entry to xi. -/
noncomputable def sc (p : Part) (L : Rat) : ℝ := sqrt (p.n : ℝ) / p.sv L / ((var p L).den : ℝ)

structure Scales (p : Part) (L : Rat) : Prop where
  vd : (0 : ℝ) < ((var p L).den : ℝ)
  vn : (0 : ℝ) < ((var p L).num.toNat : ℝ)
  ad : (0 : ℝ) < ((1 + p.al).den : ℝ)
  an : (0 : ℝ) < ((1 + p.al).num.toNat : ℝ)
  r2 : p.r2 * ((1 + p.al).num.toNat : ℝ) = ((1 + p.al).den : ℝ)
  sq : sc p L * sc p L * (((var p L).num.toNat : ℝ) * ((var p L).den : ℝ)) = p.r2
  xi : ∀ e : Int, p.xi L e = sc p L * ((e : ℝ) * ((var p L).den : ℝ))

theorem scales (h : p.Ok L) : Scales p L := by
  obtain ⟨a1, _, g1, _, _, _, l1, _⟩ := h.num
  have np : (0 : ℝ) < (p.n : ℝ) := Noise.cast_pos (by have := (Part.n_range h).1; omega)
  have gp : (0 : ℝ) < (p.G : ℝ) := Noise.cast_pos (by omega)
  have lq : (0 : Rat) < L := Std.lt_of_lt_of_le (by decide +kernel) l1
  have lp : (0 : ℝ) < ofRat L := (Real.ofRat_lt (r := 0)).2 lq
  have aq : (0 : Rat) < 1 + p.al := by grind
  have ap : (0 : ℝ) < ofRat (1 + p.al) := (Real.ofRat_lt (r := 0)).2 aq
  have ev : ofRat (var p L) = (p.G : ℝ) * ofRat L / (p.n : ℝ) := by
    rw [var, Real.ofRat_div, Real.ofRat_mul, Real.ofRat_natCast, Real.ofRat_natCast]
  have ev' : ofRat (var p L) * (p.n : ℝ) = (p.G : ℝ) * ofRat L := by rw [ev]; exact Field.div_mul_cancel (by grind)
  have vp : (0 : ℝ) < ofRat (var p L) := by
    rw [ev, Field.div_eq_mul_inv]; exact mul_pos' (mul_pos' gp lp) (Noise.inv_pos' np)
  have v := rat_parts (x := var p L) ((Real.ofRat_le (r := 0)).1 (Std.le_of_lt vp))
  have a := rat_parts (x := 1 + p.al) (Std.le_of_lt aq)
  have r : p.r2 * ofRat (1 + p.al) = 1 := by
    rw [Part.r2, Real.ofRat_div, Real.ofRat_one]; exact Field.div_mul_cancel (by grind)
  have s0 : (0 : ℝ) < p.sv L := by have := (Part.sv_range h).1; grind
  have s1 := Part.sv_sq h
  have q := (sqrt_spec (Std.le_of_lt np)).2
  have d1 : sc p L * ((var p L).den : ℝ) = sqrt (p.n : ℝ) / p.sv L := Field.div_mul_cancel (by have := v.2; grind)
  have d2 : sqrt (p.n : ℝ) / p.sv L * p.sv L = sqrt (p.n : ℝ) := Field.div_mul_cancel (by grind)
  refine ⟨v.2, by rw [← v.1]; exact mul_pos' vp v.2, a.2, by rw [← a.1]; exact mul_pos' ap a.2, ?_, ?_, fun e => ?_⟩
  · rw [← a.1, ← Semiring.mul_assoc, r, Semiring.one_mul]
  · rw [← v.1]
    rw [← d1] at d2
    have ss := mul_pos' s0 s0
    generalize sc p L = x at *
    generalize ((var p L).den : ℝ) = D at *
    generalize ofRat (var p L) = w at *
    generalize sqrt (p.n : ℝ) = t at *
    generalize p.sv L = s at *
    have k : s * s * (x * x * (w * D * D)) = s * s * p.r2 := by
      calc s * s * (x * x * (w * D * D)) = (x * D * s) * (x * D * s) * w := by grind
        _ = s * s * p.r2 := by rw [d2, q, s1, ← ev']; grind
    exact Std.le_antisymm (Noise.le_of_mul_le ss (Std.le_of_eq k)) (Noise.le_of_mul_le ss (Std.le_of_eq k.symm))
  · have : p.xi L e = (e : ℝ) * (sqrt (p.n : ℝ) / p.sv L) := by rw [Part.xi]; grind
    rw [this, ← d1]; grind

noncomputable def AA (p : Part) (L : Rat) (d i : Nat) : ℝ := p.En (fun e => ((e : ℝ) * ((var p L).den : ℝ)) ^ i *
  He (((var p L).num.toNat : ℝ) * ((var p L).den : ℝ)) d ((e : ℝ) * ((var p L).den : ℝ))) * 2 ^ p.signs

theorem AA_rec (p : Part) (L : Rat) (d i : Nat) : AA p L (d + 2) i
    = AA p L (d + 1) (i + 1) - ((d : ℝ) + 1) * (((var p L).num.toNat : ℝ) * ((var p L).den : ℝ)) * AA p L d i := by
  unfold AA
  generalize ((var p L).num.toNat : ℝ) * ((var p L).den : ℝ) = V
  generalize ((var p L).den : ℝ) = D
  have l := (Part.mean_En p).toLinExp
  rw [show (fun e : Int => ((e : ℝ) * D) ^ i * He V (d + 2) ((e : ℝ) * D)) = fun e : Int => ((e : ℝ) * D) ^ (i + 1) * He V (d + 1) ((e : ℝ) * D)
      - ((d : ℝ) + 1) * V * (((e : ℝ) * D) ^ i * He V d ((e : ℝ) * D)) from funext fun e => by
      rw [WordsAux.He_two, Semiring.pow_succ]; grind, lin_sub l, l.smul]
  grind

theorem En_odd (h : p.Ok L) {F : Int → ℝ} (hF : ∀ e, F (-e) = -1 * F e) : p.En F = 0 := by
  have a := Part.En_neg h F
  rw [funext hF, (Part.mean_En p).toLinExp.smul] at a
  grind

theorem row0 (h : p.Ok L) (H : Nat) : RowIs (AA p L) (spread ((var p L).den * (var p L).den) (mom p H) 1) 0 (2 * H) := by
  have s := spread_spec ((var p L).den * (var p L).den) (mom p H) 1
  refine ⟨by rw [s.1, mom_length]; exact Nat.le_refl _, fun i hi => ?_⟩
  unfold AA
  simp only [He_zero, Semiring.mul_one]
  rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with e | e
  · have m := mom_spec h (show i / 2 < H by omega)
    rw [e, (s.2 _).1, Ring.intCast_natCast, Noise.cast_mul, Nat.one_mul, cast_pow, Noise.cast_mul]
    rw [at'] at m
    rw [← m, show (fun x : Int => ((x : ℝ) * ((var p L).den : ℝ)) ^ (2 * (i / 2))) = fun x : Int => (x : ℝ) ^ (2 * (i / 2))
        * (((var p L).den : ℝ) * ((var p L).den : ℝ)) ^ (i / 2) from funext fun x => by
        rw [CommSemiring.mul_pow, Noise.pow_mul' ((var p L).den : ℝ), Semiring.pow_two], lin_mul_right (Part.mean_En p).toLinExp]
    grind
  · rw [e, (s.2 _).2, Ring.intCast_zero, En_odd h fun x => by
      rw [Ring.intCast_neg, show -(x : ℝ) * ((var p L).den : ℝ) = -1 * ((x : ℝ) * ((var p L).den : ℝ)) by grind, CommSemiring.mul_pow,
        WordsAux.neg_one_pow, if_neg (by omega)], Semiring.zero_mul]

theorem row1 {l : List Int} {n : Nat} (h : RowIs (AA p L) l 0 n) : RowIs (AA p L) l.tail (0 + 1) (n - 1) := by
  refine ⟨by have := h.1; rw [List.length_tail]; omega, fun i hi => ?_⟩
  rw [tail_getD, h.2 (i + 1) (by omega)]
  unfold AA
  simp only [Nat.zero_add, He_zero, WordsAux.He_one, Semiring.mul_one, Semiring.pow_succ]

theorem cf_eq (h : p.Ok L) (d : Nat) : p.cf L d * 2 ^ p.signs = sc p L ^ d * AA p L d 0 := by
  have s := scales h
  unfold AA Part.cf
  rw [show (fun e => He p.r2 d (p.xi L e)) = fun e : Int => sc p L ^ d * (((e : ℝ) * ((var p L).den : ℝ)) ^ 0 *
      He (((var p L).num.toNat : ℝ) * ((var p L).den : ℝ)) d ((e : ℝ) * ((var p L).den : ℝ))) from funext fun e => by
      rw [s.xi, ← s.sq, He_scale, Semiring.pow_zero, Semiring.one_mul], (Part.mean_En p).toLinExp.smul, Semiring.mul_assoc]

theorem cf_odd (h : p.Ok L) {d : Nat} (hd : d % 2 = 1) : p.cf L d = 0 :=
  En_odd h fun e => by
    have s := scales h
    rw [show p.xi L (-e) = -p.xi L e by rw [s.xi, s.xi, Ring.intCast_neg]; grind, He_neg, WordsAux.neg_one_pow, if_neg (by omega)]

theorem e2_ct_le (p : Part) (L : Rat) (M d : Nat) : e2 (p.ct L M) d ≤ e2 (p.cf L) d := by
  by_cases c : 1 ≤ d ∧ d ≤ M
  · rw [e2, e2, Part.ct, if_pos c]; exact Std.le_refl _
  · have := Num.e2_nonneg (p.cf L) d
    rw [e2, Part.ct, if_neg c]; grind

theorem final_alg {c B a F S vn vd an ad r E T : ℝ} (j : Nat) (hF : 0 < F) (hS : 0 < S) (hvn : 0 < vn) (hvd : 0 < vd) (han : 0 < an)
    (h1 : c * S = a ^ (2 * j) * B) (h2 : a * a * (vn * vd) = r) (h3 : r * an = ad)
    (h : B * B * (vd * ad) ^ (2 * j) * T ≤ E * (vn * an) ^ (2 * j) * (S * S) * (vd * vd) ^ (2 * j) * F) : c * c / F * T ≤ E := by
  have k : (a * a) ^ (2 * j) * ((vn * an) ^ (2 * j) * (vd * vd) ^ (2 * j)) = (vd * ad) ^ (2 * j) := by
    rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, ← h3, ← h2]; congr 1; grind
  have d : c * c / F * F = c * c := Field.div_mul_cancel (by grind)
  have p1 := Noise.pow_pos' (mul_pos' hvn han) (2 * j)
  have p2 := Noise.pow_pos' (mul_pos' hvd hvd) (2 * j)
  rw [← k, CommSemiring.mul_pow a a] at h
  generalize a ^ (2 * j) = A at *
  generalize (vn * an) ^ (2 * j) = X at *
  generalize (vd * vd) ^ (2 * j) = Y at *
  generalize c * c / F = q at *
  apply Noise.le_of_mul_le (mul_pos' (mul_pos' (mul_pos' p1 (mul_pos' hS hS)) p2) hF)
  calc X * (S * S) * Y * F * (q * T) = (q * F) * (S * S) * (X * Y) * T := by grind
    _ = (c * S) * (c * S) * (X * Y) * T := by rw [d]; grind
    _ = B * B * (A * A * (X * Y)) * T := by rw [h1]; grind
    _ ≤ E * X * (S * S) * Y * F := h
    _ = X * (S * S) * Y * F * E := by grind

theorem coef_le (h : p.Ok L) {H : Nat} {e : List Nat} (h1 : coefOk p L (mom p H) e = true) {j : Nat} (hj : j < e.length) (h0 : j ≠ 0) :
    e2 (p.cf L) (2 * j) * 2 ^ 200 ≤ at' e j := by
  have s := scales h
  unfold coefOk at h1
  simp only [normI_eq, id, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, mom_length] at h1
  have hl := Nat.le_of_ble_eq_true h1.1
  have ck := of_ble ((h1.2 j hj).resolve_left h0)
  have b := heads_spec (AA_rec p L) (v := (((var p L).num.toNat * (var p L).den : Nat) : Int))
    (by rw [Ring.intCast_natCast, Noise.cast_mul]) e.length 0 (2 * H) _ _ (row0 h H) (row1 (row0 h H)) (by omega) j hj
  rw [Nat.zero_add] at b
  generalize (heads _ e.length 0 _ _).getD j 0 = B at b ck
  rw [Nat.pow_two, show 4 * j = 2 * (2 * j) by omega, Nat.pow_mul (var p L).den 2 (2 * j), Nat.pow_two (var p L).den, show 4 ^ p.signs = 2 ^ p.signs * 2 ^ p.signs by
    rw [← Nat.mul_pow]] at ck
  rw [Noise.cast_mul, Noise.cast_mul, ChiAux.natAbs_sq, b] at ck
  simp only [Noise.cast_mul, cast_pow, Noise.cast_lit 2] at ck
  exact final_alg j (PiecesAux.fact_pos' _) (two_pos' _) s.vn s.vd s.an (cf_eq h _) s.sq s.r2 ck

theorem tail_of (h : p.Ok L) {H : Nat} {t : Tail} (h2 : tailOk p L p.zb H t = true) (T : Nat) :
    sumTo T (fun i => e2 (p.cf L) (2 * H + i)) * 2 ^ 200 ≤ (t.tl : ℝ) := by
  have s := scales h
  unfold tailOk at h2
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h2
  have ex := TestAux.exp_pos_le _ _ _ (by omega) k4 k5
  have c1 := Noise.cast_le (K := ℝ) k1
  have c2 := Noise.cast_lt (K := ℝ) k2
  have c3 := Noise.cast_le (K := ℝ) k3
  have c6 := Noise.cast_le (K := ℝ) k6
  have c7 := Noise.cast_le (K := ℝ) k7
  rw [Noise.cast_mul (t.C * t.C), Noise.cast_sub (Nat.mul_le_mul (Nat.le_of_lt k2) (Nat.le_of_lt k2))] at c6
  simp only [Noise.cast_mul, Noise.cast_add, cast_pow, Noise.cast_lit 2] at c1 c3 c6 c7 ex
  have tn0 := Noise.cast_nonneg (K := ℝ) t.tn
  have tdp : (0 : ℝ) < (t.td : ℝ) := Noise.cast_pos (by omega)
  have d : (t.tn : ℝ) / (t.td : ℝ) * (t.td : ℝ) = t.tn := Field.div_mul_cancel (by grind)
  have v1 := s.vd; have v2 := s.vn; have a1 := s.ad; have a2 := s.an; have r := s.r2; have q := s.sq; have xi := s.xi
  have tnp : (0 : ℝ) < (t.tn : ℝ) := by
    have := mul_pos' a1 tdp
    exact Noise.lt_of_mul_lt a2 (by grind)
  have main := Part.tail_le h (t := (t.tn : ℝ) / (t.td : ℝ)) (X := (t.X : ℝ)) (C := (t.C : ℝ)) ?_ ?_ (fun e he => ?_)
    (Noise.cast_nonneg _) ?_ (2 * H) T
  · have e1 : ((t.tn : ℝ) / (t.td : ℝ)) ^ (2 * H) * (t.td : ℝ) ^ (2 * H) = (t.tn : ℝ) ^ (2 * H) := by rw [← CommSemiring.mul_pow, d]
    have e2' : p.r2 ^ (2 * H) * ((1 + p.al).num.toNat : ℝ) ^ (2 * H) = ((1 + p.al).den : ℝ) ^ (2 * H) := by rw [← CommSemiring.mul_pow, r]
    rw [CommSemiring.mul_pow, CommSemiring.mul_pow, ← e1, ← e2'] at c7
    have p1 := Noise.pow_pos' a2 (2 * H)
    have p2 := Noise.pow_pos' tdp (2 * H)
    have p3 : 0 < ((t.tn : ℝ) / (t.td : ℝ)) ^ (2 * H) :=
      Noise.pow_pos' (by rw [Field.div_eq_mul_inv]; exact mul_pos' tnp (Noise.inv_pos' tdp)) _
    have m := mul_le_right (Std.le_of_lt (mul_pos' (mul_pos' p1 p2) (two_pos' 200))) main
    generalize ((t.tn : ℝ) / (t.td : ℝ)) ^ (2 * H) = X at *
    generalize (t.td : ℝ) ^ (2 * H) = Y at *
    generalize ((1 + p.al).num.toNat : ℝ) ^ (2 * H) = Z at *
    generalize p.r2 ^ (2 * H) = W at *
    generalize (2 : ℝ) ^ 200 = S at *
    generalize (sumTo T fun i => e2 (p.cf L) (2 * H + i)) = U at *
    apply Noise.le_of_mul_le (mul_pos' (mul_pos' p1 p2) p3)
    calc Z * Y * X * (U * S) = U * X * (Z * Y * S) := by grind
      _ ≤ (t.C : ℝ) * W * (Z * Y * S) := m
      _ = (t.C : ℝ) * (W * Z * Y) * S := by grind
      _ ≤ (t.tl : ℝ) * (Z * (X * Y)) := c7
      _ = Z * Y * X * (t.tl : ℝ) := by grind
  · generalize (t.tn : ℝ) / (t.td : ℝ) = x at *
    apply Noise.le_of_mul_le (mul_pos' a2 tdp)
    calc _ = (p.r2 * ((1 + p.al).num.toNat : ℝ)) * (t.td : ℝ) := by grind
      _ ≤ (t.tn : ℝ) * ((1 + p.al).num.toNat : ℝ) := by rw [r]; exact c1
      _ = _ := by rw [← d]; grind
  · generalize (t.tn : ℝ) / (t.td : ℝ) = x at *
    exact Noise.lt_of_mul_lt tdp (by grind)
  · have e1 := Noise.cast_le (K := ℝ) (Nat.mul_le_mul he he)
    rw [ChiAux.natAbs_sq, Noise.cast_mul] at e1
    have w := mul_nonneg' (sq_nn (sc p L)) (Std.le_of_lt v1)
    have f1 := mul_le_left w (Std.le_trans (mul_le_right (Std.le_of_lt v1) e1) c3)
    rw [xi, ← q]
    grind
  · refine Std.le_trans (Std.le_of_eq (congrArg exp ?_)) (Std.le_trans ex ?_)
    · rw [← d]
      generalize (t.tn : ℝ) / (t.td : ℝ) = x at *
      have x0 : 0 < x := Noise.lt_of_mul_lt tdp (by grind)
      have : (t.td : ℝ) + x * (t.td : ℝ) = (1 + x) * (t.td : ℝ) := by grind
      rw [this]
      grind
    · rw [← d] at c6
      generalize (t.tn : ℝ) / (t.td : ℝ) = x at *
      exact Noise.le_of_mul_le (mul_pos' tdp tdp) (by grind)

theorem coef_of {p : Part} {L : Rat} (h : p.Ok L) {H : Nat} {m e : List Nat} {t : Tail} (hm : mom p H = m) (h1 : coefOk p L m e = true)
    (h2 : tailOk p L p.zb e.length t = true) (M : Nat) : Coef (p.ct L M) e t.tl := by
  subst hm
  have S := Std.le_of_lt (two_pos' 200)
  refine ⟨fun d hd => ?_, fun j hj => ?_, fun T => ?_⟩
  · rw [Part.ct, cf_odd h hd, ite_self]
  · by_cases h0 : j = 0
    · have := at_nonneg e j
      rw [e2, Part.ct, if_neg (by omega)]; grind
    · exact Std.le_trans (mul_le_right S (e2_ct_le p L M _)) (coef_le h h1 hj h0)
  · refine Std.le_trans (mul_le_right S ?_) (tail_of h h2 (2 * T))
    refine Std.le_trans (sumTo_le fun i _ => ?_)
      (CoefAux.even_le_all (e := fun i => e2 (p.cf L) (2 * e.length + i)) (fun _ => Num.e2_nonneg _ _) T)
    rw [Nat.mul_add]; exact e2_ct_le p L M _
end Lighter.Po
