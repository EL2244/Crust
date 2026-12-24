import Model.Lighter.AsFin1
import Model.Lighter.AsNear
import Model.Lighter.AsPart
import Model.Lighter.AsM4
import Model.Lighter.AsBound
/-! The bound on the grid. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
variable {R : Row} {C : Num} {ν : Sh} {p : Nat → ℝ} {A A' : Acc} {ok : Nat → XI → Prop} {N : Nat}

theorem iv_two (q : Prop) : (¬ q ∧ (iv q : ℝ) = 0) ∨ (q ∧ (iv q : ℝ) = 1) := by
  by_cases h : q
  · exact Or.inr ⟨h, iv_true h⟩
  · exact Or.inl ⟨h, iv_false h⟩
theorem inI_two (p : Part) (L : Rat) (ν : Bool → Nat → Int) (b : Pat) (N : Nat) (k : Nat → Int) : inI p L ν b N k = 0 ∨ inI p L ν b N k = 1 := by
  unfold inI iv; split
  · exact Or.inr rfl
  · exact Or.inl rfl
theorem in2_or (R : Row) (N : Nat) (ν : Sh) (b : Pat) (k : XI) : in2 R N ν b k = 0 ∨ in2 R N ν b k = 1 := by
  unfold in2
  rcases inI_two R.p1 R.L (n1 ν) b N k.1 with e | e <;> rcases inI_two R.p2 R.L (n2 ν) b N k.2 with e' | e' <;> rw [e, e'] <;> grind
theorem gg_or (P1 : R.Poly1 C) (P2 : R.Poly2 C) (ν : Sh) (b : Pat) (l : Bool) (k : XI) : gg N P1 P2 ν b l k = 0 ∨ gg N P1 P2 ν b l k = 1 := by
  unfold gg iv; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- What holds on the grid number N for all patterns. -/
structure At (P1 : R.Poly1 C) (P2 : R.Poly2 C) (ν : Sh) (p : Nat → ℝ) (A A' : Acc) (N : Nat) : Prop where
  all : ∀ v b, Norm v b → Parts N P1 P2 ν b ∧ NearAt R N C ν p A' v b ∧ 1 - e0 ≤ R.EA N fun k => in2 R N ν b k * R.L0 N b (R.pt N k)
  out : Epat p (fun v b => R.EA N fun k => (1 - in2 R N ν b k) * R.Lre N ν p A v b (R.pt N k)) ≤ e0

noncomputable def Lg (P1 : R.Poly1 C) (P2 : R.Poly2 C) (ν : Sh) (p : Nat → ℝ) (A : Acc) (ok : Nat → XI → Prop) (N : Nat) (v : Vs) (b : Pat) (k : XI) : ℝ :=
  iv (InV v) * (in2 R N ν b k * gg N P1 P2 ν b true k * Lw R N ν p (okAll ok) A (rej A) v b (R.pt N k))

variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hC : RF C) (hl : ∀ i l, 1 ≤ ofRat (C.l i l)) {P1 : R.Poly1 C} {P2 : R.Poly2 C}
  (T : R.Test C ν p A A' ok)
include h1 h2 hC T

theorem Lg_range (v : Vs) (b : Pat) (k : XI) : 0 ≤ Lg P1 P2 ν p A ok N v b k ∧ (InV v → Lg P1 P2 ν p A ok N v b k ≤ R.Lre N ν p A v b (R.pt N k)) := by
  unfold Lg
  rcases iv_two (InV v) with ⟨hv, e⟩ | ⟨hv, e⟩ <;> rw [e]
  · exact ⟨by grind, fun h => absurd h hv⟩
  · have a := Lw_nonneg h1 h2 hC T hv N b (R.pt N k)
    rw [Lre_split h1 h2 hC T]
    rcases in2_or R N ν b k with e1 | e1 <;> rcases gg_or (N := N) P1 P2 ν b true k with e2 | e2 <;> rw [e1, e2] <;>
      exact ⟨by grind, fun _ => by grind⟩

include hl
theorem cut_mass (H : At P1 P2 ν p A A' N) :
    Epat p (fun v b => R.EA N fun k => R.Lre N ν p A v b (R.pt N k) - Lg P1 P2 ν p A ok N v b k) ≤ ofRat C.del := by
  have M := mean_EA2 R N
  have a := Epat_mono (pr_of hC T) (F := fun v b => R.EA N fun k => R.Lre N ν p A v b (R.pt N k) - Lg P1 P2 ν p A ok N v b k)
    (G := fun v b => (R.EA N fun k => Lw R N ν p (fun x => 1 - okAll ok x) A (rej A) v b (R.pt N k))
      + ((R.EA N fun k => (1 - in2 R N ν b k) * R.Lre N ν p A v b (R.pt N k)) + (11 / 10 * ofRat (C.be true) + 4 * e0))) (fun v b hn => by
      obtain ⟨hP, hN, _⟩ := H.all v b hn
      have c := P_bad hC hl hP hN
      have d := M.mono (fun k => R.Lre N ν p A v b (R.pt N k) - Lg P1 P2 ν p A ok N v b k)
        (fun k => Lw R N ν p (fun x => 1 - okAll ok x) A (rej A) v b (R.pt N k) + ((1 - in2 R N ν b k) * R.Lre N ν p A v b (R.pt N k)
          + in2 R N ν b k * (1 - gg N P1 P2 ν b true k) * Lup R N ν p (ofRat C.eps) A' v b (R.pt N k))) (fun k => by
          have a1 := Lw_nonneg h1 h2 hC T hn.1 N b (R.pt N k)
          have a3 := Lre_split h1 h2 hC T N v b (R.pt N k)
          have a4 := Lok_le_Lup h1 h2 hC T hn.1 N b (R.pt N k)
          unfold Lg; rw [iv_true hn.1]
          rcases in2_or R N ν b k with e1 | e1 <;> rcases gg_or (N := N) P1 P2 ν b true k with e2 | e2 <;> rw [e1, e2] <;> grind)
      rw [M.add, M.add] at d
      grind)
  rw [Epat_add, Epat_add, Epat_const] at a
  have c := mass_notok h1 h2 hC T N
  have d := H.out
  have e := hC.e1
  rw [del_eq]
  grind

theorem sum_one (H : At P1 P2 ν p A A' N) (e : Nat) {v : Vs} {b : Pat} (hn : Norm v b) :
    R.EA N (fun k => Lg P1 P2 ν p A ok N v b k ^ (e + 2) / R.L0 N b (R.pt N k) ^ (e + 1))
      ≤ ((e : ℝ) + 2) * R.EA N (fun k => Lup R N ν p (ofRat C.eps) A' v b (R.pt N k))
        + (-((e : ℝ) + 1) * (1 - 5 * e0 - 11 / 10 * ofRat (C.be true)) + ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 *
          ((1 + ofRat (C.B false)) ^ e * (1 - ofRat (C.th false) - ofRat Num.e1)⁻¹ * (ofRat C.cA + -ofRat C.cB * ((cnt b : Nat) : ℝ))
            + (1 + ofRat (C.B true)) ^ e * (ofRat (C.B true) * ofRat (C.B true)) * (1 + ofRat (C.th true) + ofRat Num.e1) * ofRat (C.be false))) := by
  have M := mean_EA2 R N
  obtain ⟨hP, hN, hi⟩ := H.all v b hn
  have e1 := hC.e1
  have t0 := hC.th false
  have t1 := hC.th true
  have d0 : 0 < 1 - ofRat (C.th false) - ofRat Num.e1 := by grind
  have d1 : 0 ≤ 1 + ofRat (C.th true) + ofRat Num.e1 := by grind
  have m := M.mono (fun k => Lg P1 P2 ν p A ok N v b k ^ (e + 2) / R.L0 N b (R.pt N k) ^ (e + 1)) _ fun k => by
    unfold Lg; rw [iv_true hn.1, Semiring.one_mul]
    exact renyi_cases (g0 := gg N P1 P2 ν b false k) e (Lw_nonneg h1 h2 hC T hn.1 N b (R.pt N k)).1 (Lok_le_Lup h1 h2 hC T hn.1 N b (R.pt N k))
      (hC.B false).2 (hC.B true).2 d0 d1 (L0_pos h1 h2 hC T N b _) (in2_or R N ν b k)
      ((gg_or P1 P2 ν b true k).imp id fun h => ⟨h, (u_sup hC hl hP hN true k h).2⟩)
      ((gg_or P1 P2 ν b false k).imp id fun h => ⟨h, (u_sup hC hl hP hN false k h).1, (u_sup hC hl hP hN false k h).2.2⟩)
  rw [M.add, M.add, M.smul, M.smul, M.smul, M.add, M.smul, M.smul] at m
  have q1 := Q_bad hC hl hP hN
  have q2 : R.EA N (fun k => in2 R N ν b k * R.L0 N b (R.pt N k))
      = R.EA N (fun k => in2 R N ν b k * gg N P1 P2 ν b true k * R.L0 N b (R.pt N k))
        + R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k) * R.L0 N b (R.pt N k)) := by
    rw [← M.add]; congr 1; funext k; grind
  have n0 := Noise.cast_nonneg (K := ℝ) e
  have q3 := mul_le_left (c := (e : ℝ) + 1) (by grind) (show 1 - 5 * e0 - 11 / 10 * ofRat (C.be true)
    ≤ R.EA N (fun k => in2 R N ν b k * gg N P1 P2 ν b true k * R.L0 N b (R.pt N k)) by grind)
  have c0 : 0 ≤ ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 := by
    have a := mul_nonneg' (a := (e : ℝ) + 2) (b := (e : ℝ) + 1) (by grind) (by grind); grind
  have k0 := mul_nonneg' (pow_nonneg' (show 0 ≤ 1 + ofRat (C.B false) by have := (hC.B false).2; grind) e) (Std.le_of_lt (Noise.inv_pos' d0))
  have k1 := mul_nonneg' (mul_nonneg' (pow_nonneg' (show 0 ≤ 1 + ofRat (C.B true) by have := (hC.B true).2; grind) e) (sq_nn (ofRat (C.B true)))) d1
  have u1 := mul_le_left k0 (Std.le_trans (u_sq hC hl hP hN) (show _ ≤ ofRat C.cA + -ofRat C.cB * ((cnt b : Nat) : ℝ) by
    have := (hC.g (cnt b) (cnt_le b)).2; grind))
  have u2 := mul_le_left k1 (bad_mass hC hl hP false)
  have u3 := mul_le_left c0 (OrderedAdd.add_le_add u1 u2)
  refine Std.le_trans m (OrderedAdd.add_le_add (Std.le_refl _) (OrderedAdd.add_le_add ?_ u3))
  generalize R.EA N _ = w at *
  grind

theorem power_sum (H : At P1 P2 ν p A A' N) (e : Nat) :
    Epat p (fun v b => R.EA N fun k => Lg P1 P2 ν p A ok N v b k ^ (e + 2) / R.L0 N b (R.pt N k) ^ (e + 1)) ≤ ofRat (C.rho e) := by
  have a := Epat_mono (pr_of hC T) fun v b hn => sum_one h1 h2 hC hl T H e (v := v) (b := b) hn
  rw [Epat_add, Epat_smul, Epat_add, Epat_const, Epat_smul, Epat_add, Epat_smul, Epat_const, Epat_add, Epat_const, Epat_smul, Epat_cnt] at a
  have n0 := Noise.cast_nonneg (K := ℝ) e
  have e1 := hC.e1
  have t0 := hC.th false
  have t1 := hC.th true
  have d0 : 0 < 1 - ofRat (C.th false) - ofRat Num.e1 := by grind
  have d1 : 0 ≤ 1 + ofRat (C.th true) + ofRat Num.e1 := by grind
  have c0 : 0 ≤ ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 := by
    have a := mul_nonneg' (a := (e : ℝ) + 2) (b := (e : ℝ) + 1) (by grind) (by grind); grind
  have k0 := mul_nonneg' (pow_nonneg' (show 0 ≤ 1 + ofRat (C.B false) by have := (hC.B false).2; grind) e) (Std.le_of_lt (Noise.inv_pos' d0))
  have k1 := mul_nonneg' (mul_nonneg' (pow_nonneg' (show 0 ≤ 1 + ofRat (C.B true) by have := (hC.B true).2; grind) e) (sq_nn (ofRat (C.B true)))) d1
  have m1 := mul_le_left (c := (e : ℝ) + 2) (by grind) (mass_Lup h1 h2 hC T N)
  have m2 := mul_le_left hC.small.2.2.2.1 T.p_mean
  have m3 := mul_le_left k0 (show ofRat C.cA + -ofRat C.cB * (32 * (2 * Noise.avg 𝐩ₙ p)) ≤ ofRat C.cA - 32 * ofRat C.cB * ofRat C.plo by grind)
  have m4 := mul_le_left k1 (show ofRat (C.be false) ≤ ofRat (C.be false) + ofRat Num.e1 by grind)
  have m5 := mul_le_left c0 (OrderedAdd.add_le_add m3 m4)
  have b0 : 0 ≤ ofRat (C.be true) := by
    have x := hC.lev false true; have y := hC.lev true true
    have := mul_nonneg' (show 0 ≤ ofRat (C.l false true) + 1 by have := hl false true; grind) x.2.2.1
    have := mul_nonneg' (show 0 ≤ ofRat (C.l true true) + 1 by have := hl true true; grind) y.2.2.1
    rw [hC.be]; grind
  have m6 := mul_le_left (c := (e : ℝ) + 1) (by grind) (show 5 * e0 ≤ ofRat Num.e1 by grind)
  rw [rho_eq, Field.div_eq_mul_inv (_ * (ofRat C.cA - _)), Semiring.pow_two]
  refine Std.le_trans a ?_
  generalize Epat p _ = w at *
  generalize (1 - ofRat (C.th false) - ofRat Num.e1)⁻¹ = j at *
  generalize (1 + ofRat (C.B false)) ^ e = y0 at *
  generalize (1 + ofRat (C.B true)) ^ e = y1 at *
  generalize ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 = c at *
  grind

omit hl hC in
theorem on_grid' (hF : C.Fits) (hc : C.Cuts) (P1 : R.Poly1 C) (P2 : R.Poly2 C) : Ev (R.OnGrid ν p A (ofRat C.del) fun e => ofRat (C.rho e)) := by
  have hC := rf hF
  have hl : ∀ i l, 1 ≤ ofRat (C.l i l) := fun i l => Real.ofRat_le.2 ((hc i).2 l).1
  have a := ev_norm (P := fun v b N => Parts N P1 P2 ν b ∧ NearAt R N C ν p A' v b ∧ 1 - e0 ≤ R.EA N fun k => in2 R N ν b k * R.L0 N b (R.pt N k))
    fun v b hn => Ev.and (Ev.and
      (ev_part h1 P1 (ν := n1 ν) (fun j => (T.supp j).1) (fun a j ha => (T.norm a j ha).1) (hC.part false).1 (hC.part false).2.2.1
        (hc false).2 (hc false).1 (hC.part false).2.2.2.2.1 (hC.part false).2.2.2.2.2 b)
      (ev_part h2 P2 (ν := n2 ν) (fun j => (T.supp j).2) (fun a j ha => (T.norm a j ha).2.1) (hC.part true).1 (hC.part true).2.2.1
        (hc true).2 (hc true).1 (hC.part true).2.2.2.2.1 (hC.part true).2.2.2.2.2 b))
      ((ev_near h1 h2 hC T hn.1 b).and (mass_in h1 h2 hC T b))
  exact (a.and (mass_out h1 h2 hC T)).mono fun N h =>
    ⟨Lg P1 P2 ν p A ok N, fun v b k => (Lg_range h1 h2 hC T v b k).1, fun v b k hv => (Lg_range h1 h2 hC T v b k).2 hv,
      cut_mass h1 h2 hC hl T ⟨h.1, h.2⟩, power_sum h1 h2 hC hl T ⟨h.1, h.2⟩⟩
end Lighter.As
