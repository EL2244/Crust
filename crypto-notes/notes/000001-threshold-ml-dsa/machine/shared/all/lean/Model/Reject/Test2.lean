import Model.Reject.Test1
set_option linter.unusedSectionVars false
namespace Rej.TestAux
open Lean.Grind Sig Sig.Exp Sig.Accept
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' accP p0 cE)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Noise.expE

def Near (n : Int) (T : ℝ) : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 / 10 ^ 16 ∧ T = 16476570255361 / 16476570255360 * th n - γ

theorem icast_le (a b : Int) (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by
  have := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (b - a) (by omega)
  rw [Ring.intCast_sub] at this; grind
theorem th_ge {a n : Int} (h : a ≤ n) : (a : ℝ) / 2834602974720 ≤ th n := by
  have := icast_le a n h
  unfold th; grind
theorem th_le {a n : Int} (h : n ≤ a) : th n ≤ (a : ℝ) / 2834602974720 := by
  have := icast_le n a h
  unfold th; grind
theorem castN (m : Nat) : (((OfNat.ofNat m : Int)) : ℝ) = OfNat.ofNat m := Ring.intCast_ofNat m

theorem up1 (v : Int) {n : Int} {T : ℝ} (hT : Near n T) (h : -3118063272192 ≤ n) :
    accP small n v ≤ accP small 0 v * exp T * (1 + eta) := by
  obtain ⟨γ, g0, g1, rfl⟩ := hT
  have p := p_range v
  unfold eta
  by_cases c : n ≤ 4500000000000
  · have a := acc_upper v (n := n) (by omega) c
    have b := (p_near v).1
    have t := th_ge h
    rw [Ring.intCast_neg, castN] at t
    have e := exp_near (x := th n) (y := 16476570255361 / 16476570255360 * th n - γ) (a := 67 / 10 ^ 15) (by grind)
    have q := (Noise.p0_range hl v).1.1
    have z := exp_pos (th n)
    have k := Noise.mul_le_mul4 (a := (1 - 1746 / 10 ^ 16) * p0 small lam v) (by grind) b
      (c := exp (th n) * (1 - 67 / 10 ^ 15)) (mul_nonneg' (Std.le_of_lt z) (by grind)) e
    have w := mul_pos' (a := p0 small lam v) (by grind) z
    generalize exp (16476570255361 / 16476570255360 * th n - γ) = E at *
    generalize exp (th n) = Z at *
    generalize p0 small lam v = P at *
    generalize (accP small 0 v : ℝ) = y at *
    generalize (accP small n v : ℝ) = A at *
    rw [show (1 - 1746 / 10 ^ 16) * P * (Z * (1 - 67 / 10 ^ 15)) = (1 - 1746 / 10 ^ 16) * (1 - 67 / 10 ^ 15) * (P * Z) by grind] at k
    generalize P * Z = u at *
    generalize y * E = s at *
    grind
  · have a := (Noise.accP_bounds (K := ℝ) small n v).2
    have t := th_ge (show (4500000000000 : Int) ≤ n by omega)
    rw [castN] at t
    have e := add_one_le_exp (16476570255361 / 16476570255360 * th n - γ)
    have k := Noise.mul_le_mul4 (a := 1 / 2) (c := 2) (d := exp (16476570255361 / 16476570255360 * th n - γ))
      (by grind) p.1 (by grind) (by grind)
    generalize (accP small 0 v : ℝ) * exp (16476570255361 / 16476570255360 * th n - γ) = s at *
    grind

theorem toNat_le_exp (d : Int) (μ : ℝ) : μ * ((d.toNat : Nat) : ℝ) ≤ exp (μ * (d : ℝ) - 1) := by
  by_cases c : 0 ≤ d
  · have e : ((d.toNat : Nat) : ℝ) = (d : ℝ) := by
      rw [← Ring.intCast_natCast, show ((d.toNat : Nat) : Int) = d by omega]
    have := add_one_le_exp (μ * (d : ℝ) - 1)
    rw [e]; grind
  · have := exp_pos (μ * (d : ℝ) - 1)
    rw [show d.toNat = 0 by omega, Noise.cast_zero]; grind

theorem low1 (v : Int) {n o : Int} {T L C ι : ℝ} (hT : Near n T) (ho : ∀ t, InV small v t → 1341888974713 + o ≤ t)
    (ho0 : 0 ≤ o) (hL : 1 ≤ L) (hL' : L ≤ 200) (hC0 : 0 ≤ C)
    (hC1 : 101076 / 100000 * exp (-(1341888974713 / 2834602974720 + L * (1333299040121 / 2834602974720) + 1) + 1 / 10 ^ 13) ≤ L * C)
    (hC2 : 1 ≤ C * exp (L * (109 / 100) - L * (o : ℝ) / 2834602974720))
    (hι0 : 0 ≤ ι) (hι : -3118063272192 ≤ n → ι = 1) :
    accP small 0 v * exp T * (1 - eta) - ι * accP small n v
      ≤ C * exp (-(L * (o : ℝ) / 2834602974720)) * exp ((L + 1) * T) + Cl * exp (-152 * T) := by
  obtain ⟨γ, g0, g1, hT⟩ := hT
  have p := p_range v
  have A0 := mul_nonneg' hι0 (Noise.accP_bounds (K := ℝ) small n v).1
  have eT := exp_pos T
  have r1 := mul_nonneg' (mul_nonneg' hC0 (Std.le_of_lt (exp_pos (-(L * (o : ℝ) / 2834602974720))))) (Std.le_of_lt (exp_pos ((L + 1) * T)))
  have r2 := exp_pos (-152 * T)
  have pT := mul_le_right (Std.le_of_lt eT) p.2
  have pT0 := mul_le_right (Std.le_of_lt eT) p.1
  unfold eta Cl
  by_cases c1 : n < -2488824874892
  · have t := th_le (show n ≤ (-2488824874892 : Int) by omega)
    rw [Ring.intCast_neg, castN] at t
    have e : exp T = exp (153 * T) * exp (-152 * T) := by rw [← exp_add]; congr 1; grind
    have m := exp_le_exp (show 153 * T ≤ -(134334 / 1000) by grind)
    have k := mul_le_right (Std.le_of_lt r2) (show exp (153 * T) * 607 ≤ 3 / 10 ^ 56 by have := num_low; grind)
    rw [show exp (153 * T) * 607 * exp (-152 * T) = 607 * (exp (153 * T) * exp (-152 * T)) by grind, ← e] at k
    generalize (accP small 0 v : ℝ) * exp T = s at *
    generalize exp (-152 * T) = E2 at *
    generalize exp T = E at *
    grind
  · by_cases c2 : n ≤ 3118063272192
    · have a := deficit v (n := n) ho (by omega) (by omega)
      have b := (p_near v).2
      have t := th_le c2
      rw [castN] at t
      have e := exp_near (x := T) (y := th n) (a := 67 / 10 ^ 15) (by grind)
      have q := (Noise.p0_range hl v).1.1
      have z := exp_pos (th n)
      have k := Noise.mul_le_mul4 (a := accP small 0 v) (by grind) b
        (c := exp T * (1 - 67 / 10 ^ 15)) (mul_nonneg' (Std.le_of_lt eT) (by grind)) e
      have w := mul_pos' (a := p0 small lam v) (by grind) z
      have cE1 := (Noise.massE_law hl).2.2.2.2
      have cp := Noise.cE_pos hl
      have f : cE lam * exp (-1341888974713 / 2834602974720) * exp (th n) * (((n - 1333299040121 - o).toNat : Nat) : ℝ)
          ≤ C * exp (-(L * (o : ℝ) / 2834602974720)) * exp ((L + 1) * T) := by
        by_cases c3 : n ≤ 0
        · rw [show (n - 1333299040121 - o).toNat = 0 by omega, Noise.cast_zero, Semiring.mul_zero]; exact r1
        · have t0 := th_ge (show (0 : Int) ≤ n by omega)
          rw [Ring.intCast_zero] at t0
          have u := toNat_le_exp (n - 1333299040121 - o) (L / 2834602974720)
          rw [Ring.intCast_sub, Ring.intCast_sub, castN] at u
          have tn : (n : ℝ) = 2834602974720 * th n := by unfold th; grind
          have lt := mul_le_left (c := L + 1) (by grind) (show th n ≤ T + 1 / 10 ^ 16 by grind)
          have ex : exp (-1341888974713 / 2834602974720) * exp (th n) * exp (L / 2834602974720 * ((n : ℝ) - 1333299040121 - (o : ℝ)) - 1)
              ≤ exp (-(1341888974713 / 2834602974720 + L * (1333299040121 / 2834602974720) + 1) + 1 / 10 ^ 13)
                * (exp (-(L * (o : ℝ) / 2834602974720)) * exp ((L + 1) * T)) := by
            rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
            apply exp_le_exp
            rw [tn]; grind
          have x1 := mul_pos' (exp_pos (-1341888974713 / 2834602974720)) z
          have x2 := mul_pos' (exp_pos (-(L * (o : ℝ) / 2834602974720))) (exp_pos ((L + 1) * T))
          have y1 := Std.le_trans (mul_le_left (Std.le_of_lt x1) u) ex
          have y2 := mul_le_right (Std.le_of_lt x2) hC1
          have y0 := mul_nonneg' (Std.le_of_lt x1) (mul_nonneg' (show 0 ≤ L / 2834602974720 by grind)
            (Noise.cast_nonneg (K := ℝ) (n - 1333299040121 - o).toNat))
          have y3 := Noise.mul_le_mul4 (a := 2834602974720 * cE lam) (by grind) cE1 y0 y1
          apply Noise.le_of_mul_le (c := L) (by grind)
          generalize exp (-(1341888974713 / 2834602974720 + L * (1333299040121 / 2834602974720) + 1) + 1 / 10 ^ 13) = X at *
          generalize exp (-(L * (o : ℝ) / 2834602974720)) = X1 at *
          generalize exp ((L + 1) * T) = X2 at *
          generalize exp (-1341888974713 / 2834602974720) = X3 at *
          generalize (((n - 1333299040121 - o).toNat : Nat) : ℝ) = X4 at *
          generalize exp (th n) = Z at *
          generalize cE lam = c at *
          grind
      rw [hι (by omega)]
      generalize cE lam * exp (-1341888974713 / 2834602974720) * exp (th n) * (((n - 1333299040121 - o).toNat : Nat) : ℝ) = X at *
      generalize C * exp (-(L * (o : ℝ) / 2834602974720)) * exp ((L + 1) * T) = Y at *
      generalize exp (-152 * T) = E2 at *
      generalize exp T = E at *
      generalize exp (th n) = Z at *
      generalize p0 small lam v = P at *
      generalize (accP small 0 v : ℝ) = y at *
      generalize (accP small n v : ℝ) = A at *
      rw [show y * (E * (1 - 67 / 10 ^ 15)) = (1 - 67 / 10 ^ 15) * (y * E) by grind,
        show (1 + 165 / 10 ^ 15) * P * Z = (1 + 165 / 10 ^ 15) * (P * Z) by grind] at k
      generalize P * Z = u at *
      generalize y * E = s at *
      grind
    · have t := th_ge (show (3118063272192 : Int) ≤ n by omega)
      rw [castN] at t
      have lt := mul_le_left (c := L) (by grind) (show 109 / 100 ≤ T by grind)
      have ex : exp (L * (109 / 100) - L * (o : ℝ) / 2834602974720) * exp T
          ≤ exp (-(L * (o : ℝ) / 2834602974720)) * exp ((L + 1) * T) := by
        rw [← exp_add, ← exp_add]; apply exp_le_exp; grind
      have y1 := mul_le_left hC0 ex
      have y2 := mul_le_right (Std.le_of_lt eT) hC2
      generalize exp (L * (109 / 100) - L * (o : ℝ) / 2834602974720) = X at *
      generalize exp (-(L * (o : ℝ) / 2834602974720)) = X1 at *
      generalize exp ((L + 1) * T) = X2 at *
      generalize (accP small 0 v : ℝ) * exp T = s at *
      generalize exp (-152 * T) = E2 at *
      generalize exp T = E at *
      grind

noncomputable def CwF (v : Int) : ℝ := 986 / 10 ^ 41 * exp (-(172 * ((off v : Int) : ℝ) / 2834602974720))

theorem lowW1 (v : Int) {n : Int} {T ι : ℝ} (hT : Near n T) (hι0 : 0 ≤ ι) (hι : -3118063272192 ≤ n → ι = 1) :
    accP small 0 v * exp T * (1 - eta) - ι * accP small n v ≤ CwF v * exp (173 * T) + Cl * exp (-152 * T) := by
  have o := off_range v
  have o1 := icast_le _ _ (Int.le_of_lt o.2)
  rw [castN] at o1
  have h := low1 v (L := 172) (C := 986 / 10 ^ 41) hT (fun t => off_le) o.1 (by grind) (by grind) (by grind)
    (by
      have m := exp_le_exp (show -(1341888974713 / 2834602974720 + 172 * (1333299040121 / 2834602974720) + 1) + 1 / 10 ^ 13
        ≤ (-(823762 / 10000) : ℝ) by grind)
      have := num_W; grind)
    (by
      have a := two_pow_le_exp 170
      rw [Noise.cast_lit 170] at a
      have m := exp_le_exp (show (170 : ℝ) ≤ 172 * (109 / 100) - 172 * ((off v : Int) : ℝ) / 2834602974720 by grind)
      grind) hι0 hι
  rw [show (172 : ℝ) + 1 = 173 by grind] at h
  exact h

theorem lowH1 (v : Int) {n : Int} {T ι : ℝ} (hT : Near n T) (hι0 : 0 ≤ ι) (hι : -3118063272192 ≤ n → ι = 1) :
    accP small 0 v * exp T * (1 - eta) - ι * accP small n v ≤ Ch * exp (87 * T) + Cl * exp (-152 * T) := by
  have h := low1 v (o := 0) (L := 86) (C := 74 / 10 ^ 22) hT
    (fun t h => by have := (inV_window small v t h).1; have : small.wlo = 1341888974713 := rfl; omega)
    (by omega) (by grind) (by grind) (by grind)
    (by
      have m := exp_le_exp (show -(1341888974713 / 2834602974720 + 86 * (1333299040121 / 2834602974720) + 1) + 1 / 10 ^ 13
        ≤ (-(419248 / 10000) : ℝ) by grind)
      have := num_H; grind)
    (by
      have a := two_pow_le_exp 90
      rw [Noise.cast_lit 90] at a
      have m := exp_le_exp (show (90 : ℝ) ≤ 86 * (109 / 100) - 86 * ((0 : Int) : ℝ) / 2834602974720 by rw [Ring.intCast_zero]; grind)
      grind) hι0 hι
  rw [show (86 : ℝ) + 1 = 87 by grind, Ring.intCast_zero, show -((86 : ℝ) * 0 / 2834602974720) = 0 by grind, exp_zero,
    Semiring.mul_one] at h
  exact h

theorem CwF_nonneg (v : Int) : 0 ≤ CwF v := mul_nonneg' (by grind) (Std.le_of_lt (exp_pos _))

theorem geo_blocks {r : ℝ} (h0 : 0 ≤ r) (a M N : Nat) (hN : N ≤ a * M) :
    (1 - r) * sumTo N (fun s => r ^ (s % M)) ≤ (a : ℝ) ∨ 1 - r < 0 := by
  by_cases c : 1 - r < 0
  · exact Or.inr c
  · left
    obtain ⟨d, hd⟩ : ∃ d, a * M = N + d := ⟨a * M - N, by omega⟩
    have e1 : sumTo N (fun s => r ^ (s % M)) ≤ sumTo (a * M) (fun s => r ^ (s % M)) := by
      have := sumTo_nonneg (n := d) (f := fun i => r ^ ((N + i) % M)) (fun i _ => Sm.pow_nonneg' h0 _)
      rw [hd, sumTo_split]; grind
    rw [sumTo_mul_index, sumTo_congr (g := fun _ => sumTo M (fun j => r ^ j)) (fun i _ => sumTo_congr (fun j hj => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj])), sumTo_const] at e1
    have g := Noise.geom_sum r M
    have p := Sm.pow_nonneg' h0 M
    have k := mul_le_left (c := 1 - r) (by grind) e1
    have l := mul_le_left (Noise.cast_nonneg (K := ℝ) a) (show (1 - r) * sumTo M (fun j => r ^ j) ≤ 1 by grind)
    grind

theorem CwF_avg : Noise.avg 𝐏ₙ (fun v => CwF v) ≤ Cwb := by
  have b := (exp_neg_bounds (x := 172 / 2834602974720) (by grind) (by grind)).2
  have r0 := exp_pos (-(172 / 2834602974720))
  have e := v_uniform (R := ℝ) (1 - 1341888974713)
    (fun s => 986 / 10 ^ 41 * exp (-(172 * ((s % 137438953472 : Int) : ℝ) / 2834602974720)))
  have e1 : sumTo 𝐏ₙ (fun v => CwF v) = 986 / 10 ^ 41 * sumTo 𝐏ₙ (fun s => exp (-(172 / 2834602974720)) ^ (s % 137438953472)) := by
    rw [← sumTo_mul_left]
    refine Eq.trans (sumTo_congr (fun v _ => ?_)) (e.trans (sumTo_congr (fun s _ => ?_)))
    · rw [CwF, off, show (v : Int) + 1 - 1341888974713 = 1 - 1341888974713 + v by omega]
    · rw [← exp_nat_mul, show ((s : Int) % 137438953472) = ((s % 137438953472 : Nat) : Int) by omega, Ring.intCast_natCast]
      congr 2; grind
  have g := geo_blocks (Std.le_of_lt r0) 120 137438953472 𝐏ₙ (by decide)
  have s0 := sumTo_nonneg (n := 𝐏ₙ) (f := fun s => exp (-(172 / 2834602974720)) ^ (s % 137438953472))
    (fun i _ => Sm.pow_nonneg' (Std.le_of_lt r0) _)
  rw [Noise.cast_lit 120] at g
  rw [Noise.avg, e1, Noise.cast_lit 16476570255361, Cwb]
  generalize sumTo 𝐏ₙ (fun s => exp (-(172 / 2834602974720)) ^ (s % 137438953472)) = S at *
  generalize exp (-(172 / 2834602974720)) = r at *
  have k := mul_le_right s0 (show (6067 / 10 ^ 14 : ℝ) ≤ 1 - r by grind)
  rcases g with g | g <;> grind

end Rej.TestAux
