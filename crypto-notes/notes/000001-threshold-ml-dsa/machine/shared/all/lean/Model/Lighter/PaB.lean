import Model.Lighter.PaA
import Model.Lighter.PaK
/-! Plain facts on one part (proofs of the statements of Model/Lighter/Part.lean). -/
set_option linter.unusedSectionVars false
namespace Lighter.Part.Pa
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Skel
open Rej.ModelAux (dpos cast_si tmul_mul norm_mul)
variable {p : Part} {L : Rat}

theorem n_range (h : p.Ok L) : 32768 ≤ p.n ∧ p.n ≤ 65536 := by have := h.size; unfold n d; omega
theorem al_real (h : p.Ok L) : 5 / 4 ≤ ofRat (1 + p.al) ∧ ofRat (1 + p.al) ≤ 6 := by
  have a := h.num.1; have b := h.num.2.1
  have c := Real.ofRat_le.2 (show (5 / 4 : Rat) ≤ 1 + p.al by grind)
  have d := Real.ofRat_le.2 (show 1 + p.al ≤ (6 : Rat) by grind)
  rw [Real.ofRat_div] at c
  exact ⟨c, d⟩
theorem r2_mul (h : p.Ok L) : p.r2 * ofRat (1 + p.al) = 1 := by
  have := (al_real h).1
  rw [r2, Real.ofRat_div, Real.ofRat_one]
  exact Field.div_mul_cancel (by grind)
theorem r2_range (h : p.Ok L) : 1 / 6 ≤ p.r2 ∧ p.r2 ≤ 4 / 5 := by
  have a := al_real h
  have b := r2_mul h
  have c : 0 ≤ p.r2 := by rw [r2, Real.ofRat_div, Real.ofRat_one]; exact Std.le_of_lt (dpos (by grind) (by grind))
  have d := mul_le_left c a.1
  have e := mul_le_left c a.2
  grind
theorem bb_range (h : p.Ok L) : 0 < p.bb ∧ p.bb < 1 := by have := r2_range h; unfold bb; grind
theorem one_bb (p : Part) : 1 - p.bb = p.r2 := by unfold bb; grind
theorem sq_range (h : p.Ok L) : 100000 * 100000 ≤ ofRat (p.G * L * (1 + p.al)) ∧ ofRat (p.G * L * (1 + p.al)) ≤ 1400000 * 1400000 := by
  obtain ⟨-, -, g1, g2, -, -, l1, l2, -⟩ := h.num
  have a := al_real h
  have g1' : (4 : ℝ) ≤ (p.G : ℝ) := Noise.cast_le (K := ℝ) g1
  have g2' : (p.G : ℝ) ≤ (36 : ℝ) := Noise.cast_le (K := ℝ) g2
  have l1' : (2147483648 : ℝ) ≤ ofRat L := Real.ofRat_le.2 (show (2147483648 : Rat) ≤ L by grind)
  have l2' : ofRat L ≤ (8589934592 : ℝ) := Real.ofRat_le.2 (show L ≤ (8589934592 : Rat) by grind)
  rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_natCast]
  have x1 := Noise.mul_le_mul4 (by grind) g1' (by grind) l1'
  have x2 := Noise.mul_le_mul4 (by grind) g2' (by grind) l2'
  have y1 := Noise.mul_le_mul4 (by grind) x1 (by grind) a.1
  have y2 := Noise.mul_le_mul4 (by grind) x2 (by grind) a.2
  grind
theorem sv_mul (h : p.Ok L) : p.sv L * p.sv L = ofRat (p.G * L * (1 + p.al)) := (sqrt_spec (by have := (sq_range h).1; grind)).2
theorem sv_range (h : p.Ok L) : 100000 ≤ p.sv L ∧ p.sv L ≤ 1400000 := by
  have r := sq_range h
  have h0 : 0 ≤ p.sv L := (sqrt_spec (a := ofRat (p.G * L * (1 + p.al))) (by grind)).1
  have e := sv_mul h
  exact ⟨RealForm.le_of_sq_le h0 (by rw [e]; exact r.1), RealForm.le_of_sq_le (by grind) (by rw [e]; exact r.2)⟩
theorem sv_sq (h : p.Ok L) : p.sv L * p.sv L * p.r2 = (p.G : ℝ) * ofRat L := by
  have a := r2_mul h
  rw [sv_mul h, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_natCast]
  generalize ofRat (1 + p.al) = u at *
  grind
theorem sv_ne (h : p.Ok L) : p.sv L ≠ 0 := by have := (sv_range h).1; grind
theorem n_pos (h : p.Ok L) : (0 : ℝ) < (p.n : ℝ) := Noise.cast_pos (by have := n_range h; omega)
theorem sn_sq (p : Part) : sqrt (p.n : ℝ) * sqrt (p.n : ℝ) = (p.n : ℝ) := (sqrt_spec (Noise.cast_nonneg _)).2
theorem sn_ne (h : p.Ok L) : sqrt (p.n : ℝ) ≠ 0 := by have := sqrt_pos (n_pos h); grind
theorem pop_add (m k : Nat) : ∀ x, x < 2 ^ m → Had.popcount (m + k) x = Had.popcount m x := by
  induction m with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this
    induction k with
    | zero => rfl
    | succ k ih => show Had.popcount (0 + k + 1) 0 = _; rw [Had.popcount]; exact (Nat.zero_add _).trans ih
  | succ m ih =>
    intro x hx
    rw [show m + 1 + k = m + k + 1 by omega, Had.popcount, Had.popcount, ih _ (by rw [Nat.pow_succ] at hx; omega)]
theorem syl (w : Nat) (hw : w ≤ 16) {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    Had.isum (fun k => Had.sgnN 16 (k &&& x) * Had.sgnN 16 (k &&& y)) (2 ^ w) = if x = y then (2 : Int) ^ w else 0 := by
  have hxy : x ^^^ y < 2 ^ w := Nat.xor_lt_two_pow hx hy
  have e : (x ^^^ y = 0) ↔ x = y := by
    constructor
    · intro h
      have h2 := Nat.xor_assoc x y y
      rw [h, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h2
      exact h2.symm
    · intro h; rw [h, Nat.xor_self]
  rw [Had.isum_congr (g := fun k => Had.sgnN w ((x ^^^ y) &&& k)) _ (fun k _ => by
    have a := Had.popcount_xor 16 (x &&& k) (y &&& k)
    have b := pop_add w (16 - w) ((x ^^^ y) &&& k) (Nat.lt_of_le_of_lt Nat.and_le_left hxy)
    rw [show w + (16 - w) = 16 by omega] at b
    rw [← Nat.and_xor_distrib_right, b] at a
    rw [Nat.and_comm k, Nat.and_comm k]
    unfold Had.sgnN
    split <;> split <;> split <;> omega), Had.sgnN_row_sums w _ hxy]
  simp only [e]
theorem mix_cols (h : p.Ok L) {x y : Nat} (hx : x < p.n) (hy : y < p.n) :
    sumTo p.n (fun z => p.mix z x * p.mix z y) = if x = y then (p.n : Int) else 0 := by
  obtain ⟨s, lw, -⟩ := h.size
  have w0 : 0 < 2 ^ p.lw := Nat.two_pow_pos _
  have hxa : x / 2 ^ p.lw < p.core.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, s]; exact hx)
  have hya : y / 2 ^ p.lw < p.core.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, s]; exact hy)
  have hh := h.had _ hxa _ hya
  have ss := syl p.lw lw (Nat.mod_lt x w0) (Nat.mod_lt y w0)
  rw [← isum_eq_sumTo] at hh ⊢
  rw [← s, Nat.mul_comm, Had.isum_blocks]
  rw [Had.isum_congr (g := fun c => (Had.pm (p.core.getD c 0) (x / 2 ^ p.lw) * Had.pm (p.core.getD c 0) (y / 2 ^ p.lw)) *
      Had.isum (fun k => Had.sgnN 16 (k &&& x % 2 ^ p.lw) * Had.sgnN 16 (k &&& y % 2 ^ p.lw)) (2 ^ p.lw)) _ (fun c _ => by
    rw [← Had.isum_mul_left]
    apply Had.isum_congr
    intro k hk
    have e1 : (2 ^ p.lw * c + k) / 2 ^ p.lw = c := by rw [Nat.mul_add_div w0, Nat.div_eq_of_lt hk, Nat.add_zero]
    have e2 : (2 ^ p.lw * c + k) % 2 ^ p.lw = k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp only [mix, e1, e2]
    grind)]
  rw [Had.isum_mul_right, hh, ss]
  by_cases e : x = y
  · subst e; rw [if_pos rfl, if_pos rfl, if_pos rfl, Int.natCast_mul, Int.natCast_pow, Int.mul_comm]; rfl
  · rw [if_neg e]
    have a := Nat.div_add_mod x (2 ^ p.lw)
    have b := Nat.div_add_mod y (2 ^ p.lw)
    by_cases e1 : x / 2 ^ p.lw = y / 2 ^ p.lw
    · rw [if_pos e1, if_neg (fun e2 => e (by rw [e1, e2] at a; omega)), Int.mul_zero]
    · rw [if_neg e1, Int.zero_mul]
theorem U_mul (h : p.Ok L) (i j i' j' : Nat) : p.U i j * p.U i' j' = ((p.mix i j * p.mix i' j' : Int) : ℝ) * (p.n : ℝ)⁻¹ := by
  have a := sn_sq p
  have b := Field.mul_inv_cancel (sn_ne h)
  have c := Field.mul_inv_cancel (a := (p.n : ℝ)) (by have := n_pos h; grind)
  rw [U, U, Ring.intCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize (sqrt (p.n : ℝ))⁻¹ = t at *
  generalize sqrt (p.n : ℝ) = s at *
  generalize ((p.n : ℝ))⁻¹ = u at *
  have : t * t = u := by
    have : t * t = ((s * s) * u) * (t * t) := by rw [a, c]; grind
    have e : ((s * s) * u) * (t * t) = (s * t) * (s * t) * u := by grind
    rw [e, b] at this; grind
  rw [← this]; grind
theorem hada (h : p.Ok L) : Hada p.n p.U := by
  have c := Field.mul_inv_cancel (a := (p.n : ℝ)) (by have := n_pos h; grind)
  refine ⟨by have := n_range h; omega, fun j j' hj hj' => ?_, fun i j _ _ => ?_⟩
  · rw [sumTo_congr (fun i _ => U_mul h i j i j'), sumTo_mul_right, ← intCast_sumTo, mix_cols h hj hj']
    by_cases e : j = j'
    · rw [if_pos e, iv_true e, Ring.intCast_natCast]; exact c
    · rw [if_neg e, iv_false e, Ring.intCast_zero]; grind
  · rw [U_mul h]
    rcases mix_sign p i j with e | e <;> rw [e] <;> simp only [Int.reduceMul, Int.reduceNeg, Ring.intCast_one] <;> grind
theorem xh_block (h : p.Ok L) (o e : Nat → Int) (i : Nat) :
    p.xh L (p.mixed o e) i = sumTo p.n (fun l => ((o i : Int) : ℝ) * p.U i l * p.xi L (e l)) := by
  have b := Field.mul_inv_cancel (sn_ne h)
  rw [xh, mixed, Ring.intCast_mul, intCast_sumTo, ← sumTo_mul_left, Field.div_eq_mul_inv, ← sumTo_mul_right]
  apply sumTo_congr; intro l _
  rw [U, xi, Ring.intCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize (sqrt (p.n : ℝ))⁻¹ = t at *
  generalize sqrt (p.n : ℝ) = s at *
  generalize (p.sv L)⁻¹ = u
  have : ∀ x : ℝ, x = x * (s * t) := fun x => by rw [b]; grind
  rw [this (((o i : Int) : ℝ) * (((p.mix i l : Int) : ℝ) * ((e l : Int) : ℝ)) * u)]
  grind
theorem VV_block (h : p.Ok L) {o : Nat → Int} (ho : ∀ i, i < p.n → IsSign (o i)) (z : Nat → Int) {j : Nat} (hj : j < p.n) :
    VV p.n p.U o (p.xh L (p.mixed o z)) j = p.xi L (z j) := by
  rw [VV, show p.xh L (p.mixed o z) = _ from funext (xh_block h o z)]
  exact tmul_mul (orth_sign (hada h) ho) (fun l => p.xi L (z l)) hj
theorem norm_block (h : p.Ok L) {o : Nat → Int} (ho : ∀ i, i < p.n → IsSign (o i)) (z : Nat → Int) :
    sumTo p.n (fun i => p.xh L (p.mixed o z) i * p.xh L (p.mixed o z) i) = sumTo p.n fun j => p.xi L (z j) * p.xi L (z j) := by
  rw [show p.xh L (p.mixed o z) = _ from funext (xh_block h o z)]
  exact norm_mul (orth_sign (hada h) ho) (fun l => p.xi L (z l))

theorem den_pos (p : Part) : (0 : ℝ) < (((1 + p.al).den : Nat) : ℝ) := Noise.cast_pos (1 + p.al).den_pos
theorem step (h : p.Ok L) (N : Nat) :
    (p.gr L).h N * (p.sv L * (16291530648 * (((1 + p.al).den : Nat) : ℝ)) * ((N : ℝ) + 1)) = 1 := by
  have a := step_mul (p.wd L) N
  have w : p.wd L = p.sv L * (16291530648 * (((1 + p.al).den : Nat) : ℝ)) := by rw [wd, Noise.cast_mul, Noise.cast_lit 16291530648]
  have p0 : 0 < p.wd L := by
    rw [w]; exact mul_pos' (by have := (sv_range h).1; grind) (by have := den_pos p; grind)
  rw [pos1, if_pos p0] at a
  rw [← w]; exact a
theorem num_den (r : Rat) : ofRat r * ((r.den : Nat) : ℝ) = ((r.num : Int) : ℝ) := by
  rw [← Real.ofRat_natCast, ← Real.ofRat_mul, ← Real.ofRat_intCast]; congr 1
  have := (Rat.divInt_eq_div r.num r.den).symm.trans (Rat.num_divInt_den r)
  have d : ((r.den : Nat) : Rat) ≠ 0 := by have := r.den_nz; simpa using this
  rw [Rat.intCast_natCast] at this
  generalize ((r.den : Nat) : Rat) = D at *
  generalize ((r.num : Int) : Rat) = n at *
  rw [← this]; grind
theorem xh_grid (h : p.Ok L) (N : Nat) (x : Nat → Int) (i : Nat) :
    p.xh L x i = (p.gr L).h N * ((x i * (16291530648 * (1 + p.al).den : Nat) * ((N : Int) + 1) : Int) : ℝ) := by
  have a := step h N
  have b := Field.mul_inv_cancel (sv_ne h)
  rw [Ring.intCast_mul, Ring.intCast_mul, cast_si, Ring.intCast_natCast, Noise.cast_mul, Noise.cast_lit 16291530648, xh, Field.div_eq_mul_inv]
  generalize (p.sv L)⁻¹ = u at *
  generalize (((1 + p.al).den : Nat) : ℝ) = D at *
  generalize (p.gr L).h N = s at *
  grind
theorem dh_grid (h : p.Ok L) (N : Nat) (ν : Nat → Int) (i : Nat) :
    p.dh L ν i = (p.gr L).h N * ((ν i * 16291530649 * (1 + p.al).num * ((N : Int) + 1) : Int) : ℝ) := by
  have a := step h N
  have r := r2_mul h
  have c := Field.mul_inv_cancel (a := p.sv L * p.r2) (by
    have := mul_pos' (show 0 < p.sv L by have := (sv_range h).1; grind) (show 0 < p.r2 by have := (r2_range h).1; grind); grind)
  rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul, cast_si, Ring.intCast_ofNat, ← num_den, dh, Field.div_eq_mul_inv _ (_ * _)]
  generalize (p.sv L * p.r2)⁻¹ = u at *
  generalize (((1 + p.al).den : Nat) : ℝ) = D at *
  generalize (p.gr L).h N = s at *
  generalize ofRat (1 + p.al) = A at *
  generalize p.sv L = w at *
  generalize p.r2 = t at *
  have e : u = s * (16291530648 * D) * ((N : ℝ) + 1) * A := by
    have : s * (16291530648 * D) * ((N : ℝ) + 1) * A * (w * t * u) = s * (w * (16291530648 * D) * ((N : ℝ) + 1)) * (t * A) * u := by grind
    rw [a, c, r] at this; grind
  rw [e]; grind
theorem ctr_grid (h : p.Ok L) (N : Nat) (ν x : Nat → Int) (i : Nat) :
    p.ctr L ν x i = (p.gr L).h N * (((x i * 16291530648 + ν i * 16291530649) * (1 + p.al).den * ((N : Int) + 1) : Int) : ℝ) := by
  have r := r2_mul h
  rw [ctr, xh_grid h N, dh_grid h N]
  simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_one, Ring.intCast_ofNat, Noise.cast_mul, ← num_den]
  rw [Noise.cast_lit 16291530648]
  generalize ofRat (1 + p.al) = A at *
  grind
theorem Kb_pos (h : p.Ok L) (N a : Nat) (y x : Nat → ℝ) : 0 < p.Kb L N a y x :=
  prodTo_pos fun _ _ => K.ker_pos (bb_range h).1 ((p.gr L).pos N) _ _ _
theorem tilt_Kb (h : p.Ok L) (N a : Nat) (ν x : Nat → Int) (y : Nat → ℝ) :
    exp (-p.ipb a (p.xh L x) (p.dh L ν) - p.r2 * p.ipb a (p.dh L ν) (p.dh L ν) / 2) * p.Kb L N a y (p.ctr L ν x)
      = p.Kb L N a (fun i => y i - p.dh L ν i) (p.xh L x) := by
  have e : -p.ipb a (p.xh L x) (p.dh L ν) - p.r2 * p.ipb a (p.dh L ν) (p.dh L ν) / 2
      = sumTo p.d (fun t => -(p.xh L x (p.d * a + t) * p.dh L ν (p.d * a + t))
      + -(p.r2 / 2) * (p.dh L ν (p.d * a + t) * p.dh L ν (p.d * a + t))) := by
    rw [sumTo_add, sumTo_neg, sumTo_mul_left, ipb, ipb]; grind
  have b0 := (bb_range h).1
  have hj := Field.mul_inv_cancel (a := p.bb) (by grind)
  have e1 : ∀ u : ℝ, u / (2 * p.bb) = u * (p.bb⁻¹ / 2) := fun u => by
    have : p.bb ≠ 0 := by grind
    grind
  rw [e, ← prodTo_exp, Kb, Kb, ← prodTo_mul]
  apply prodTo_congr; intro t _
  rw [ker, ker, ctr, e1, e1, ← one_bb p]
  generalize p.xh L x (p.d * a + t) = u
  generalize p.dh L ν (p.d * a + t) = d
  generalize y (p.d * a + t) = w
  generalize p.bb⁻¹ = j at *
  generalize p.bb = b at *
  have : ∀ a b c : ℝ, exp a * (c * exp b) = c * exp (a + b) := fun a b c => by rw [exp_add]; grind
  rw [this]; congr 2
  grind
end Lighter.Part.Pa
