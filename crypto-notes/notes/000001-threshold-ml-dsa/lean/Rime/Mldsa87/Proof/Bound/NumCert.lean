import Rime.Mldsa87.Proof.Bound.NumRow
import Rime.Mldsa87.Proof.Figures.NumSpec
import Rime.Proof.Bound.NumTop
noncomputable section
namespace Rime.Mldsa87.Num
open Real Finset Rime.Mldsa87.Constants
open Rime.Lemmas.RenyiNumbers (expNeg exp_neg_le)
open Rime.Num (gammaUp le_foldr rpow_small exp_small zneg)
open Rime.Lemmas.OneRound.Lat (lamPlus)

def lossUp (ρ : Row) (l a : ℕ) : ℚ := 2 ^ 64 * ρ.K *
  (gammaUp (lQ ρ) (ρ.t - l) (ρ.honest l) * ((1 + 1 / 2 ^ 20) * rUp ρ a) + ρ.honest l * (a ^ 2 / 2 ^ 103))
def drawsUp (ρ : Row) : ℚ := (2 ^ 68 * ρ.slots + 1) * (3840 * (1000 / 1347 / 2 ^ 92) + 1 / 2 ^ 118)
def lamOne (ρ : Row) : ℚ := let k : ℚ := min ρ.K ρ.m; ρ.lam + k * (7 / 2 * k + 3) / 2 ^ 11
def lamTwo (ρ : Row) : ℚ := ρ.K * (ρ.bases.map fun b : ℕ => (b : ℚ) ^ 2).sum
def rootUp (x : ℚ) : ℚ := root x + 1 / 2 ^ 40
def lamUp (ρ : Row) : ℚ := (rootUp (lamOne ρ) + 221 / 40000 * rootUp (lamTwo ρ)) ^ 2
def BlockOk (P N Z Vc Vf lam : ℚ) : Prop := let S := Vc - P; let a := S * N / (S + N)
  0 < S ∧ 0 < P ∧ 0 < N ∧ 4 * Vc ≤ S * P ∧ 4 ≤ S - a ∧ 9 < Vf ∧ lam * N ≤ Vf - 9 ∧ 4 ≤ Z ∧ 4 * a ≤ Z * (a - Z)
def Order (ρ : Row) (a : ℕ) : Prop := 2 ≤ a ∧ a ≤ 4096 ∧ rUp ρ a ≤ 1 / 2 ^ 30
def Sheet.Passes (e : Sheet) : Prop := let ρ := e.row
  ρ.Fine ∧ ρ.K ≤ ρ.m ∧ Sharp ρ ∧ Order ρ e.low ∧ Order ρ e.high ∧ e.loss.length = ρ.t ∧
  (∀ l < ρ.t, lossUp ρ l e.low ≤ (e.loss.getD l 0).1 / 100 ∧ lossUp ρ l e.high ≤ (e.loss.getD l 0).2 / 100) ∧
  drawsUp ρ ≤ e.draws / 10 ^ 5 ∧ (0 < e.flip ∧ expNeg (lQ ρ) ≤ 1 - 1000 / e.flip) ∧
  (lamOne ρ ≤ rootUp (lamOne ρ) ^ 2 ∧ lamTwo ρ ≤ rootUp (lamTwo ρ) ^ 2) ∧
  BlockOk (e.P.1 / 1000) (e.N.1 / 1000) (e.Z.1 / 1000) ρ.vc1 ρ.vx1 (lamUp ρ) ∧
  BlockOk (e.P.2 / 1000) (e.N.2 / 1000) (e.Z.2 / 1000) ρ.vc2 ρ.vx2 (lamUp ρ)
instance (e : Sheet) : Decidable e.Passes := by unfold Sheet.Passes Order BlockOk; infer_instance

theorem gamma_le (ρ : Row) (l : ℕ) : 0 ≤ ρ.gamma l ∧ ρ.gamma l ≤ gammaUp (lQ ρ) (ρ.t - l) (ρ.honest l) := by
  have z : (0 : ℚ) ≤ gammaUp (lQ ρ) (ρ.t - l) (ρ.honest l) := by
    unfold gammaUp; generalize List.map _ _ = l; induction l with
    | nil => rfl
    | cons a l ih => exact le_max_of_le_right ih
  refine ⟨Real.iSup_nonneg fun h => by unfold Row.M; positivity, Real.iSup_le (fun h => ?_) (by exact_mod_cast z)⟩
  have m := mem_Icc.1 h.2
  have a : (h : ℕ) * expNeg ((h : ℕ) * lQ ρ) ≤ gammaUp (lQ ρ) (ρ.t - l) (ρ.honest l) :=
    le_foldr (List.mem_map.2 ⟨h, List.mem_range.2 (by omega), if_pos m.1⟩)
  have b := exp_neg_le (y := (h : ℕ) * lQ ρ) (by unfold lQ; positivity)
  have a' := cast_le a
  push_cast at a' b
  refine le_trans ?_ a'
  rw [M_eq, ← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
  exact mul_le_mul_of_nonneg_left b (by positivity)
theorem loss_le {ρ : Row} (f : ρ.Fine) (s : Sharp ρ) {a : ℕ} (o : Order ρ a) (l : ℕ) {Qs : ℕ} (hq : Qs ≤ 2 ^ 64) :
    ρ.loss l Qs a ≤ lossUp ρ l a := by
  obtain ⟨z, r, k, -⟩ := f
  have γ := gamma_le ρ l; have c := r.charges a
  have R := fR_le r k.1 s o.2.1; have F := fF_le r k.1 s o.2.1
  have R1 := cast_le o.2.2; push_cast at R1
  have m : ((ρ.honest l : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (min_le_left _ _).trans (z.2.1.trans z.2.2.1)
  have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast o.2.1
  have u := rpow_small (y := ec - 1) (p := (a : ℝ) * (ρ.honest l : ℕ)) (z := 1 / 2 ^ 90) (by linarith [one_le_ec]) (by positivity)
    ((mul_le_mul (show ec - 1 ≤ 1 / 2 ^ 108 by linarith [show ec ≤ 1 + 1 / 2 ^ 108 from Rime.Num.ec_near])
      (mul_le_mul a1 m (by positivity) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  rw [add_sub_cancel] at u
  have e : exp ((ρ.honest l : ℕ) * ρ.fR a) ≤ 1 + 2 * (1 / 2 ^ 27) :=
    exp_small ((mul_le_mul m (R.trans R1) c.2 (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have w : ec ^ ((a : ℝ) * (ρ.honest l : ℕ)) * exp ((ρ.honest l : ℕ) * ρ.fR a) ≤ 1 + 1 / 2 ^ 20 :=
    (mul_le_mul u e (exp_pos _).le (by norm_num)).trans (by norm_num)
  have w0 : 0 ≤ ec ^ ((a : ℝ) * (ρ.honest l : ℕ)) * exp ((ρ.honest l : ℕ) * ρ.fR a) := by have := one_le_ec; positivity
  have q : (Qs : ℝ) * ρ.K ≤ 2 ^ 64 * ρ.K := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  have t := add_le_add (mul_le_mul γ.2 (mul_le_mul w R c.2 (by norm_num)) (mul_nonneg w0 c.2) (γ.1.trans γ.2))
    (mul_le_mul_of_nonneg_left F (Nat.cast_nonneg (ρ.honest l)))
  unfold Row.loss lossUp; push_cast
  refine mul_le_mul q (le_of_eq_of_le (by ring) t) ?_ (by positivity)
  have := γ.1; have := c.1; have := c.2; have := one_le_ec; positivity
theorem vector_le : 0 ≤ vector ∧ vector ≤ 3840 * (1000 / 1347 / 2 ^ 92) + 1 / 2 ^ 118 := by
  have a : (2 : ℝ) ^ (-0.43 : ℝ) ≤ 1000 / 1347 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 100 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num),
      show (-0.43 : ℝ) * (100 : ℕ) = -(43 : ℕ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
    norm_num
  have b : (2 : ℝ) ^ (-92.43 : ℝ) = 1 / 2 ^ 92 * 2 ^ (-0.43 : ℝ) := by
    rw [show (-92.43 : ℝ) = -(92 : ℕ) + -0.43 by norm_num, rpow_add (by norm_num), rpow_neg (by norm_num), rpow_natCast, one_div]
  have c : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 1 / 2 ^ 118 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show (-118.1 : ℝ) ≤ -(118 : ℕ) by norm_num)).trans (le_of_eq ?_)
    rw [rpow_neg (by norm_num), rpow_natCast, one_div]
  unfold vector
  refine ⟨by positivity, ?_⟩
  rw [b]; norm_num at a c ⊢; linarith
theorem lossS_le (ρ : Row) {Qt : ℕ} (h : Qt ≤ 2 ^ 68) : ρ.lossS Qt ≤ drawsUp ρ := by
  have q : (Qt : ℝ) ≤ 2 ^ 68 := by exact_mod_cast h
  unfold Row.lossS drawsUp
  rw [Rat.cast_mul, Nat.cast_add, Nat.cast_mul]
  refine mul_le_mul ?_ (vector_le.2.trans_eq (by norm_num)) vector_le.1 (by positivity)
  have := mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) ρ.slots)
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]; norm_num at this ⊢; linarith
theorem flip_le {ρ : Row} (r : ρ.Rejects) {f : ℕ} (h0 : 0 < f) (h : expNeg (lQ ρ) ≤ 1 - 1000 / f) : 1 / (1 - ρ.rate) ≤ f / 1000 := by
  have f0 : (0 : ℝ) < f := by exact_mod_cast h0
  have a := exp_neg_le (y := lQ ρ) (by unfold lQ; positivity); have b := cast_le h; push_cast at b
  have c := r.rate_near.2
  rw [M_eq, one_div, ← exp_neg] at c
  exact (one_div_le_one_div_of_le (show (0 : ℝ) < 1000 / f by positivity) (by linarith)).trans_eq (by field_simp)
theorem lamPlus_le {ρ : Row} (h : lamOne ρ ≤ rootUp (lamOne ρ) ^ 2 ∧ lamTwo ρ ≤ rootUp (lamTwo ρ) ^ 2) : lamPlus ρ ≤ lamUp ρ := by
  have p : ∀ x, (0 : ℝ) ≤ rootUp x := fun x => by unfold rootUp root; push_cast; positivity
  have s : ∀ {x : ℚ}, x ≤ rootUp x ^ 2 → √(x : ℝ) ≤ rootUp x := fun h => sqrt_le_iff.2 ⟨p _, by exact_mod_cast h⟩
  have e1 : ((lamOne ρ : ℚ) : ℝ) = ρ.lam + min (ρ.K : ℝ) ρ.m * (3.5 * min (ρ.K : ℝ) ρ.m + 3) / 2 ^ 11 := by
    unfold lamOne; push_cast; norm_num
  have e2 : ((lamTwo ρ : ℚ) : ℝ) = ρ.K * (ρ.bases.map fun b : ℕ => (b : ℝ) ^ 2).sum := by
    have : ∀ l : List ℕ, (((l.map fun b : ℕ => (b : ℚ) ^ 2).sum : ℚ) : ℝ) = (l.map fun b : ℕ => (b : ℝ) ^ 2).sum := fun l => by
      induction l <;> simp_all
    rw [lamTwo, Rat.cast_mul, this, Rat.cast_natCast]
  unfold lamPlus lamUp; dsimp only; rw [← e1, ← e2]; push_cast
  exact pow_le_pow_left₀ (by positivity) (add_le_add (s h.1) (mul_le_mul (by norm_num) (s h.2) (sqrt_nonneg _) (by norm_num))) 2
theorem fits {P N Z Vc Vf : ℕ} {lam : ℚ} {x : ℝ} (hx : x ≤ lam) (h : BlockOk (P / 1000) (N / 1000) (Z / 1000) Vc Vf lam) :
    Lemmas.OneRound.Tok.Block.Fits ⟨Vc - P / 1000, P / 1000, N / 1000, Z / 1000⟩ Vc Vf x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have c := fun {x y : ℚ} (h : x < y) => (Rat.cast_lt (K := ℝ)).2 h
  have g1 := c h1; have g2 := c h2; have g3 := c h3; have g4 := cast_le h4; have g5 := cast_le h5; have g6 := c h6
  have g7 := cast_le h7; have g8 := cast_le h8; have g9 := cast_le h9
  push_cast at g1 g2 g3 g4 g5 g6 g7 g8 g9
  exact ⟨g1, g2, g3, (sub_add_cancel _ _).symm, g4, g5, g6, (mul_le_mul_of_nonneg_right hx g3.le).trans g7, g8, g9⟩
theorem Sheet.Passes.holds {e : Sheet} (h : e.Passes) : e.Holds := by
  obtain ⟨f, k, s, o₁, o₂, n, l, d, p, r, b₁, b₂⟩ := h
  refine ⟨f, k, o₁.1, o₂.1, n, fun j Qs hq y hy => ?_, fun Qt hq => ?_, flip_le f.2.1 p.1 p.2, fits (lamPlus_le r) b₁, fits (lamPlus_le r) b₂⟩
  · obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hy
    have g := l j (n ▸ hj)
    rw [List.getD_eq_getElem?_getD, Option.mem_def.1 hy, Option.getD_some] at g
    have g1 := cast_le g.1; have g2 := cast_le g.2; push_cast at g1 g2
    exact ⟨(loss_le f s o₁ j hq).trans g1, (loss_le f s o₂ j hq).trans g2⟩
  · have := cast_le d; push_cast at this; exact (lossS_le _ hq).trans this
end Rime.Mldsa87.Num
