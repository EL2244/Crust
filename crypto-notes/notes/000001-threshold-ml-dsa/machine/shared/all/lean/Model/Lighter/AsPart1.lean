import Model.Lighter.AsDef
import Model.Reject.NumL
/-! Weights of translations: moments, cuts, and sums over good sets. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
section
variable {E : ((Nat → ℝ) → ℝ) → ℝ} {vs : Nat → Bool} {J : Nat} {F : Nat → (Nat → ℝ) → ℝ} {q : Nat → Nat} {t T : Nat → ℝ} {κ τ : ℝ}
  (P : Pcs E vs J F q t T κ τ) {M : (Nat → ℝ) → ℝ} (hM : ∀ y, 0 ≤ M y) {l : ℝ} (hl : 0 ≤ l)
include P hM hl

theorem EM_bad {m1 : ℝ} (h1 : E (fun y => iv (l < M y) * M y) ≤ m1) :
    E (fun y => M y * (1 - iv (good0 E vs J F t y))) ≤ l * τ + m1 := by
  have a := P.mean.mono (fun y => M y * (1 - iv (good0 E vs J F t y)))
    (fun y => l * (1 - iv (good0 E vs J F t y)) + iv (l < M y) * M y) (fun y => by
      have := hM y
      by_cases g : good0 E vs J F t y <;> by_cases c : l < M y <;>
        simp only [iv, g, c, if_true, if_false] <;> grind)
  rw [P.mean.add, P.mean.smul] at a
  have := mul_le_left hl P.E_bad
  grind

theorem EM_one {m2 : ℝ} (h2 : E (fun y => iv (l < M y) * (M y * M y)) ≤ m2) {j : Nat} (hj : j < J) :
    E (fun y => M y * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y)) ≤ (l + 1 / 2) * (t j * T j) + m2 / 2 * t j := by
  have ht := P.ht j hj
  have it := Noise.inv_pos' ht
  have mt := Field.mul_inv_cancel (a := t j) (by grind)
  have a := P.mean.mono (fun y => M y * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y))
    (fun y => l * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y) + (t j / 2 * (iv (l < M y) * (M y * M y))
      + (t j)⁻¹ / 2 * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y ^ 2))) (fun y => by
      have g0 := (Ga_spec (vs := vs) P.mean (F j) y).1
      have m := hM y
      rw [Semiring.pow_two]
      generalize Ga E vs (F j) y = g at *
      generalize M y = x at *
      have s1 := mul_nonneg' (Std.le_of_lt ht) (sq_nn x)
      have s2 := mul_nonneg' (Std.le_of_lt it) (sq_nn g)
      have s3 := mul_nonneg' (Std.le_of_lt it) (sq_nn (t j * x - g))
      have s4 := mul_nonneg' hl g0
      have e : (t j)⁻¹ * ((t j * x - g) * (t j * x - g))
          = (t j * (t j)⁻¹) * (t j * (x * x)) - 2 * (t j * (t j)⁻¹) * (x * g) + (t j)⁻¹ * (g * g) := by grind
      rw [e, mt] at s3
      by_cases c1 : t j < g <;> by_cases c2 : l < x <;> simp only [iv, c1, c2, if_true, if_false]
      · grind
      · have := mul_le_right g0 (show x ≤ l by grind); grind
      · grind
      · grind)
  rw [P.mean.add, P.mean.add, P.mean.smul, P.mean.smul, P.mean.smul] at a
  have b1 := mul_le_left hl (P.E_X1 hj)
  have b2 := mul_le_left (c := (t j)⁻¹ / 2) (by grind) (P.markov hj (i := 2) (by omega))
  have b3 := mul_le_left (c := t j / 2) (by grind) h2
  have e : (t j)⁻¹ / 2 * (t j ^ 2 * T j) = (t j * (t j)⁻¹) * (t j * T j) / 2 := by grind
  rw [e, mt] at b2
  grind

theorem EM_Xs {m2 : ℝ} (h2 : E (fun y => iv (l < M y) * (M y * M y)) ≤ m2) :
    E (fun y => M y * Xs E vs J F t y) ≤ κ * ((l + 1) * τ + m2) := by
  have m0 : 0 ≤ m2 := Std.le_trans ((Pos.of_mean P.mean).nonneg (fun y => mul_nonneg' (iv_01 _).1 (sq_nn _))) h2
  have a : E (fun y => M y * Xs E vs J F t y)
      = sumTo J (fun j => E (fun y => M y * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y))) := by
    rw [← lin_sumTo P.mean.toLinExp]
    congr 1; funext y; unfold Xs; rw [sumTo_mul_left]
  have b := sumTo_le (n := J) (fun j hj => EM_one P hM hl h2 hj)
  rw [sumTo_add, sumTo_mul_left, sumTo_mul_left] at b
  have c := mul_le_left (c := l + 1 / 2) (by grind) P.sum_tT
  have d := mul_le_left (c := m2 / 2) (by grind) P.sum_t
  have e := mul_nonneg' P.kap_nonneg P.tau_nonneg
  have f := mul_nonneg' P.kap_nonneg m0
  grind

theorem EM_sq {m3 : ℝ} (h3 : E (fun y => iv (l < M y) * M y) ≤ m3) (G : (Nat → ℝ) → ℝ)
    (hG : ∀ y, Ga E vs G y ≤ κ + Xs E vs J F t y) :
    E (fun y => M y * (iv (good0 E vs J F t y) * (Ga E vs G y * Ga E vs G y))) ≤ l * E (fun y => G y * G y) + κ * κ * m3 := by
  have a := P.mean.mono (fun y => M y * (iv (good0 E vs J F t y) * (Ga E vs G y * Ga E vs G y)))
    (fun y => l * (Ga E vs G y * Ga E vs G y) + κ * κ * (iv (l < M y) * M y)) (fun y => by
      have g0 := (Ga_spec (vs := vs) P.mean G y).1
      have m := hM y
      have s := sq_nn (Ga E vs G y)
      have k := mul_nonneg' (sq_nn κ) m
      have s' := mul_nonneg' hl s
      by_cases g : good0 E vs J F t y
      · have g1 := hG y
        rw [P.Xs_good g] at g1
        have s2 := Noise.mul_le_mul4 g0 (show Ga E vs G y ≤ κ by grind) g0 (show Ga E vs G y ≤ κ by grind)
        have s3 := mul_le_left m s2
        by_cases c : l < M y <;> simp only [iv, g, c, if_true, if_false]
        · grind
        · have := mul_le_right s (show M y ≤ l by grind); grind
      · by_cases c : l < M y <;> simp only [iv, g, c, if_true, if_false] <;> grind)
  rw [P.mean.add, P.mean.smul, P.mean.smul] at a
  have b := mul_le_left hl (E_Ga_sq P.mean P.mrg G)
  have c := mul_le_left (sq_nn κ) h3
  grind
end

theorem lim_Mv (g : GSeq) (n : Nat) (u : Nat → ℝ) (s : Nat) : IsLim (fun N => g.E n N fun y => Mv n u y ^ (s + 1))
    (exp (((s : ℝ) + 1) * (s : ℝ) / 2 * sumTo n fun i => u i * u i)) := by
  have e1 : ∀ y, Mv n u y ^ (s + 1) = prodTo n (fun i =>
      exp (-(((s : ℝ) + 1) * u i) * y i + -(((s : ℝ) + 1) * (u i * u i) / 2))) := fun y => by
    rw [Mv, ← exp_nat_mul, prodTo_exp, Noise.cast_add, Noise.cast_one, Field.div_eq_mul_inv, ← sumTo_mul_right, ← sumTo_neg,
      ← sumTo_sub, ← sumTo_mul_left]
    congr 1; apply sumTo_congr; intro i _; grind
  refine HidAux.lim_fun (lim_prodTo n (x := fun N i => E1 (g.h N) (g.K N) fun a =>
      exp (-(((s : ℝ) + 1) * u i) * (g.h N * (a : ℝ)) + -(((s : ℝ) + 1) * (u i * u i) / 2)))
    (fun i _ => HidAux.lim_plain_exp g _ _)) (fun N => ?_) ?_
  · rw [funext e1, g.E_prod n N (fun i y => exp (-(((s : ℝ) + 1) * u i) * y + -(((s : ℝ) + 1) * (u i * u i) / 2)))]
  · rw [prodTo_exp, ← sumTo_mul_left]; congr 1; apply sumTo_congr; intro i _; grind

theorem ev_cut (g : GSeq) (n : Nat) (u : Nat → ℝ) {W l m : Rat} (h : CutAt W l m) (hu : sumTo n (fun i => u i * u i) ≤ ofRat W) :
    Ev fun N => g.E n N (fun y => iv (ofRat l < Mv n u y) * (Mv n u y * Mv n u y)) ≤ ofRat m ∧
      g.E n N (fun y => iv (ofRat l < Mv n u y) * Mv n u y) ≤ ofRat m := by
  obtain ⟨h1, s, hs⟩ := h
  have l1 : (1 : ℝ) ≤ ofRat l := Real.ofRat_le.2 h1
  have s0 := Noise.cast_nonneg (K := ℝ) s
  have ep := exp_pos (((s : ℝ) + 2) * ((s : ℝ) + 1) * ofRat W / 2)
  have le : exp ((((s + 1 : Nat) : ℝ) + 1) * ((s + 1 : Nat) : ℝ) / 2 * sumTo n fun i => u i * u i)
      ≤ exp (((s : ℝ) + 2) * ((s : ℝ) + 1) * ofRat W / 2) := by
    apply exp_le_exp
    rw [Noise.cast_add, Noise.cast_one]
    have := mul_le_left (c := ((s : ℝ) + 1 + 1) * ((s : ℝ) + 1) / 2)
      (by have := mul_nonneg' (show 0 ≤ (s : ℝ) + 1 + 1 by grind) (show 0 ≤ (s : ℝ) + 1 by grind); grind) hu
    grind
  refine (lim_ev_le (lim_Mv g n u (s + 1)) (c := ofRat m * ofRat l ^ s) (by grind)).mono fun N hN => ?_
  have M := g.mean_E n N
  have a := M.mono _ _ fun y => HidAux.cut_pow (M := Mv n u y) (l := ofRat l) (exp_pos _) (by grind) 2 s
  rw [lin_mul_right M.toLinExp, show 2 + s = s + 1 + 1 by omega] at a
  have lp := Noise.pow_pos' (show 0 < ofRat l by grind) s
  have b : g.E n N (fun y => iv (ofRat l < Mv n u y) * (Mv n u y * Mv n u y)) ≤ ofRat m := by
    simp only [Semiring.pow_two] at a
    apply Noise.le_of_mul_le lp
    have := Std.le_trans a hN
    grind
  refine ⟨b, Std.le_trans (M.mono _ _ fun y => ?_) b⟩
  have p : 0 < Mv n u y := exp_pos _
  by_cases c : ofRat l < Mv n u y
  · rw [iv_true c]
    have := mul_le_left (Std.le_of_lt p) (show 1 ≤ Mv n u y by grind)
    grind
  · rw [iv_false c]; grind

variable {p : Part} {L : Rat} {ν : Bool → Nat → Int} {b : Pat}

theorem dh_zero (p : Part) (L : Rat) {x : Nat → Int} {i : Nat} (h : x i = 0) : p.dh L x i = 0 := by
  unfold Part.dh; rw [h, Ring.intCast_zero, Field.div_eq_mul_inv]; grind

theorem cast_cnt (b : Pat) : ((cnt b : Nat) : ℝ) = sumTo 32 fun a => if (b a).isSome then 1 else 0 := by
  unfold cnt; rw [Num.cast_sumTo]; apply sumTo_congr; intro a _; split
  · exact Noise.cast_one
  · exact Semiring.natCast_zero

theorem sel_sq {Bt : ℝ} (hd : 0 < p.d) (hn : ∀ a j, a < 32 → p.ipb a (p.dh L (ν j)) (p.dh L (ν j)) ≤ Bt) (b : Pat) :
    sumTo p.n (fun i => p.dh L (selI p.d ν b) i * p.dh L (selI p.d ν b) i) ≤ ((cnt b : Nat) : ℝ) * Bt := by
  rw [cast_cnt, ← sumTo_mul_right, Part.n, sumTo_mul_index]
  apply sumTo_le; intro a ha
  have e : ∀ t, t < p.d → (a * p.d + t) / p.d = a := fun t ht => by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt ht]; rfl
  cases hb : b a with
  | none =>
    rw [sumTo_eq_zero (fun t ht => by rw [dh_zero p L (x := selI p.d ν b) (by unfold selI; rw [e t ht, hb])]; grind)]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]; grind
  | some j =>
    simp only [Option.isSome_some, if_true, Semiring.one_mul]
    refine Std.le_trans (Std.le_of_eq (sumTo_congr fun t ht => ?_)) (hn a j ha)
    have : selI p.d ν b (a * p.d + t) = ν j (p.d * a + t) := by unfold selI; rw [e t ht, hb, Nat.mul_comm a]
    unfold Part.dh; rw [this]

theorem translate (h : p.Ok L) (hs : ∀ j, Supp p.n (ν j)) (b : Pat) (N : Nat) {Φ : (Nat → ℝ) → ℝ} (h0 : ∀ y, 0 ≤ Φ y) :
    EAp p L N (fun k => inI p L ν b N k * Φ (sub p L ν b (ptp p L N k)))
      ≤ E1p p L N (fun y => Mv p.n (p.dh L (selI p.d ν b)) y * Φ y) := by
  have e0 : Rej.pt ((p.gr L).h N) (fun i => p.dI N (selI p.d ν b i)) = p.dh L (selI p.d ν b) :=
    funext fun i => (Part.dh_grid h N _ i).symm
  have a := EA_translate ((p.gr L).h N) ((p.gr L).K N) p.n (fun i => p.dI N (selI p.d ν b i))
    (fun i hi => by
      have : selI p.d ν b i = 0 := by unfold selI; split; exact hs _ i hi; rfl
      show p.dI N _ = 0
      rw [this]; unfold Part.dI; simp) (Φ := fun k => Φ (ptp p L N k)) (fun _ => h0 _)
  rw [e0] at a
  have e : ∀ k : Nat → Int, ptp p L N (fun i => k i - p.dI N (selI p.d ν b i)) = sub p L ν b (ptp p L N k) := fun k => by
    funext i
    have := congrFun e0 i
    unfold sub; rw [← this]; unfold ptp Rej.pt; rw [Ring.intCast_sub]; grind
  simp only [e] at a
  exact a
end Lighter.As
