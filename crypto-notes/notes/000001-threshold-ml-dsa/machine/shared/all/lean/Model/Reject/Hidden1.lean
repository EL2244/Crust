import Model.Reject.Trunc
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace HidAux
open ModelAux

variable {α : Type} {E : (α → ℝ) → ℝ}

theorem expPow_append (E : (α → ℝ) → ℝ) (a l : Nat) (F : List α → ℝ) :
    expPow E (a + l) F = expPow E a (fun u => expPow E l (fun w => F (u ++ w))) := by
  induction a generalizing F with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + l = (a + l) + 1 by omega]
    show E _ = E _
    congr 1; funext x
    exact ih _

theorem vecE_append (E : (α → ℝ) → ℝ) (a₀ : α) (a l : Nat) (F : (Nat → α) → ℝ) :
    vecE E a₀ (a + l) F = vecE E a₀ a (fun x => vecE E a₀ l (fun z => F (fun i => if i < a then x i else z (i - a)))) := by
  unfold vecE
  rw [expPow_append]
  apply expPow_congr; intro u hu
  congr 1; funext w
  congr 1; funext i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, hu]
  split <;> rfl

theorem vecE_blocks (h : LinExp E) (a₀ : α) (m l : Nat) (H : Nat → (Nat → α) → ℝ)
    (hH : ∀ j z z', (∀ t, t < l → z t = z' t) → H j z = H j z') :
    vecE E a₀ (m * l) (fun x => prodTo m (fun j => H j (fun t => x (l * j + t)))) = prodTo m (fun j => vecE E a₀ l (H j)) := by
  have lin : LinExp (vecE E a₀ l) := ⟨fun F G => (h.pow l).add _ _, fun c F => (h.pow l).smul c _⟩
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    have lin' : LinExp (vecE E a₀ (m * l)) := ⟨fun F G => (h.pow _).add _ _, fun c F => (h.pow _).smul c _⟩
    rw [Nat.succ_mul, vecE_append, prodTo_succ, ← ih, ← lin_mul_right lin']
    congr 1; funext x
    rw [← lin.smul]
    congr 1; funext z
    rw [prodTo_succ]
    congr 1
    · apply prodTo_congr; intro j hj
      apply hH; intro t ht
      have : l * j + t < m * l := by
        have := Nat.mul_le_mul_left l (show j + 1 ≤ m by omega)
        rw [Nat.mul_comm m l]; rw [Nat.mul_succ] at this; omega
      exact if_pos this
    · apply hH; intro t _
      have e : l * m = m * l := Nat.mul_comm _ _
      show (if l * m + t < m * l then _ else _) = _
      rw [if_neg (by omega), show l * m + t - m * l = t by omega]

attribute [local irreducible] prodTo expPow vecE sumVec sumSub

theorem small_pow (m : Nat) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ (1 + η) ^ m - 1 ≤ ε := by
  have m0 := Noise.cast_nonneg (K := ℝ) m
  have key : ∀ e : ℝ, 0 < e → e ≤ 1 → e ≤ ε → ∃ η : ℝ, 0 < η ∧ (1 + η) ^ m - 1 ≤ ε := fun e h0 h1 h2 => by
    have p : 0 < e / (2 * ((m : ℝ) + 1)) := dpos h0 (by grind)
    have q : e / (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) = e := Field.div_mul_cancel (by grind)
    refine ⟨_, p, ?_⟩
    generalize e / (2 * ((m : ℝ) + 1)) = η at *
    have := one_add_pow_le (Std.le_of_lt p) m (by grind)
    grind
  rcases Std.le_total (a := ε) (b := 1) with h | h
  · exact key ε hε h (Std.le_refl _)
  · exact key 1 (by grind) (Std.le_refl _) h

theorem ev_rel {x : Nat → ℝ} {L e : ℝ} (h : IsLim x L) (hL : 0 < L) (he : 0 < e) : Ev (fun N => ab (x N - L) ≤ e * L) := by
  obtain ⟨N0, hN⟩ := h (e * L) (mul_pos' he hL)
  exact ⟨N0, fun N hn => ab_le (hN N hn).1 (by have := (hN N hn).2; grind)⟩

theorem prod_rel (m : Nat) (f X : Nat → ℝ) {e e' : ℝ} (he : 0 ≤ e) (he' : (1 + e) ^ m - 1 ≤ e') (hX : ∀ i, i < m → 0 ≤ X i)
    (h : ∀ i, i < m → ab (f i - X i) ≤ e * X i) : ab (prodTo m f - prodTo m X) ≤ e' * prodTo m X :=
  Std.le_trans (prod_near m f X X he (fun i hi => ⟨h i hi, Std.le_of_eq (ab_of_nonneg (hX i hi))⟩))
    (mul_le_right (prodTo_nonneg hX) he')

theorem sum_rel (m : Nat) (a f X : Nat → ℝ) {e : ℝ} (hX : ∀ i, i < m → 0 ≤ X i)
    (h : ∀ i, i < m → ab (f i - X i) ≤ e * X i) :
    ab (sumTo m (fun i => a i * f i) - sumTo m (fun i => a i * X i)) ≤ e * sumTo m (fun i => ab (a i) * X i) ∧
    ab (sumTo m (fun i => a i * X i)) ≤ sumTo m (fun i => ab (a i) * X i) := by
  constructor
  · rw [← sumTo_sub, ← sumTo_mul_left]
    refine Std.le_trans (ab_sumTo _ _) (sumTo_le (fun i hi => ?_))
    rw [show a i * f i - a i * X i = a i * (f i - X i) by grind, ab_mul]
    have := mul_le_left (ab_nonneg (a i)) (h i hi)
    grind
  · refine Std.le_trans (ab_sumTo _ _) (sumTo_le (fun i hi => ?_))
    rw [ab_mul, ab_of_nonneg (hX i hi)]; exact Std.le_refl _

theorem prod_le_pow (m : Nat) (f : Nat → ℝ) {C : ℝ} (h : ∀ i, i < m → 0 ≤ f i ∧ f i ≤ C) : prodTo m f ≤ C ^ m := by
  rw [← prodTo_const]; exact prodTo_le (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)

theorem sum_le_mul (m : Nat) (f : Nat → ℝ) {C : ℝ} (h : ∀ i, i < m → f i ≤ C) : sumTo m f ≤ (m : ℝ) * C := by
  rw [← sumTo_const]; exact sumTo_le h

theorem cast_bound {x : Int} {C : Nat} (h : x.natAbs ≤ C) : -(C : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (C : ℝ) := by
  have a : (0 : ℝ) ≤ ((x + C : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have b : (0 : ℝ) ≤ ((C - x : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [Ring.intCast_add, Ring.intCast_natCast] at a
  rw [Ring.intCast_sub, Ring.intCast_natCast] at b
  constructor <;> grind

noncomputable def x1 (a : Int) : ℝ := (a : ℝ) / sv
noncomputable def d1 (a : Int) : ℝ := (a : ℝ) * (16476570255361 / 16476570255360) / (sv * r2)

theorem div_bound {a w C B : ℝ} (hw : 0 < w) (h1 : -C ≤ a) (h2 : a ≤ C) (h : C ≤ B * w) : -B ≤ a / w ∧ a / w ≤ B := by
  have e : a / w * w = a := Field.div_mul_cancel (by grind)
  generalize a / w = z at *
  constructor
  · exact Noise.le_of_mul_le hw (by grind)
  · exact Noise.le_of_mul_le hw (by grind)

theorem x1_bound {a : Int} (h : a.natAbs ≤ 381207552) : -552 ≤ x1 a ∧ x1 a ≤ 552 := by
  have b := cast_bound h
  rw [Noise.cast_lit] at b
  have := sv_range.1
  exact div_bound sv_pos b.1 b.2 (by grind)

theorem d1_bound {a : Int} (h : a.natAbs ≤ 40000) : -1 ≤ d1 a ∧ d1 a ≤ 1 := by
  have b := cast_bound h
  rw [Noise.cast_lit] at b
  have := sv_range.1
  exact div_bound (C := 40001) (by unfold r2; grind) (by grind) (by grind) (by unfold r2; grind)

theorem ker_le {h : ℝ} (hh : 0 < h) (K : Nat) (y : ℝ) {x C : ℝ} (h1 : -552 ≤ x) (h2 : x ≤ 552) (hC : cK h K ≤ C) :
    ker h K y x ≤ C * exp 160000 := by
  have c0 : 0 < cK h K := dpos (Zg_pos h K) (th_pos (bb_div_pos hh) 0)
  have a := sq_nn (y - 92 / 91 * x)
  have b := mul_nonneg' (show 0 ≤ 552 - x by grind) (show 0 ≤ 552 + x by grind)
  have e : exp (-((y - x) * (y - x) / (2 * bb)) + y * y / 2) ≤ exp 160000 := exp_le_exp (by unfold bb; grind)
  exact Noise.mul_le_mul4 (Std.le_of_lt c0) hC (Std.le_of_lt (exp_pos _)) e

variable (g : GSeq)

theorem lim_fun {x x' : Nat → ℝ} {y y' : ℝ} (h : IsLim x y) (e : ∀ N, x N = x' N) (e' : y = y') : IsLim x' y' := by
  rw [← e', ← funext e]; exact h

theorem lim_ker_exp (x s k : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N) (fun a =>
    ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x * exp (s * (g.h N * (a : ℝ)) + k))) (exp (s * x + s * s * bb / 2 + k)) := by
  refine lim_fun (IsLim.smul (exp k) (lim_ker g (g.lim_exp (v := bb) (by unfold bb; grind) x s))) (fun N => ?_) ?_
  · rw [← (mean_E1 _ _).smul]; congr 1; funext a; rw [exp_add]; grind
  · rw [exp_add _ k]; grind

theorem lim_plain_exp (s k : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N) (fun a => exp (s * (g.h N * (a : ℝ)) + k)))
    (exp (s * s / 2 + k)) := by
  refine lim_fun (IsLim.smul (exp k) (g.lim_E1 (g.lim_exp (v := 1) (by grind) 0 s))) (fun N => ?_) ?_
  · rw [← (mean_E1 _ _).smul]; congr 1; funext a; rw [exp_add]; grind
  · rw [exp_add _ k, CommSemiring.mul_comm]; congr 2; grind

theorem ev_cK : ∃ C : ℝ, 0 ≤ C ∧ Ev (fun N => cK (g.h N) (g.K N) ≤ C) := by
  have p : 0 < G 1 / G bb := dpos (G_pos (by grind)) (G_pos (by unfold bb; grind))
  exact ⟨G 1 / G bb + 1, by grind, lim_ev_le (lim_cK g) (by grind)⟩

theorem exp_le_two : exp (693 / 1000) ≤ 2 := by
  have a := (exp_neg_taylor (x := 693 / 1000) (by grind) (by grind) 5).1
  have e := ofRat_S (-(693 / 1000)) 10
  rw [Real.ofRat_neg, Real.ofRat_div] at e
  have b : ofRat (1 / 2) ≤ ofRat (S (-(693 / 1000) : Rat) 10) := Real.ofRat_le.2 (by decide +kernel)
  rw [e, Real.ofRat_div] at b
  have c : (1 / 2 : ℝ) ≤ exp (-(693 / 1000)) := Std.le_trans b a
  have d := exp_mul_exp_neg (693 / 1000)
  have f := mul_le_left (Std.le_of_lt (exp_pos (693 / 1000))) c
  grind

theorem exp_le_pow {y : ℝ} (m : Nat) (hy : y ≤ (m : ℝ) * (693 / 1000)) : exp y ≤ 2 ^ m := by
  refine Std.le_trans (exp_le_exp hy) ?_
  rw [exp_nat_mul]
  exact pow_le_pow_left' (Std.le_of_lt (exp_pos _)) exp_le_two m

end HidAux
end Rej
