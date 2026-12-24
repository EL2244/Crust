import Model.Lighter.AsCast
/-! Bounds that hold in the limit. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

def LeEv (u : Nat → ℝ) (a : ℝ) : Prop := ∀ e : ℝ, 0 < e → Ev fun N => u N ≤ a + e

theorem tiny {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * C ≤ e := by
  have p : 0 < C + 1 + e := by grind
  have m : e / (C + 1 + e) * (C + 1 + e) = e := Field.div_mul_cancel (by grind)
  have q : 0 < e / (C + 1 + e) := by rw [Field.div_eq_mul_inv]; exact mul_pos' he (Noise.inv_pos' p)
  refine ⟨e / (C + 1 + e), q, ?_, ?_⟩
  · apply Noise.le_of_mul_le p; grind
  · have := mul_pos' q (show 0 < 1 + e by grind)
    grind

theorem LeEv.mono {u : Nat → ℝ} {a a' : ℝ} (h : LeEv u a) (k : a ≤ a') : LeEv u a' :=
  fun e he => (h e he).mono fun _ hN => by grind
theorem LeEv.congr {u u' : Nat → ℝ} {a : ℝ} (h : LeEv u a) (k : ∀ N, u' N = u N) : LeEv u' a :=
  fun e he => (h e he).mono fun N hN => by rw [k N]; exact hN
theorem leEv_of_lim {u : Nat → ℝ} {L a : ℝ} (h : IsLim u L) (k : L ≤ a) : LeEv u a :=
  fun e he => lim_ev_le h (by grind)
theorem LeEv.add {u u' : Nat → ℝ} {a a' : ℝ} (h : LeEv u a) (k : LeEv u' a') : LeEv (fun N => u N + u' N) (a + a') :=
  fun e he => ((h (e / 2) (by grind)).and (k (e / 2) (by grind))).mono fun N hN => by
    have := hN.1; have := hN.2; grind
theorem LeEv.mul {u u' : Nat → ℝ} {a a' : ℝ} (h : LeEv u a) (k : LeEv u' a') (h0 : ∀ N, 0 ≤ u N) (k0 : ∀ N, 0 ≤ u' N)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') : LeEv (fun N => u N * u' N) (a * a') := fun e he => by
  obtain ⟨η, e0', e1, e2⟩ := tiny (C := a + a' + 1) (by grind) he
  refine ((h η e0').and (k η e0')).mono fun N hN => ?_
  have s := Noise.mul_le_mul4 (h0 N) hN.1 (k0 N) hN.2
  have t := mul_le_left (Std.le_of_lt e0') e1
  grind
theorem leEv_prod (m : Nat) {u : Nat → Nat → ℝ} {a : Nat → ℝ} (h : ∀ i, i < m → LeEv (fun N => u N i) (a i))
    (h0 : ∀ N i, i < m → 0 ≤ u N i) (ha : ∀ i, i < m → 0 ≤ a i) : LeEv (fun N => prodTo m (u N)) (prodTo m a) := by
  induction m with
  | zero => intro e he; exact ev_of_forall fun N => by simp only [prodTo_zero]; grind
  | succ m ih =>
    simp only [prodTo_succ]
    exact (ih (fun i hi => h i (by omega)) (fun N i hi => h0 N i (by omega)) (fun i hi => ha i (by omega))).mul (h m (by omega))
      (fun N => prodTo_nonneg fun i hi => h0 N i (by omega)) (fun N => h0 N m (by omega))
      (prodTo_nonneg fun i hi => ha i (by omega)) (ha m (by omega))
theorem LeEv.sq {u : Nat → ℝ} {a η : ℝ} (h : LeEv u (a * a)) (ha : 0 ≤ a) (hη : 0 < η) : Ev fun N => u N ≤ (a + η) * (a + η) :=
  (h (η * η) (mul_pos' hη hη)).mono fun N hN => by
    have := mul_nonneg' ha (Std.le_of_lt hη); grind

section
variable {α : Type} {E : Nat → (α → ℝ) → ℝ}
/-- The norm of G is at most a in the limit. -/
def Sq (E : Nat → (α → ℝ) → ℝ) (G : α → ℝ) (a : ℝ) : Prop := 0 ≤ a ∧ LeEv (fun N => E N fun y => G y * G y) (a * a)
theorem Sq.mono {G : α → ℝ} {a a' : ℝ} (h : Sq E G a) (k : a ≤ a') : Sq E G a' :=
  ⟨Std.le_trans h.1 k, h.2.mono (Noise.mul_le_mul4 h.1 k h.1 k)⟩
theorem Sq.congr {G G' : α → ℝ} {a : ℝ} (h : Sq E G a) (k : ∀ y, G' y = G y) : Sq E G' a := by
  rw [show G' = G from funext k]; exact h
variable (hE : ∀ N, Mean (E N))
include hE
theorem sq_const {c : ℝ} (hc : 0 ≤ c) : Sq E (fun _ => c) c :=
  ⟨hc, fun e he => ev_of_forall fun N => by
    show E N (fun _ => c * c) ≤ c * c + e
    rw [(hE N).const]; grind⟩
theorem Sq.add {G H : α → ℝ} {a b : ℝ} (h : Sq E G a) (k : Sq E H b) : Sq E (fun y => G y + H y) (a + b) := by
  have ha := h.1
  have hb := k.1
  refine ⟨by grind, fun e he => ?_⟩
  obtain ⟨η, e0', e1, e2⟩ := tiny (C := 4 * (a + b) + 4) (by grind) he
  refine ((h.2.sq ha e0').and (k.2.sq hb e0')).mono fun N hN => ?_
  have m := (Pos.of_mean (hE N)).mink 1 (by omega) G H (a := a + η) (b := b + η) (by grind) (by grind)
    (by simp only [pow21]; exact hN.1) (by simp only [pow21]; exact hN.2)
  simp only [pow21] at m
  have t := mul_le_left (Std.le_of_lt e0') e1
  grind
theorem Sq.smul {G : α → ℝ} {a c : ℝ} (h : Sq E G a) (hc : 0 ≤ c) : Sq E (fun y => c * G y) (c * a) := by
  refine ⟨mul_nonneg' hc h.1, ?_⟩
  have k : LeEv (fun _ => c * c) (c * c) := fun e he => ev_of_forall fun _ => by grind
  have m := k.mul h.2 (fun _ => sq_nn c) (fun N => (Pos.of_mean (hE N)).nonneg fun y => sq_nn _) (sq_nn c) (sq_nn a)
  refine (m.congr fun N => ?_).mono (Std.le_of_eq (by grind))
  rw [← (hE N).smul]; congr 1; funext y; grind
theorem Sq.neg {G : α → ℝ} {a : ℝ} (h : Sq E G a) : Sq E (fun y => -G y) a :=
  ⟨h.1, h.2.congr fun N => by congr 1; funext y; grind⟩
theorem sq_sum (m : Nat) {G : Nat → α → ℝ} {a : Nat → ℝ} (h : ∀ i, i < m → Sq E (G i) (a i)) :
    Sq E (fun y => sumTo m fun i => G i y) (sumTo m a) := by
  induction m with
  | zero => simp only [sumTo_zero]; exact sq_const hE (Std.le_refl _)
  | succ m ih => simp only [sumTo_succ]; exact (ih fun i hi => h i (by omega)).add hE (h m (by omega))
/-- The mean of (G − 1)² from the means of G and of G². -/
theorem E_sub_one (N : Nat) (G : α → ℝ) : E N (fun y => (G y - 1) * (G y - 1)) = E N (fun y => G y * G y) + (-2 * E N G + 1) := by
  rw [← (hE N).smul, ← (hE N).const 1, ← (hE N).add, ← (hE N).add]
  congr 1; funext y; rw [(hE N).const]; grind
theorem leEv_sub_one {G : α → ℝ} {q : ℝ} (h : LeEv (fun N => E N fun y => G y * G y) q) (k : IsLim (fun N => E N G) 1) :
    LeEv (fun N => E N fun y => (G y - 1) * (G y - 1)) (q - 1) :=
  ((h.add (leEv_of_lim (IsLim.add (IsLim.smul (-2) k) (IsLim.const 1)) (Std.le_refl _))).congr fun N => E_sub_one hE N G).mono
    (Std.le_of_eq (by grind))
end

def cntN (b : Pat) (n : Nat) : Nat := sumTo n fun a => if (b a).isSome then 1 else 0
theorem cntN_succ (b : Pat) (n : Nat) : cntN b (n + 1) = cntN b n + if (b n).isSome then 1 else 0 := by
  unfold cntN; conv => lhs; unfold sumTo
theorem cntN_zero (b : Pat) : cntN b 0 = 0 := by unfold cntN; unfold sumTo; rfl
theorem cntN_le (b : Pat) (n : Nat) : cntN b n ≤ n := sumN_le n _ (fun a => by split <;> omega)
theorem sum_cnt (b : Pat) (x y : ℝ) (n : Nat) :
    sumTo n (fun a => if (b a).isSome then x else y) = ((cntN b n : Nat) : ℝ) * x + ((n : ℝ) - ((cntN b n : Nat) : ℝ)) * y := by
  induction n with
  | zero => rw [sumTo_zero, cntN_zero, Semiring.natCast_zero]; grind
  | succ n ih =>
    rw [sumTo_succ, ih, cntN_succ]
    cases (b n).isSome
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Noise.cast_add, Noise.cast_one]; grind
    · simp only [if_true, Noise.cast_add, Noise.cast_one]; grind
theorem prod_cnt (b : Pat) (q : ℝ) (n : Nat) : prodTo n (fun a => if (b a).isSome then 1 else q) = q ^ (n - cntN b n) := by
  induction n with
  | zero => rw [prodTo_zero, cntN_zero, Nat.sub_zero, Semiring.pow_zero]
  | succ n ih =>
    have := cntN_le b n
    rw [prodTo_succ, ih, cntN_succ]
    cases (b n).isSome
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      rw [show n + 1 - cntN b n = n - cntN b n + 1 by omega, Semiring.pow_succ]
    · simp only [if_true]
      rw [show n + 1 - (cntN b n + 1) = n - cntN b n by omega, Semiring.mul_one]
theorem prod_one_out {i : Nat} (hi : i < 32) (x y : ℝ) : prodTo 32 (fun a => if a = i then x else y) = x * y ^ 31 := by
  have key : ∀ n, prodTo n (fun a => if a = i then x else y) = if i < n then x * y ^ (n - 1) else y ^ n := fun n => by
    induction n with
    | zero => rw [prodTo_zero, if_neg (by omega), Semiring.pow_zero]
    | succ n ih =>
      rw [prodTo_succ, ih]
      by_cases c : i < n
      · rw [if_pos c, if_neg (by omega), if_pos (by omega), show n + 1 - 1 = n - 1 + 1 by omega, Semiring.pow_succ, Semiring.mul_assoc]
      · by_cases c' : n = i
        · rw [if_neg c, if_pos c', if_pos (by omega), Nat.add_sub_cancel, CommSemiring.mul_comm]
        · rw [if_neg c, if_neg c', if_neg (by omega), Semiring.pow_succ]
  rw [key, if_pos hi]
end Lighter.As
