import MaskShift.Laws
import Mathlib.Algebra.BigOperators.Field
/-! Late guess. Hiding is assumed only against five named distinguishers on (m, r): dOne and dStar for each of the two distributions, and dTwo. None calls any part of the process more than four times (see counts). -/
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace MaskShift
open Law
variable {Mg S R St V J T : Type} [Fintype Mg] [Fintype S] [Fintype R] [Nonempty R] [Fintype St] [Fintype V] [Fintype J] [DecidableEq J] [Fintype T]
def Law.p (L : Law Bool) : ℝ := L.E fun b => b.toNat
theorem p_mem (L : Law Bool) : 0 ≤ L.p ∧ L.p ≤ 1 := ⟨L.le_E fun _ => by positivity, L.E_le fun b => by cases b <;> simp⟩
/-- Gen; the state from m; the process in two halves (name a guess, then output a bit when told equal or not); the law of v -/
structure Late (Mg S R St V J T : Type) [Fintype Mg] [Fintype S] [Fintype R] [Fintype St] [Fintype V] [Fintype J] [Fintype T] where
  gen : Law (Mg × S × R)
  st : Mg → Law St
  name : St → V → Law (J × T)
  fin : T → Bool → Law Bool
  L : St → R → Law V
/-- the program A on (m, r) and on (m, uniform) accepts with chances within eps -/
def Hides (gen : Law (Mg × S × R)) (ε : ℝ) (A : Mg → R → Law Bool) : Prop :=
  |gen.E (fun x => (A x.1 x.2.2).p) - gen.E (fun x => (unif R).E fun r => (A x.1 r).p)| ≤ ε
namespace Late
variable (X : Late Mg S R St V J T) (g : Mg × S × R → St → J)
/-- the mean of L_r over uniform r -/
def L' (σ : St) : Law V := (unif R).bind (X.L σ)
/-- true: L_r, false: its mean -/
def law (c : Bool) (σ : St) (r : R) : Law V := if c then X.L σ r else X.L' σ
def guess (c : Bool) (σ : St) (r : R) : Law (J × T) := (X.law c σ r).bind (X.name σ)
def play (c : Bool) (σ : St) (r : R) (j : J) : Law Bool := (X.guess c σ r).bind fun y => X.fin y.2 (y.1 = j)
/-- the game -/
def bit (c : Bool) : Law Bool := X.gen.bind fun x => (X.st x.1).bind fun σ => X.play c σ x.2.2 (g x σ)
def beta : ℝ := X.gen.E fun x => (X.st x.1).E fun σ => (X.guess false σ x.2.2).Pr (·.1 ≠ g x σ)
/-- D_1: st, name, fin once each -/
def dOne (c : Bool) (m : Mg) (r : R) : Law Bool := (X.st m).bind fun σ => (X.guess c σ r).bind fun y => X.fin y.2 false
/-- the bit with gamma*: st once, name twice, fin once -/
def dStar (c : Bool) (m : Mg) (r : R) : Law Bool := (X.st m).bind fun σ => (X.guess false σ r).bind fun y => X.play c σ r y.1
/-- a signed run: guess, whether D_0 and D_1 differ, the sign; name once, fin twice -/
def half (σ : St) (r : R) : Law (J × Bool × Bool) := (unif Bool).bind fun c => (X.guess c σ r).bind fun y => (X.fin y.2 true).bind fun a =>
  (X.fin y.2 false).map fun b => (y.1, a != b, a == c)
/-- the two-run statistic as a bit, of mean (4 + statistic) / 8: st once, name twice, fin four times -/
def dTwo (m : Mg) (r : R) : Law Bool := (X.st m).bind fun σ => (X.half σ r).bind fun u => (X.half σ r).bind fun w =>
  if u.1 = w.1 ∧ u.2.1 ∧ w.2.1 then .pure (u.2.2 == w.2.2) else unif Bool
def φ (σ : St) (j : J) (v : V) : ℝ := (X.name σ v).E fun y => ind (y.1 = j) * ((X.fin y.2 true).p - (X.fin y.2 false).p)
def Z (σ : St) (r : R) (j : J) : ℝ := (X.L σ r).E (X.φ σ j) - (X.L' σ).E (X.φ σ j)
/-- the bound of the masking lemma, at every state -/
def Sq (l2 : ℝ) : Prop := ∀ σ φ, (unif R).E (fun r => ((X.L σ r).E φ - (X.L' σ).E φ) ^ 2) ≤ l2 * (X.L' σ).E fun v => φ v ^ 2
theorem play_p (c σ r j) : (X.play c σ r j).p = (X.guess c σ r).E (fun y => (X.fin y.2 false).p) + (X.law c σ r).E (X.φ σ j) := by
  simp only [play, guess, Law.p, E_bind, φ, ← E_add]
  congr 1; funext v; congr 1; funext y
  by_cases h : y.1 = j <;> simp [h, ind, Law.p]
/-- a secret-free value that reads r only through v: the two laws differ by 2 eps -/
theorem free {ε} {A : Bool → Mg → R → Law Bool} {h : St → V → ℝ}
    (a : ∀ c m r, (A c m r).p = (X.st m).E fun σ => (X.law c σ r).E (h σ)) (H : ∀ c, Hides X.gen ε (A c)) :
    |X.gen.E (fun x => (A true x.1 x.2.2).p) - X.gen.E (fun x => (A false x.1 x.2.2).p)| ≤ 2 * ε := by
  have q : ∀ m, ((unif R).E fun r => (A false m r).p) = (unif R).E fun r => (A true m r).p := fun m => by
    simp only [a]; rw [E_comm, E_comm (unif R)]; congr 1; funext σ
    simp [law, L']
  have a := H true; have b := H false; simp only [Hides, q] at a b
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem two_p (m r) : (X.dTwo m r).p = (4 + (X.st m).E fun σ => ∑ j, X.Z σ r j ^ 2) / 8 := by
  let s : J × Bool × Bool → ℝ := fun u => if u.2.1 then if u.2.2 then 2 else -2 else 0
  have ub : ∀ f : Bool → ℝ, (unif Bool).E f = (f true + f false) / 2 := fun f => by simp [E_unif]
  have h : ∀ σ j, (X.half σ r).E (fun u => ind (u.1 = j) * s u) = X.Z σ r j := fun σ j => by
    have k : ∀ c (y : J × T), ((X.fin y.2 true).E fun a => (X.fin y.2 false).E fun b => ind (y.1 = j) * s (y.1, a != b, a == c)) =
        (if c then 2 else -2) * (ind (y.1 = j) * ((X.fin y.2 true).p - (X.fin y.2 false).p)) := fun c y => by
      have : ∀ a b : Bool, ind (y.1 = j) * s (y.1, a != b, a == c) = (if c then 2 else -2) * (ind (y.1 = j) * ((a.toNat : ℝ) - b.toNat)) := fun a b => by
        cases a <;> cases b <;> cases c <;> simp [s] <;> ring
      simp only [this, E_mul, E_sub, E_const, Law.p]
    simp only [half, E_bind, E_map, k]; simp only [guess, E_bind, E_mul, ub, law, Z]; unfold φ; simp; ring
  have t : ∀ u w : J × Bool × Bool, (if u.1 = w.1 ∧ u.2.1 ∧ w.2.1 then Law.pure (u.2.2 == w.2.2) else unif Bool).E (fun b => (b.toNat : ℝ)) =
      1 / 2 + 1 / 8 * ∑ j, (ind (u.1 = j) * s u) * (ind (w.1 = j) * s w) := fun u w => by
    simp only [mul_assoc]; rw [sum_ind]
    obtain ⟨i, a, b⟩ := u; obtain ⟨j, c, d⟩ := w
    by_cases q : j = i
    · subst q; cases a <;> cases b <;> cases c <;> cases d <;> simp [s, ub, ind] <;> norm_num
    · simp [ind_neg q, Ne.symm q, ub]
  simp only [dTwo, Law.p, E_bind, t, E_add, E_const, E_mul, E_sum, E_mul', h, sq]; ring
theorem phi_sq (σ v) : ∑ j, X.φ σ j v ^ 2 ≤ 1 := by
  refine (sum_le_sum fun j _ => (E_sq _ _).trans ((X.name σ v).E_mono (g := fun y => ind (y.1 = j) * 1) fun y => ?_)).trans ?_
  · have := p_mem (X.fin y.2 true); have := p_mem (X.fin y.2 false)
    by_cases q : y.1 = j <;> simp [ind, q, abs_le]; constructor <;> linarith
  · rw [← E_sum]; exact E_le _ fun y => (sum_ind y.1 fun _ => 1).le
variable {X} {ε l2 : ℝ}
theorem sum_sq (l0 : 0 ≤ l2) (sq : X.Sq l2) (H : Hides X.gen ε X.dTwo) : X.gen.E (fun x => (X.st x.1).E fun σ => ∑ j, X.Z σ x.2.2 j ^ 2) ≤ l2 + 8 * ε := by
  have b : X.gen.E (fun x => (unif R).E fun r => (X.st x.1).E fun σ => ∑ j, X.Z σ r j ^ 2) ≤ l2 := E_le _ fun x => by
    rw [E_comm]; refine E_le _ fun σ => ?_
    rw [E_sum]; refine (sum_le_sum fun j _ => sq σ (X.φ σ j)).trans ?_
    rw [← mul_sum, ← E_sum]; exact mul_le_of_le_one_right l0 (E_le _ (X.phi_sq σ))
  simp only [Hides, two_p, div_eq_mul_inv, E_mul', E_add, E_const] at H
  linarith [(abs_le.1 H).2]
/-- The late-guess bound, first form -/
theorem late1 (l0 : 0 ≤ l2) (sq : X.Sq l2) (H1 : ∀ c, Hides X.gen ε (X.dOne c)) (H2 : Hides X.gen ε X.dTwo) :
    |(X.bit g true).p - (X.bit g false).p| ≤ 2 * ε + √(l2 + 8 * ε) := by
  have a := X.free (h := fun σ v => (X.name σ v).E fun y => (X.fin y.2 false).p) (fun c m r => by simp [dOne, guess, Law.p]) H1
  let Ω := X.gen.bind fun x => (X.st x.1).map (x, ·)
  have b : |Ω.E fun y => X.Z y.2 y.1.2.2 (g y.1 y.2)| ≤ √(l2 + 8 * ε) := Real.abs_le_sqrt <| (E_sq _ _).trans <|
    (Ω.E_mono (g := fun y => ∑ j, X.Z y.2 y.1.2.2 j ^ 2) fun y => single_le_sum (f := fun j => X.Z y.2 y.1.2.2 j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)).trans
      (by simpa [Ω] using sum_sq l0 sq H2)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add a b)); congr 1
  have := X.play_p; simp only [Law.p] at this
  simp only [bit, dOne, Law.p, E_bind, E_map, Ω, this, E_add, Z, E_sub, law]; simp; ring
/-- second form -/
theorem late2 (l0 : 0 ≤ l2) (sq : X.Sq l2) (H2 : Hides X.gen ε X.dTwo) (H3 : ∀ c, Hides X.gen ε (X.dStar c)) :
    |(X.bit g true).p - (X.bit g false).p| ≤ 2 * ε + √(2 * X.beta g * (l2 + 8 * ε)) := by
  have a := X.free (h := fun σ v => ((X.L' σ).bind (X.name σ)).E fun u => (X.name σ v).E fun y => (X.fin y.2 (y.1 = u.1)).p) (fun c m r => by
      simp only [dStar, play, Law.p, E_bind (X.st m)]; congr 1; funext σ; rw [E_comm (X.law c σ r)]; simp only [guess, E_bind]; rfl) H3
  let Ω := X.gen.bind fun x => (X.st x.1).bind fun σ => (X.guess false σ x.2.2).map fun u => (x, σ, u.1)
  have b0 : 0 ≤ X.beta g := le_E _ fun _ => le_E _ fun _ => le_E _ fun _ => ind_nn _
  have b : |Ω.E fun y => ind (y.2.2 ≠ g y.1 y.2.1) * (X.Z y.2.1 y.1.2.2 (g y.1 y.2.1) - X.Z y.2.1 y.1.2.2 y.2.2)| ≤ √(2 * X.beta g * (l2 + 8 * ε)) := by
    refine Real.abs_le_sqrt ((E_cs _ _ _).trans ?_)
    have e : (Ω.E fun y => ind (y.2.2 ≠ g y.1 y.2.1) ^ 2) = X.beta g := by
      have : ∀ p, ind p ^ 2 = ind p := fun p => by unfold ind; split <;> norm_num
      simp only [this, Ω, E_bind, E_map, beta, Pr]
    rw [e, mul_comm 2, mul_assoc]; refine mul_le_mul_of_nonneg_left ((Ω.E_mono (g := fun y => 2 * ∑ j, X.Z y.2.1 y.1.2.2 j ^ 2) fun y => ?_).trans ?_) b0
    · generalize g y.1 y.2.1 = i; generalize X.Z y.2.1 y.1.2.2 = z
      by_cases q : i = y.2.2
      · rw [q, sub_self]; have : 0 ≤ ∑ j, z j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _; linarith
      · have := sum_le_sum_of_subset_of_nonneg (f := fun j => z j ^ 2) (subset_univ {i, y.2.2}) fun _ _ _ => sq_nonneg _
        rw [sum_pair q] at this; nlinarith [sq_nonneg (z i + z y.2.2)]
    · have := sum_sq l0 sq H2; simp only [Ω, E_bind, E_map, E_const, E_mul]; linarith
  have c : ∀ (i j : J) (z : J → ℝ), ind (i ≠ j) * (z j - z i) = z j - z i := fun i j z => by by_cases q : i = j <;> simp [ind, q]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add a b)); congr 1
  have := X.play_p; simp only [Law.p] at this
  simp only [c]
  simp only [bit, dStar, Law.p, E_bind, E_map, Ω, this, E_add, Z, E_sub, law, E_const]; simp; ring
/-- The late-guess bound -/
theorem late (l0 : 0 ≤ l2) (sq : X.Sq l2) (H1 : ∀ c, Hides X.gen ε (X.dOne c)) (H2 : Hides X.gen ε X.dTwo) (H3 : ∀ c, Hides X.gen ε (X.dStar c)) :
    |(X.bit g true).p - (X.bit g false).p| ≤ 2 * ε + √(min 1 (2 * X.beta g) * (l2 + 8 * ε)) := by
  rcases min_choice 1 (2 * X.beta g) with h | h <;> rw [h]
  · rw [one_mul]; exact late1 g l0 sq H1 H2
  · exact late2 g l0 sq H2 H3
end Late
end MaskShift
#print axioms MaskShift.Late.late
