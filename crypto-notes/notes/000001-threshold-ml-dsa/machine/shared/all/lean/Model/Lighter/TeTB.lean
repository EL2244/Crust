import Model.Lighter.TeDef
/-! The tail of the noise on the lattice of step S. -/
namespace Lighter.TeT
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Sig.Noise (avg_congr avg_le avg_add avg_sub avg_mul_left avg_mul_right avg_const avg_comm avg_eq avg_threshold avgVec_avg avgVec_congr)
theorem getD_le {x : Nat} : ∀ (l : List Nat) (m : Nat), (∀ y ∈ l, y ≤ x) → l.getD m 0 ≤ x
  | [], _, _ => Nat.zero_le _
  | y :: _, 0, h => h y (List.mem_cons_self ..)
  | _ :: l, m + 1, h => getD_le l m fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem above_cons (x : Nat) (l : List Nat) (u : Nat) : above (x :: l) u = (if u < x then 1 else 0) + above l u := by
  unfold above
  by_cases h : u < x
  · rw [List.filter_cons_of_pos (by simpa using h), if_pos h, List.length_cons]; omega
  · rw [List.filter_cons_of_neg (by simpa using h), if_neg h]; omega
theorem lt_above (u : Nat) : ∀ (l : List Nat) (m : Nat), l.Pairwise (· > ·) → (m < above l u ↔ u < l.getD m 0)
  | [], m, _ => by simp [above]
  | x :: l, m, h => by
    have hl := List.pairwise_cons.1 h
    have z := lt_above u l 0 hl.2
    have b := fun k => getD_le (x := x) l k fun y hy => Nat.le_of_lt (hl.1 y hy)
    rw [above_cons]
    cases m with
    | zero =>
      show _ ↔ u < x
      have := b 0
      by_cases c : u < x
      · rw [if_pos c]; omega
      · rw [if_neg c]; omega
    | succ m =>
      show _ ↔ u < l.getD m 0
      have := lt_above u l m hl.2
      have := b m
      have := b 0
      by_cases c : u < x
      · rw [if_pos c]; omega
      · rw [if_neg c]; omega
theorem above_le (l : List Nat) (u : Nat) : above l u ≤ l.length := List.length_filter_le _ _
theorem above_reverse (l : List Nat) (u : Nat) : above l.reverse u = above l u := by
  unfold above; rw [List.filter_reverse, List.length_reverse]
theorem iv_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : (iv p : ℝ) = iv q := by
  unfold iv
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun x => hp (h.2 x)]
theorem avg_lt {N t : Nat} (h : t ≤ N) (hN : 0 < N) : avg N (fun u => (iv (u < t) : ℝ)) * N = t := by
  have := Noise.cast_ne (K := ℝ) hN
  have e := avg_threshold (K := ℝ) h 1 0
  unfold iv; rw [e]; grind
theorem avg_bil {N : Nat} (hN : 0 < N) (α β γ : Nat → ℝ) :
    avg N (fun u => avg N fun w => α u + β u * γ w) = avg N α + avg N β * avg N γ := by
  rw [avg_congr (g := fun u => α u + β u * avg N γ) fun u _ => by rw [avg_add, avg_const hN, avg_mul_left], avg_add, avg_mul_right]

variable (R : Row)
noncomputable def Gr (n : Int) : ℝ := avg 𝐔 fun u => avg 𝐔 fun w =>
  iv (0 < above R.F u ∧ n ≤ 16 * ((above R.F u : Int) - 1) + (15 - (above R.A w : Int)))
def GN (F A : List Nat) (n : Nat) : Nat :=
  F.getD (n / 16) 0 * (𝐔 - A.getD (15 - n % 16) 0) + F.getD (n / 16 + 1) 0 * A.getD (15 - n % 16) 0
variable {R}
theorem tail_eq (h : R.Ok) (e : Int) :
    R.tail e = avgVec 𝐒 3 fun v => Gr R (-((((v 0 + v 1 + v 2 : Nat) : Int) - e) / 8388608)) := by
  unfold Row.tail Row.fineR Gr
  refine Eq.trans (avg_congr fun u _ => ?_) (avgVec_avg _ _ _).symm
  refine Eq.trans (avg_congr fun w _ => avgVec_congr 3 fun v _ => iv_congr ?_) (avgVec_avg _ _ _).symm
  have := above_le R.A w
  rw [h.tables.2.2.1] at this
  unfold Row.level
  by_cases c : above R.F u = 0
  · rw [if_pos c]; exact ⟨fun x => absurd x Bool.false_ne_true, fun x => absurd x.1 (by omega)⟩
  · rw [if_neg c]
    refine Iff.trans (b := e ≤ ((𝐠 * (above R.F u - 1) + (𝐒 * (15 - above R.A w) + (v 0 + v 1 + v 2)) : Nat) : Int)) decide_eq_true_iff ?_
    omega
theorem F_le (h : R.Ok) (m : Nat) : R.F.getD m 0 ≤ 𝐔 :=
  getD_le _ _ fun y hy => Nat.le_of_lt (h.tables.2.2.2.2.2 y (List.mem_append_left _ hy)).2
theorem A_le (h : R.Ok) (m : Nat) : R.A.reverse.getD m 0 ≤ 𝐔 :=
  getD_le _ _ fun y hy => Nat.le_of_lt (h.tables.2.2.2.2.2 y (List.mem_append_right _ (List.mem_reverse.1 hy))).2
theorem Gr_neg (h : R.Ok) {n : Int} (hn : n ≤ 0) : Gr R n * ((𝐔 : Nat) : ℝ) = (R.F.getD 0 0 : Nat) := by
  rw [← avg_lt (F_le h 0) (by decide)]
  refine congrArg (· * _) (avg_congr fun u _ => (avg_congr fun w _ => iv_congr ?_).trans (avg_const (by decide) _))
  have := above_le R.A w
  rw [h.tables.2.2.1] at this
  rw [← lt_above u _ 0 h.tables.1]; omega
theorem iv_split {p a b c : Prop} [Decidable p] [Decidable a] [Decidable b] [Decidable c] (hb : b → a) (h : p ↔ b ∨ (a ∧ ¬ c)) :
    (iv p : ℝ) = iv a + (iv b - iv a) * iv c := by
  unfold iv
  by_cases y : b
  · rw [if_pos (h.2 (.inl y)), if_pos (hb y), if_pos y]; grind
  · by_cases x : a
    · by_cases z : c
      · rw [if_neg (fun w => (h.1 w).elim y fun w => w.2 z), if_pos x, if_neg y, if_pos z]; grind
      · rw [if_pos (h.2 (.inr ⟨x, z⟩)), if_pos x, if_neg y, if_neg z]; grind
    · rw [if_neg (fun w => (h.1 w).elim y fun w => x w.1), if_neg x, if_neg y]; grind
theorem Gr_nat (h : R.Ok) (n : Nat) : Gr R n * (((𝐔 : Nat) : ℝ) * ((𝐔 : Nat) : ℝ)) = (GN R.F R.A.reverse n : Nat) := by
  have hA : R.A.reverse.Pairwise (· > ·) := List.pairwise_reverse.2 h.tables.2.1
  have e : Gr R n = avg 𝐔 fun u => avg 𝐔 fun w => (iv (u < R.F.getD (n / 16) 0) : ℝ) +
      (iv (u < R.F.getD (n / 16 + 1) 0) - iv (u < R.F.getD (n / 16) 0)) * iv (w < R.A.reverse.getD (15 - n % 16) 0) :=
    avg_congr fun u _ => avg_congr fun w _ => by
      have := above_le R.A w
      rw [h.tables.2.2.1] at this
      have a := lt_above u _ (n / 16) h.tables.1
      have b := lt_above u _ (n / 16 + 1) h.tables.1
      have c := lt_above w _ (15 - n % 16) hA
      rw [above_reverse] at c
      exact iv_split (by omega) (by omega)
  have a := avg_lt (F_le h (n / 16)) (by decide)
  have b := avg_lt (F_le h (n / 16 + 1)) (by decide)
  have c := avg_lt (A_le h (15 - n % 16)) (by decide)
  unfold GN
  rw [e, avg_bil (by decide), avg_sub, Noise.cast_add, Noise.cast_mul, Noise.cast_mul, Noise.cast_sub (A_le h _), ← a, ← b, ← c]
  generalize avg 𝐔 (fun u => (iv (u < R.F.getD (n / 16) 0) : ℝ)) = x
  generalize avg 𝐔 (fun u => (iv (u < R.F.getD (n / 16 + 1) 0) : ℝ)) = y
  generalize avg 𝐔 (fun u => (iv (u < R.A.reverse.getD (15 - n % 16) 0) : ℝ)) = z
  generalize ((𝐔 : Nat) : ℝ) = U
  grind
end Lighter.TeT
