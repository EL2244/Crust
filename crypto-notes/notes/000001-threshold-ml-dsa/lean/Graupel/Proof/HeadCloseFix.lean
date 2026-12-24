import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Graupel.Proof.Head.Fix
open Finset Real

def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
def mul (a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) 128
noncomputable def hor (cs : List ℕ) (t : ℕ) : ℕ := List.rec 0 (fun c _ a => Nat.add c (mul t a)) cs
def dist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
noncomputable def gap (P N : List ℕ) (n g t : ℕ) : ℕ := dist (Nat.add n (mul g (hor N t))) (mul g (hor P t))
abbrev Next := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def step4 (w : ℕ) (k : Next) (s a g r t : ℕ) : ℕ := force (mul s w) fun s' => k g r t s' a
def step3 (w : ℕ) (k : Next) (t s a g r : ℕ) : ℕ := force (mul t s) (step4 w k s a g r)
def step2 (q w : ℕ) (k : Next) (r t s a g : ℕ) : ℕ := force (mul r q) (step3 w k t s a g)
def step1 (q w : ℕ) (k : Next) (g r t s a : ℕ) : ℕ := force (mul g r) (step2 q w k r t s a)
noncomputable def step0 (P N : List ℕ) (q w : ℕ) (k : Next) (g r t s a n : ℕ) : ℕ :=
  force (Nat.add a (gap P N n g t)) (step1 q w k g r t s)
noncomputable def loop (P N : List ℕ) (q w : ℕ) (l : List ℕ) : Next :=
  List.rec (fun _ _ _ _ a => a) (fun n _ k g r t s a => force n (step0 P N q w k g r t s a)) l
theorem loop_cons (P N : List ℕ) (q w n : ℕ) (l : List ℕ) (g r t s a : ℕ) : loop P N q w (n :: l) g r t s a =
    loop P N q w l (mul g r) (mul r q) (mul t s) (mul s w) (a + gap P N n g t) := by
  show force n (step0 P N q w (loop P N q w l) g r t s a) = _
  simp only [force_eq, step0, step1, step2, step3, step4]; rfl

def Fits (a : ℕ) (e X : ℝ) : Prop := (a : ℝ) ≤ X * 2 ^ 128 ∧ X * 2 ^ 128 ≤ a + e
theorem Fits.mono {a : ℕ} {e e' X : ℝ} (h : Fits a e X) (k : e ≤ e') : Fits a e' X := ⟨h.1, by linarith [h.2]⟩
theorem Fits.mul {a b : ℕ} {e f X Y : ℝ} (h : Fits a e X) (k : Fits b f Y) (x1 : X ≤ 1) (y1 : Y ≤ 1) :
    Fits (Fix.mul a b) (e + f + 1) (X * Y) := by
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have b0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have e0 : 0 ≤ e := by linarith [h.1, h.2]
  have f0 : 0 ≤ f := by linarith [k.1, k.2]
  have x0 : 0 ≤ X := by nlinarith [h.1]
  have m : Fix.mul a b = a * b / 2 ^ 128 := Nat.shiftRight_eq_div_pow ..
  have lo : ((a * b / 2 ^ 128 : ℕ) : ℝ) * 2 ^ 128 ≤ a * b := by exact_mod_cast Nat.div_mul_le_self _ _
  have hi : (a * b : ℝ) ≤ (((a * b / 2 ^ 128 : ℕ) : ℝ) + 1) * 2 ^ 128 := by
    exact_mod_cast (Nat.lt_div_mul_add (a := a * b) (b := 2 ^ 128) (by norm_num)).le.trans_eq (by ring)
  rw [m]
  unfold Fits at *
  generalize ((a * b / 2 ^ 128 : ℕ) : ℝ) = c at *
  have P0 : (0 : ℝ) < 2 ^ 128 := by positivity
  generalize (2 : ℝ) ^ 128 = P at *
  constructor
  · exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul h.1 k.1 b0 (a0.trans h.1)]) P0
  · refine le_of_mul_le_mul_right ?_ P0
    have b1 : (b : ℝ) ≤ P := by nlinarith [k.1]
    have s1 : X * P * (Y * P) ≤ X * P * (b + f) := mul_le_mul_of_nonneg_left k.2 (by positivity)
    have s2 : X * P * b ≤ (a + e) * b := mul_le_mul_of_nonneg_right h.2 b0
    have s3 : X * P * f ≤ P * f := by nlinarith [mul_nonneg P0.le f0]
    nlinarith [mul_le_mul_of_nonneg_left b1 e0]

noncomputable def value (cs : List ℕ) (x : ℝ) : ℝ := cs.foldr (fun c a => c / 2 ^ 128 + x * a) 0
theorem hor_fits (cs : List ℕ) {t : ℕ} {e x : ℝ} (h : Fits t e x) (x1 : x ≤ 1) (s : cs.sum ≤ 2 ^ 128) :
    Fits (hor cs t) (cs.length * (e + 1)) (value cs x) ∧ value cs x * 2 ^ 128 ≤ cs.sum := by
  induction cs with
  | nil => simp [Fits, hor, value]
  | cons c cs ih =>
    rw [List.sum_cons] at s
    obtain ⟨i, j⟩ := ih (by omega)
    have s' : (cs.sum : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : cs.sum ≤ 2 ^ 128)
    have m := h.mul i x1 (by linarith)
    have v0 : 0 ≤ value cs x * 2 ^ 128 := (Nat.cast_nonneg _).trans i.1
    have e1 : value (c :: cs) x * 2 ^ 128 = c + x * value cs x * 2 ^ 128 := by
      show (c / 2 ^ 128 + x * value cs x) * 2 ^ 128 = _; field_simp
    have e2 : ((hor (c :: cs) t : ℕ) : ℝ) = c + (mul t (hor cs t) : ℕ) := Nat.cast_add ..
    refine ⟨⟨by rw [e1, e2]; linarith [m.1], by rw [e1, e2, List.length_cons]; push_cast; linarith [m.2]⟩, ?_⟩
    rw [e1, List.sum_cons]; push_cast at j ⊢; nlinarith
theorem dist_cast (a b : ℕ) : (dist a b : ℝ) = |(a : ℝ) - b| := by
  show ((a - b + (b - a) : ℕ) : ℝ) = _
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]

variable {P N : List ℕ} {q w : ℕ} {α β : ℝ}
theorem loop_spec (a0 : 0 ≤ α) (b0 : 0 ≤ β) (hq : Fits q 3 (exp (-(2 * α)))) (hw : Fits w 3 (exp (-(2 * β))))
    (p1 : P.sum ≤ 2 ^ 128) (n1 : N.sum ≤ 2 ^ 128) (pl : P.length ≤ 11) (nl : N.length ≤ 11) (X : ℕ → ℝ) (d : ℕ → ℕ)
    (hd : ∀ i, Fits (d i) 1 (X i)) (m : ℕ) : ∀ (x g r t s a : ℕ), x + m ≤ 2 ^ 14 →
    Fits g (5 * (x + 1) ^ 2) (exp (-(α * x ^ 2))) → Fits r (5 * (x + 1)) (exp (-(α * (2 * x + 1)))) →
    Fits t (5 * (x + 1) ^ 2) (exp (-(β * x ^ 2))) → Fits s (5 * (x + 1)) (exp (-(β * (2 * x + 1)))) →
    a + (∑ i ∈ Ico x (x + m), |X i - exp (-(α * i ^ 2)) * (value P (exp (-(β * i ^ 2))) - value N (exp (-(β * i ^ 2))))|) * 2 ^ 128
      ≤ loop P N q w ((List.range' x m).map d) g r t s a + m * 2 ^ 36 := by
  have one {y : ℝ} (h : 0 ≤ y) : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have next {γ : ℝ} {x g r q : ℕ} (c0 : 0 ≤ γ) (hq : Fits q 3 (exp (-(2 * γ))))
      (hg : Fits g (5 * (x + 1) ^ 2) (exp (-(γ * x ^ 2)))) (hr : Fits r (5 * (x + 1)) (exp (-(γ * (2 * x + 1))))) :
      Fits (mul g r) (5 * ((x + 1 : ℕ) + 1) ^ 2) (exp (-(γ * (x + 1 : ℕ) ^ 2))) ∧
      Fits (mul r q) (5 * ((x + 1 : ℕ) + 1)) (exp (-(γ * (2 * (x + 1 : ℕ) + 1)))) := by
    have h1 := hg.mul hr (one (by positivity)) (one (by positivity))
    have h2 := hr.mul hq (one (by positivity)) (one (by positivity))
    rw [← exp_add] at h1 h2
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    push_cast
    exact ⟨by convert h1.mono (e' := 5 * (x + 1 + 1) ^ 2) (by nlinarith) using 2; ring,
      by convert h2.mono (e' := 5 * (x + 1 + 1)) (by linarith) using 2; ring⟩
  induction m with
  | zero => intro x g r t s a _ _ _ _ _; simp [loop]
  | succ m ih =>
    intro x g r t s a hx hg hr ht hs
    obtain ⟨g1, r1⟩ := next a0 hq hg hr
    obtain ⟨t1, s1⟩ := next b0 hw ht hs
    have h := ih (x + 1) _ _ _ _ (a + gap P N (d x) g t) (by omega) g1 r1 t1 s1
    rw [List.range'_succ, List.map_cons, loop_cons, sum_eq_sum_Ico_succ_bot (by omega), add_mul,
      show x + (m + 1) = x + 1 + m by omega]
    obtain ⟨u, u'⟩ := hor_fits P ht (one (by positivity)) p1
    obtain ⟨v, v'⟩ := hor_fits N ht (one (by positivity)) n1
    have p2 : (P.sum : ℝ) ≤ 2 ^ 128 := by exact_mod_cast p1
    have n2 : (N.sum : ℝ) ≤ 2 ^ 128 := by exact_mod_cast n1
    have U := hg.mul u (one (by positivity)) (by linarith)
    have V := hg.mul v (one (by positivity)) (by linarith)
    have x1 : (x : ℝ) + 1 ≤ 2 ^ 14 := by exact_mod_cast (by omega : x + 1 ≤ 2 ^ 14)
    have x2 : ((x : ℝ) + 1) ^ 2 ≤ 2 ^ 28 := by nlinarith [x.cast_nonneg (α := ℝ)]
    have l1 : (P.length : ℝ) * (5 * (x + 1) ^ 2 + 1) ≤ 11 * (5 * 2 ^ 28 + 1) :=
      mul_le_mul (by exact_mod_cast pl) (by linarith) (by positivity) (by norm_num)
    have l2 : (N.length : ℝ) * (5 * (x + 1) ^ 2 + 1) ≤ 11 * (5 * 2 ^ 28 + 1) :=
      mul_le_mul (by exact_mod_cast nl) (by linarith) (by positivity) (by norm_num)
    have e : (gap P N (d x) g t : ℝ) = |(d x : ℝ) + mul g (hor N t) - mul g (hor P t)| := by
      rw [gap, dist_cast]; congr 2; exact Nat.cast_add ..
    have D := hd x
    have c1 := le_abs_self ((d x : ℝ) + mul g (hor N t) - mul g (hor P t))
    have c2 := neg_abs_le ((d x : ℝ) + mul g (hor N t) - mul g (hor P t))
    have k : |X x - exp (-(α * x ^ 2)) * (value P (exp (-(β * x ^ 2))) - value N (exp (-(β * x ^ 2))))| * 2 ^ 128 ≤
        gap P N (d x) g t + 2 ^ 36 := by
      rw [e, ← abs_of_pos (show (0 : ℝ) < 2 ^ 128 by positivity), ← abs_mul, abs_le]
      constructor <;> linarith [U.1, U.2, V.1, V.2, D.1, D.2]
    push_cast at h ⊢
    linarith
end Graupel.Proof.Head.Fix
