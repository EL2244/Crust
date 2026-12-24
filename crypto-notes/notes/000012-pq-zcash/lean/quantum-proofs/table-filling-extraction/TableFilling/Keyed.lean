import TableFilling.Chain
/-! Theorems 1 and 2 over a setup value with any finite law. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A K : Type} [Fintype A] [Fintype K]

/-- The experiment: a setup value κ of law w fixes the oracle proof, the hashes and the prover's steps; the registers
that hold the proof and the prover's advice ψ do not depend on it. -/
structure Exp (F : Fmt) (A K : Type) [Fintype A] [Fintype K] (e : Fin F.r → ℝ) where
  w : K → ℝ
  w0 : ∀ κ, 0 ≤ w κ
  w1 : ∑ κ, w κ = 1
  V : K → Iop F
  hV : ∀ κ, (V κ).Hyp e
  u : K → Run F A
  out : A → F.Prf
  ψ : Reg A ℂ
  unit : ‖ψ‖ = 1

namespace Exp
variable {e : Fin F.r → ℝ} (X : Exp F A K e) (P : Par)
/-- The expected number of queries. -/
def queries : ℝ := ∑ κ, X.w κ * (X.u κ).queries P.T0 (start F X.ψ)
/-- The probability of acceptance. -/
def accept : ℝ := ∑ κ, X.w κ * ‖(X.u κ).begin X.out P (X.V κ) (start F X.ψ)‖ ^ 2
/-- The probability that the extractor outputs a witness, and that it outputs a collision of h. -/
def witness : ℝ := ∑ κ, X.w κ * ((X.u κ).extractor X.out P (X.hV κ)).pr ((X.u κ).witness (X.V κ)) (start F X.ψ)
def collision : ℝ := ∑ κ, X.w κ * ((X.u κ).extractor X.out P (X.hV κ)).pr ((X.u κ).coll (X.V κ)) (start F X.ψ)
/-- The signed differences of the games. -/
def tree (j i l : ℕ) : ℝ := ∑ κ, X.w κ * Game.diff ((X.u κ).treeGame X.out P (X.hV κ) j i l) (start F X.ψ)
def digest (j : Fin F.r) : ℝ := ∑ κ, X.w κ * Game.diff ((X.u κ).digestGame X.out P (X.V κ) j) (start F X.ψ)

theorem q0 : 0 ≤ X.queries P := sum_nonneg fun κ _ => mul_nonneg (X.w0 κ) (sum_nonneg fun _ _ => sq_nonneg _)
theorem pr0 {E G α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (p : Prog E G α) (Q : α → Prop) (x : E) : 0 ≤ p.pr Q x := sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity
theorem coll0 : 0 ≤ X.collision P := sum_nonneg fun κ _ => mul_nonneg (X.w0 κ) (pr0 _ _ _)
include X in
theorem ne : Nonempty A := by
  by_contra c
  have := X.unit
  rw [show X.ψ = 0 from by ext a; exact (c ⟨a⟩).elim, norm_zero] at this
  exact zero_ne_one this
variable {P} (hF : F.Hyp) (hP : P.Ok F) (hq : X.queries P ≤ P.q)
include hP hq in
theorem κ0 : 0 ≤ P.κ F := by
  have := (X.q0 P).trans hq
  unfold Par.κ RealClock.k0 RealClock.QQ Fmt.ϖ; positivity
include hF hP hq
theorem signed {b : ℝ} (b0 : 0 < b) (hb : b ≤ X.accept P) :
    X.accept P * (1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2)) - ∑ j ∈ range F.r, P.ζ j
        - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j)
      - (1 + P.χ) * ∑ j, X.digest P j - 0.461 * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, X.tree P j i l
      - X.collision P ≤ X.witness P := by
  have q0 := (X.q0 P).trans hq
  have χ0 := hP.χ
  have e0 : 0 ≤ (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) := by
    have := X.κ0 hP hq; have := (slope_le hP.A hP.L).1; positivity
  have a := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left
    ((X.u κ).chain hF X.out (X.hV κ) hP q0 X.ne.some e0 (start F X.ψ)) (X.w0 κ)
  have c := mul_le_mul_of_nonneg_left (energy_start hF X.out hP X.w X.w0 X.w1 X.u X.V X.ψ X.unit hq b0 hb)
    (show 0 ≤ 1 + P.χ by linarith)
  have d : ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, X.tree P j i l = ∑ κ, X.w κ * ∑ j ∈ range F.r,
      ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, Game.diff ((X.u κ).treeGame X.out P (X.hV κ) j i l) (start F X.ψ) := by
    simp only [tree, mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [mul_sub (X.w _), sum_sub_distrib, mul_left_comm (X.w _), ← mul_sum] at a
  rw [d]
  simp only [accept, witness, collision, digest]
  linarith
theorem scaled {b m s Cd Cr : ℝ} {Cl : ℕ → ℕ → ℝ} (b0 : 0 < b) (hb : b ≤ X.accept P) (s0 : 0 < s) (hs : s ≤ m * X.accept P)
    (d0 : 0 ≤ Cd) (l0 : ∀ j i, 0 ≤ Cl j i) (hd : ∀ j, m * X.digest P j ≤ Cd)
    (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, m * X.tree P j i l ≤ Cl j i) (hc : m * X.collision P ≤ Cr) :
    1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / s) - ∑ j ∈ range F.r, P.ζ j
      - 0.461 * F.k / s * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / s ≤ m * X.witness P / (m * X.accept P) := by
  have m0 : 0 ≤ m := by
    by_contra c; push Not at c; nlinarith [b0.trans_le hb]
  have g := mul_le_mul_of_nonneg_left (X.signed hF hP hq b0 hb) m0
  have χ0 := hP.χ
  have a : m * ∑ j, X.digest P j ≤ F.r * Cd := by
    rw [mul_sum]; exact (sum_le_sum fun j _ => hd j).trans_eq (by simp)
  have c : m * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), ∑ l ∈ range F.k, X.tree P j i l
      ≤ F.k * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i := by
    simp only [mul_sum]
    exact sum_le_sum fun j hj => sum_le_sum fun i hi =>
      (sum_le_sum fun l h => hl j (mem_range.1 hj) i (mem_range.1 hi) l (mem_range.1 h)).trans_eq (by simp)
  have S0 : 0 ≤ ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => l0 _ _
  have r0 := (mul_nonneg m0 (X.coll0 P)).trans hc
  generalize ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i = S at *
  have k : (1 + P.χ) * (F.r * Cd) + 0.461 * (F.k * S) + Cr
      ≤ ((1 + P.χ) * (F.r * Cd) + 0.461 * (F.k * S) + Cr) / s * (m * X.accept P) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ s0]; gcongr
  rw [le_div_iff₀ (s0.trans_le hs)]
  have := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + P.χ by linarith)
  refine le_trans (le_of_eq ?_) (le_trans (sub_le_sub_left k (m * X.accept P * (1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2
    + tailc P.A * P.Φ F b / (4 * P.L ^ 2)) - ∑ j ∈ range F.r, P.ζ j
        - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j))) (by linarith))
  ring
theorem free {b Cd Cr : ℝ} {Cl : ℕ → ℕ → ℝ} (b0 : 0 < b) (hb : b ≤ X.accept P) (d0 : 0 ≤ Cd) (l0 : ∀ j i, 0 ≤ Cl j i)
    (hd : ∀ j, X.digest P j ≤ Cd) (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, X.tree P j i l ≤ Cl j i) (hc : X.collision P ≤ Cr) :
    1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / b) - ∑ j ∈ range F.r, P.ζ j
      - 0.461 * F.k / b * ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl j i
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / b ≤ X.witness P / X.accept P := by
  simpa only [one_mul] using X.scaled hF hP hq (m := 1) b0 hb b0 (by rwa [one_mul]) d0 l0 (by simpa using hd)
    (by simpa using hl) (by rwa [one_mul])
omit hF hP hq in
theorem no_witness (h : ∀ κ τ, (X.V κ).extra τ → ∀ z, ¬ (X.V κ).rel τ.1.1 z) : X.witness P = 0 :=
  sum_eq_zero fun κ _ => by
    rw [Prog.pr, show (fun a x => _) = fun _ _ => (0 : ℝ) from
      funext₂ fun a x => if_neg fun c => h κ _ c.1.2.2.2.2 _ c.2.2.2, Prog.ex_zero, mul_zero]
end Exp

end TableFilling
