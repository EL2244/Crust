import Adaptive.Tables.Proof.WeakGap
import Adaptive.Tables.Proof.WeakBlind
/-! # Theorem K1 from bounds on the reductions' chances with uniform keys -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function Box
open Textbook (pr pr_nonneg)
variable {K G α : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool}
  {q d h : ℕ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (hE : Tabled E a)
include hA hE
theorem finds_le_adv {pt} (hpt : pt ∈ [symbols, State.entry]) (cl : Bool) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    wfound pt E A w + (if cl then wcalls pt E A w else 0) + M.clashes ≤
      ∑ e, wadvantage pt E A e cl w + ∑ e, waccepts pt E A e cl w false := by
  refine (wfinds_of Weak.ends K G α RG M E A a q d h hA hE pt hpt cl w h0 h1).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [wtie K G α RG M E A a q d h hA hE, sub_add_cancel]
theorem walk_le {pt} (hpt : pt ∈ [symbols, State.entry]) {s : ℝ} (hs : 0 < s) {J : ℕ} {B κ W : ℝ} (hB : Walks pt E A s J B)
    (hL : Passes s J fun y => ∑ e, waccepts pt E A e false (Real.tanh y) false ≤ κ + 4 * Real.exp (2 * y) * W) :
    Passes s J fun y => wfound pt E A (Real.tanh y) ≤ B + κ + 4 * Real.exp (2 * y) * W := by
  have one (y : ℝ) (hy : 0 ≤ y) (h1 : ∑ e, wadvantage pt E A e false (Real.tanh y) ≤ B)
      (h2 : ∑ e, waccepts pt E A e false (Real.tanh y) false ≤ κ + 4 * Real.exp (2 * y) * W) :
      wfound pt E A (Real.tanh y) ≤ B + κ + 4 * Real.exp (2 * y) * W := by
    have := finds_le_adv hA hE hpt false (Weak.tanh_nonneg' hy) (Weak.tanh_lt_one' _).le
    have c0 : 0 ≤ M.clashes := pr_nonneg _ _
    rw [if_neg Bool.false_ne_true] at this
    linarith
  exact ⟨fun j hj => one _ (by positivity) (hB.1 j hj) (hL.1 j hj), one _ (by positivity) hB.2 hL.2⟩
theorem calls_le {pt} (hpt : pt ∈ [symbols, State.entry]) {B κ Λ : ℝ} (hB : AtCalls pt E A B)
    (hC : ∑ e, waccepts pt E A e true 1 false ≤ κ + Λ) : wcalls pt E A 1 + M.clashes ≤ B + κ + Λ := by
  have := finds_le_adv hA hE hpt true zero_le_one le_rfl
  have f0 : 0 ≤ wfound pt E A 1 := pr_nonneg _ _
  rw [if_pos rfl] at this
  unfold AtCalls at hB
  linarith
/-- One side, from bounds on the sums of the chances with uniform keys. -/
theorem blind_one {s : ℝ} (hs : 0 < s) {J : ℕ} {B κ W Λ : ℝ} (hW : 0 ≤ W) (hB : Walks symbols E A s J B) (hB' : AtCalls symbols E A B)
    (hL : Passes s J fun y => ∑ e, waccepts symbols E A e false (Real.tanh y) false ≤ κ + 4 * Real.exp (2 * y) * W)
    (hC : ∑ e, waccepts symbols E A e true 1 false ≤ κ + Λ) (P : α → Prop) :
    Box.chance State.point E A P ≤ (√(Weak.event (game State.entry α) E () A hiddenCall (fun _ _ => False) 0 P) +
      reach s J d (B + κ) W) ^ 2 + (B + κ + Λ) + Fintype.card M.E * M.fails + M.twins :=
  core_one hA hE hs hW (walk_le hA hE (by simp) hs hB hL) (calls_le hA hE (by simp) hB' hC) P
/-- Both sides, from bounds on the sums of the chances with uniform keys. -/
theorem blind_both {s : ℝ} (hs : 0 < s) {J : ℕ} {B κ W Λ : ℝ} (hW : 0 ≤ W) (hB : Walks symbols E A s J B)
    (hB' : Walks State.entry E A s J B) (hB'' : AtCalls State.entry E A B)
    (hL : Passes s J fun y => ∑ e, waccepts symbols E A e false (Real.tanh y) false ≤ κ + 4 * Real.exp (2 * y) * W)
    (hL' : Passes s J fun y => ∑ e, waccepts State.entry E A e false (Real.tanh y) false ≤ κ + 4 * Real.exp (2 * y) * W)
    (hC : ∑ e, waccepts State.entry E A e true 1 false ≤ κ + Λ) (P : α → Prop) :
    let x := reach s J d (B + κ) W; let ε := B + κ + Λ + Fintype.card M.E * M.fails + M.twins
    let p := Box.chance State.point E A P; let p' := Box.chance State.entry E A P
    √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε :=
  core_both hA hE hs hW (walk_le hA hE (by simp) hs hB hL) (walk_le hA hE (by simp) hs hB' hL') (calls_le hA hE (by simp) hB'' hC) P
omit hA hE [Fintype K] [Nonempty K] in
theorem sum_le_card {f : M.E → ℝ} {c : ℝ} (hf : ∀ e, f e ≤ c) : ∑ e, f e ≤ Fintype.card M.E * c :=
  (Finset.sum_le_sum fun e _ => hf e).trans (by simp)
theorem walk_plain {pt} (hpt : pt ∈ [symbols, State.entry]) {s : ℝ} (hs : 0 < s) (J : ℕ) :
    Passes s J fun y => ∑ e, waccepts pt E A e false (Real.tanh y) false ≤
      Fintype.card M.E * (Fintype.card M.E - 1) / Fintype.card K + 4 * Real.exp (2 * y) * (Fintype.card M.E * q * (M.ν / Fintype.card K)) := by
  have one (y : ℝ) (hy : 0 ≤ y) := (sum_le_card fun e => (wblind K G α RG M E A a q d h hA hE e).1 pt hpt y hy)
  exact ⟨fun j _ => (one _ (by positivity)).trans (le_of_eq (by ring)), (one _ (by positivity)).trans (le_of_eq (by ring))⟩
omit hA hE

theorem wone : WOne := by
  intro K G α RG _ _ M E A a q d h hA hE s J B P hs hB hB' n μ B' p₀
  have := blind_one hA hE hs (κ := n * (n - 1) / Fintype.card K) (W := n * q * μ) (Λ := n * (√(h * μ) + 2 * √(d * q * μ)) ^ 2)
    (by positivity) hB hB' (walk_plain hA hE (by simp) hs J)
    ((sum_le_card fun e => (wblind K G α RG M E A a q d h hA hE e).2.1).trans (le_of_eq (by ring))) P
  exact this.trans (le_of_eq (by simp only [B', p₀, n]; ring))
theorem wboth : WBoth := by
  intro K G α RG _ _ M E A a q d h hA hE s J B P hs hB hB' hB'' n μ B'
  exact blind_both hA hE hs (κ := n * (n - 1) / Fintype.card K) (W := n * q * μ) (Λ := n * h * μ)
    (by positivity) hB hB' hB'' (walk_plain hA hE (by simp) hs J) (walk_plain hA hE (by simp) hs J)
    ((sum_le_card fun e => (wblind K G α RG M E A a q d h hA hE e).2.2).trans (le_of_eq (by ring))) P
end Adaptive.Tables
