import Moulin.Proof.Lines.Rows.Num
import Block.Signer.Proof.Chain.One
import Block.Signer.Proof.Chain.Move
/-! # The chain joined, in figures -/
open Common Common.Hop Moulin.Proof Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.OneKey
set_option linter.unusedSectionVars false
noncomputable section
namespace BlockSigner.Chain
open Classical Finset Function Shared.Games Moulin.Proof.Lines.Box Real
open scoped ENNReal
set_option exponentiation.threshold 6000
variable [Kit] [Steer]

theorem unguard (C : Caps) (B : Lines.Chain.Inner) :
    (core C .first true).chance B ≤ (plain C fun A => keyLaw.map (Common.image A)).chance B := by
  refine on_le _ (fun _ σ s => σ.2 = s) (fun g F F' u => ?_) (fun g x σ s F F' e u => ?_) (fun g a σ s e => ?_) B
  · simp only [Shared.Gauss.Core.fixed_sample, fixed_pure, PMF.bind_map, comp_def, avg_bind, avg_pure]
    exact avg_le_avg fun A _ => avg_le_avg fun s _ => u _ _ _ rfl
  · subst e; rw [fixed_map, avg_map]; exact avg_le_avg fun r _ => u _ _ _ rfl
  · subst e; rw [fixed_map, map_true, ← avg_true]
    have one (b d : Bool) : indB (b && d) ≤ indB b := by cases b <;> cases d <;> simp [indB]
    exact avg_le_avg fun b _ => one ..
def coreOf (C : Caps) (L : Constants) (v : Gains) (n : ℕ) (Y : ℝ) : ℝ :=
  let Y7 := (√(swapped ^ C.opens * Y + v.freshE 1 n C.opens ePoint) + v.freshX 1 n C.opens ePoint) ^ 2
  let N : ℕ := L.charged C.blocks C.opens
  eMatrix + dithered ^ (Kit.m * C.blocks) * ((L.s0 ^ N * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * Y7 ^ (((L.a : ℝ) - 1) / L.a) + N * L.eps)
theorem core_le (h4 : Guards) (h5 : Dithers) (h6 : Tilts) (h7 : Sets) (h8 : Swaps) {C L} (hR : Rejects L) (hP : Placed C) (hT : Tested C L)
    (hF : Fits) (hM : Matrices) (hC : Cells) (B : Lines.Chain.Inner) (v : Gains) (hv : v.Bounds Ask.isOra B) {Y : ℝ}
    (hY : (plain C fun A => keyLaw.map (Common.image A)).chance B ≤ Y) :
    (core C .real false).chance B ≤ coreOf C L v (34 * C.opens + 6) Y := by
  have s0 : 0 ≤ L.s0 := zero_le_one.trans hR.1
  have s1 : 0 ≤ L.σ := zero_le_one.trans hR.2.1
  have ha : (0 : ℝ) ≤ ((L.a : ℝ) - 1) / L.a :=
    div_nonneg (by linarith [show (2 : ℝ) ≤ L.a by exact_mod_cast hR.2.2.2.1]) (Nat.cast_nonneg _)
  have a := near_le (chance_nonneg _ _) (h7 hC C B v hv)
    ((h8 hF C B).trans (mul_le_mul_of_nonneg_left ((unguard C B).trans hY) (pow_nonneg swapped_nonneg _)))
  have b := (h6 hF C L B hR hP hT).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) a ha) (by positivity)) le_rfl)
  have c := (h5 hF C B).trans (mul_le_mul_of_nonneg_left b (pow_nonneg dithered_nonneg _))
  exact (h4 hM C B).trans (by rw [add_comm]; exact add_le_add le_rfl c)
theorem core_figure {C : Caps} {L : Constants} (hR : Rejects L) (hb : Kit.m * C.blocks ≤ 2 ^ 69) (ho : C.opens ≤ 2 ^ 60)
    {v : Gains} {n : ℕ} (hv : Small v n C.opens) {Y t e : ℝ} (m0 : 0 ≤ Y)
    (ht : (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) ≤ t)
    (he : L.charged C.blocks C.opens * L.eps ≤ e) :
    coreOf C L v n Y ≤ 1 / 2 ^ 198 + 1.00001 * (t * (1.00001 * (Y + 1 / 2 ^ 4050)) ^ (((L.a : ℝ) - 1) / L.a) + e) := by
  obtain ⟨s1, σ1, e0, a2, -, -⟩ := hR
  obtain ⟨e0', e1, x0, x1⟩ := hv
  have s0 := mul_nonneg (pow_nonneg swapped_nonneg C.opens) m0
  have y := (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) x0) (add_le_add (sqrt_le_sqrt (add_le_add le_rfl e1)) x1) 2).trans
    (root_le s0 (by positivity) le_rfl)
  have y' : (1 + 1 / 2 ^ 20) * (swapped ^ C.opens * Y) + 2 ^ 21 * (1 / 2 ^ 4100) ≤ 1.00001 * (Y + 1 / 2 ^ 4050) := by
    have := mul_le_mul_of_nonneg_right (swapped_le (ho.trans (by norm_num))) m0
    have t : 2 ^ 21 * (1 / 2 ^ 4100) ≤ (1.00001 * (1 / 2 ^ 4050) : ℝ) := by norm_num
    generalize (1 / 2 ^ 4100 : ℝ) = u' at *; generalize (1 / 2 ^ 4050 : ℝ) = u'' at *
    nlinarith
  have a0 : (2 : ℝ) ≤ L.a := by exact_mod_cast a2
  have ha : (0 : ℝ) ≤ ((L.a : ℝ) - 1) / L.a := div_nonneg (by linarith) (by linarith)
  have z := rpow_le_rpow (sq_nonneg _) (y.trans y') ha
  have T0 : 0 ≤ (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) := by
    have : 0 ≤ L.s0 := by linarith
    have : 0 ≤ L.σ := by linarith
    positivity
  have s := mul_le_mul (dithered_le hb) (add_le_add (mul_le_mul ht z (rpow_nonneg (sq_nonneg _) _) (T0.trans ht)) he)
    (add_nonneg (mul_nonneg T0 (rpow_nonneg (sq_nonneg _) _)) (mul_nonneg (Nat.cast_nonneg _) e0)) (by norm_num)
  have a : eMatrix ≤ 1 / 2 ^ 198 := by norm_num [eMatrix]
  exact add_le_add a s
theorem whole_of (h1 : Tests) (h2 : Moves) (h3 : Plants) (h4 : Guards) (h5 : Dithers) (h6 : Tilts) (h7 : Sets) (h8 : Swaps) : Whole := by
  intro C L hR hP hT hF hM hC a a1 a2 hb ho B v M hv hs small Y t e hY ht he
  have T := tools
  obtain ⟨-, ⟨ans', r2⟩, core0, -, -⟩ := profiles C
  have p2 := T.passes _ _ _ _ _ _ _ _ (toCore C) _ _ (max · 1) (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
  have o2 := (T.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ hs).1 _ _ (steps_below core0)
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ o2 hv
  have c := (h3 C _).trans (core_le h4 h5 h6 h7 h8 hR hP hT hF hM hC _ _ v2 hY)
  have e' : coreOf C L (v.under (max · 1) (0 * (M + 2))) (34 * C.opens + 6) Y = coreOf C L v (34 * C.opens + 6) Y := by
    simp only [coreOf, Gains.under, max_self, zero_mul, mul_zero, add_zero]
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have m0 := (chance_nonneg _ _).trans hY
  have d := (c.trans e'.le).trans (core_figure hR hb ho small m0 ht he)
  exact (h1 C _).trans ((h2 C _ a a1 a2).trans (add_le_add eTable_le (mul_le_mul (Rows.moves_le_exp a1 a2 _)
    (rpow_le_rpow (chance_nonneg _ _) d θ) (rpow_nonneg (chance_nonneg _ _) _) (exp_pos _).le)))
omit [Kit] [Steer] in
theorem small_of {e : ℝ} {m : ℕ} (e0 : 0 ≤ e) (e1 : e ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : 0 ≤ e * m * ePoint ∧ e * m * ePoint ≤ 1 / 2 ^ 4100 :=
  ⟨by unfold ePoint; positivity, (mul_le_mul_of_nonneg_right (mul_le_mul e1 (show (m : ℝ) ≤ 2 ^ 60 by exact_mod_cast hm)
    (by positivity) (by positivity)) (by unfold ePoint; positivity)).trans (by norm_num [ePoint])⟩
omit [Kit] [Steer] in
theorem small_counted {q n m : ℕ} (h : q + n ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : Small (Gains.counted q) n m := by
  have := small_of (e := ((1 : ℕ) : ℝ) * q + n) (by positivity) (by push_cast; rw [one_mul]; exact_mod_cast h) hm
  exact ⟨this.1, this.2, le_rfl, sqrt_nonneg _⟩
omit [Kit] [Steer] in
theorem small_quantum {q d h n m : ℕ} (hn : q + (n + h) ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : Small (Gains.quantum q d h) n m := by
  have := small_of (e := ((1 : ℕ) : ℝ) * q + (n + (1 : ℕ) * h)) (by positivity)
    (by push_cast; rw [one_mul, one_mul]; exact_mod_cast hn) hm
  exact ⟨this.1, this.2, sqrt_nonneg _, sqrt_le_sqrt this.2⟩
end BlockSigner.Chain
