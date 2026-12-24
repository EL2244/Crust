import Graupel.Moves.Quantum.Proof.All
import Graupel.Moves.Quantum.Proof.WeakJoin
/-! # Across resharing, by weak tests: the hops add up to the bound -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Common Real Graupel.Proof
open Graupel.Adaptive.After (Drift Right)

set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls level Won slots Tame Game.chance forging advCollision Adaptive.Tables.Box.reach rate equal strings in
theorem upper : Upper := fun S E L kem F B q d h M n u z cap σ rel δ γ t J a a' f s small few t0 priced => by
  obtain ⟨pro, own, ne, tame⟩ := Edge.played S E L kem F B q d h M n u z cap rel
  obtain ⟨x0, e0, s3⟩ := walks Edge.played S E L kem F B q d h M n u z cap σ rel δ γ t J a a' f s small t0 priced
  have there := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ pro).1 ne _ _ _ own ((Hop.meets _ _ _ _ _).2 B q d h cap.1)
  have back := Hop.back.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pro ne own ((Hop.back.2.1 _ _ _ _ _).2 B q d h cap.1)
  have sign (μ : ℝ) (m : 0 ≤ μ) : 0 ≤ ((Gains.quantum q d h).under (max · 1) 0).hideX 1 0 μ ∧
      0 ≤ ((Gains.quantum q d h).under (max · 1) 0).hideE 1 0 μ := by
    constructor <;> simp only [Gains.under, Gains.quantum] <;> positivity
  have s1 := steps.1 E L kem F _ _ _ n u tame there back sign
  have s2 := steps.2.1 E L kem F _ _ _ n u tame there back sign
  have s4 := steps.2.2.1 E L kem F _ _ _ n u tame there back sign
  have s5 := steps.2.2.2 E L kem F _ _ _ n u tame there back sign
  have last := (level_split (i := 5) (A := (checked F S rel).run B.shadow) fun _ _ => Won.cases).trans
    (add_le_add (mirrors S E L kem F B.shadow rel z) ((level_split fun _ _ => id).trans
      (add_le_add (sound S E L kem F B.shadow rel z).le (seldom E L kem F _ δ γ _ n u tame f s))))
  have d0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans f
  obtain ⟨k, m⟩ := kem.keygen.support_nonempty
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (s k m (Classical.arbitrary _))
  have n0 : 0 ≤ slots n := by unfold slots; positivity
  have w0 (i) : 0 ≤ meets L u i := by fin_cases i <;> simp [meets] <;> positivity
  have w1 : 130 ≤ ∑ i, meets L u i := by
    simp only [meets, Fin.sum_univ_four, Matrix.cons_val]
    linarith [Nat.cast_nonneg (α := ℝ) L.last, Nat.cast_nonneg (α := ℝ) u]
  have top : (M : ℝ) ≤ 2 ^ 229 := by
    have : M ≤ 2 ^ 229 := few.trans (by norm_num)
    exact_mod_cast this
  refine ⟨by unfold beside; positivity, by unfold under; positivity, _, Hop.chance_nonneg .., Edge.outer S E L kem F _ _ M rel z
    (Mixed.meets _ _ _ _ _ B q d h cap.1).1 fun i => Quantum.calls_shadow_skel (cap.1.2 i) (fun _ => plain_sends) (cap.2 i).1 _, ?_⟩
  simp only [Gains.under, Gains.quantum, max_self, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_zero, zero_add] at s1 s2 s4 s5
  have c0 {i p} := Hop.chance_nonneg (level F i p) ((checked F S rel).run B.shadow)
  have j {a b c x x' e e' : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (e1 : 0 ≤ e') (x0 : 0 ≤ x') (h : Common.Near a b x e) (h' : Common.Near b c x' e') :=
    chains.2.1 _ _ _ _ _ _ _ b0 (add_nonneg c0 e1) e0 x0 h h'
  have := w0 0; have := w0 1; have := w0 2; have := w0 3
  have all := j c0 (Hop.chance_nonneg ..) (by positivity) (by positivity) le_rfl (j c0 c0 (by positivity) (by positivity) (by positivity)
    (j c0 c0 (by positivity) (by positivity) (by positivity) (j c0 c0 (by positivity) (by positivity) (by positivity)
      (j c0 c0 (by positivity) (by positivity) (by positivity) s1 s2) s3) s4) s5) (chains.1 _ _ _ last)
  refine (sqrt_le_sqrt (level_mono fun _ _ => Won.plain)).trans (chains.2.2.1 _ _ _ _ _ _ _ ?_ (le_of_eq ?_) all)
  · have := fits (Nat.cast_nonneg h) (Nat.cast_nonneg M) top w1
    simp only [under, Fin.sum_univ_four] at this ⊢
    push_cast
    linarith
  · simp only [beside, Fin.sum_univ_four, mul_div_assoc]; ring
theorem adds {S} {D : Drift S} {table} (pos : ∀ rel B, 0 ≤ table rel B) (chain : Adaptive.After.Steady.Chain D table) : Bounds D table (Right S) :=
  fun E L kem σ F B ε δ γ q d h M n u t J a a' z e r f s caps few most t0 priced => by
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps.1
  have up (rel) := upper S E L kem F B q d h M n u z caps σ rel δ γ t J a a' f s few most t0 priced
  have all (rel) : forging F S rel B.shadow ≤ limit F D table B rel ε (beside n u t J a a' q d h) (under n u a a' δ γ q d h M) q d h M := by
    obtain ⟨X0, U0, y, y0, m0, m1⟩ := up rel
    exact Num.limited Steady.below Edge.fronted pos chain rel z e r gains parts (fun x => Quantum.calls_shadow_skel (caps.1.2 x)
      (fun _ u => Num.unmarked u) (caps.2 x).1 _) X0 U0 y0 m0 m1
  have c : forgeBy F S Tamper.Release.Opens B.shadow ≤ _ := all true
  exact ⟨all false, (Outside.later S E L kem F _ _).trans c, (Order.answered_by F _ _).trans c, c, (Outside.cleared S E L kem F _ ε e r).trans
    ((add_le_add_left c ε).trans (Num.doubled (by unfold Adaptive.calls; positivity) e (up true).1 (up true).2.1))⟩
open Adaptive.After in
theorem both : Altered ∧ AfterIdeal :=
  ⟨fun E L kem σ F B ε δ γ q d h M n u t J a a' z e ok =>
    adds dealt_nonneg Steady.chains.1 E L kem σ F B ε δ γ q d h M n u t J a a' z e (premises.1 E ε ok),
  fun E L kem σ F B ε δ γ q d h M n u t J a a' z e ok =>
    adds ideal_nonneg Steady.chains.2 E L kem σ F B ε δ γ q d h M n u t J a a' z e (premises.2 E ε ok)⟩
end Graupel.Reshare.Moves.Steady.Weak
