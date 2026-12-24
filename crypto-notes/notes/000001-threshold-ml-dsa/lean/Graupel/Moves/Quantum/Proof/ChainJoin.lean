import Common.Hops.Back
import Common.OracleGames.Proof.Chains
import Graupel.Moves.Quantum.Proof.ChainSplit
import Graupel.Proof.MixedAll
import Quantum.Proof.BaseLaw
/-! # Across resharing, with calls in superposition: the hops on the stores add up -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Finset Common Real
variable {Q α : Type} {R : Q → Type}

theorem plain_sends {o : Q → Bool} : ∀ {p : Prog Q R α} {k}, Law.Plain o p k → Law.Calls (!o ·) p 0
  | .ret _, _, _ => trivial
  | .ask _ _, _, ⟨a, _, r⟩ => by simpa [Law.Calls, a] using fun y => plain_sends (r y)
set_option exponentiation.threshold 600 in
/-- The terms of the four steps on keys and of the seldom events fit, where w is the sum of the numbers of keys. -/
theorem fits {h M w : ℝ} (h0 : 0 ≤ h) (M0 : 0 ≤ M) (top : M ≤ 2 ^ 229) (w0 : 130 ≤ w) :
    (2 * h + 256 * (2 ^ 17 * M)) * (w / 2 ^ 256) + (2 ^ 12 * (2 ^ 17 * M) / 2 ^ 256 + 2 ^ 9 * (2 ^ 17 * M) ^ 2 / 2 ^ 512) ≤
      3 * (h + 2 ^ 24 * (M + 1)) * w / 2 ^ 256 := by
  have a := mul_le_mul_of_nonneg_left top M0
  have b := mul_le_mul_of_nonneg_left w0 M0
  have c := mul_nonneg h0 (le_trans (by norm_num) w0)
  nlinarith
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls level Won finds slots Tame Game.chance forging advCollision in
theorem joined : Joined := fun outer played steps walks seldom sound mirrors S E L kem F B q d h M n u z cap σ rel δ γ f s => by
  intro small few
  obtain ⟨pro, own, ne, tame⟩ := played S E L kem F B q d h M n u z cap rel
  obtain ⟨pos, s3⟩ := walks S E L kem F B q d h M n u z cap σ rel δ γ f s small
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
  have f0 : 0 ≤ ∑ b, finds F σ n b B q d h := sum_nonneg fun b _ => pos b
  have w0 (i) : 0 ≤ meets L u i := by fin_cases i <;> simp [meets] <;> positivity
  have w1 : 130 ≤ ∑ i, meets L u i := by
    simp only [meets, Fin.sum_univ_four, Matrix.cons_val]
    linarith [Nat.cast_nonneg (α := ℝ) L.last, Nat.cast_nonneg (α := ℝ) u]
  have top : (M : ℝ) ≤ 2 ^ 229 := by
    have : M ≤ 2 ^ 229 := few.trans (by norm_num)
    exact_mod_cast this
  refine ⟨by unfold beside; positivity, by unfold under; positivity, _, Hop.chance_nonneg .., outer S E L kem F _ _ M rel z
    (Proof.Mixed.meets _ _ _ _ _ B q d h cap.1).1 fun i => Quantum.calls_shadow_skel (cap.1.2 i) (fun _ => plain_sends) (cap.2 i).1 _, ?_⟩
  simp only [Gains.under, Gains.quantum, max_self, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_zero, zero_add] at s1 s2 s4 s5
  have c0 {i p} := Hop.chance_nonneg (level F i p) ((checked F S rel).run B.shadow)
  have j {a b c x x' e e' : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (e1 : 0 ≤ e') (x0 : 0 ≤ x') (h : Near a b x e) (h' : Near b c x' e') :=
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
end Graupel.Reshare.Moves.Steady
