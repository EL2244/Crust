import Ml87.Glaze.Joined.Proof.Core.Close
import Ml87.Glaze.Centred.JointTest.Proof.Forges
-- A copy of `Glaze.Joined.Proof.Core.Forges` at the constants of ML-DSA-87.
/-! # Forgery reduces to key-only forgery: the mean over the dealer's data -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Proof (beside one_key beside_le average)
open Finset hiding image
open scoped ENNReal
theorem beside_eq (T : Test) (N κ o key A k) : beside (F := T.signer κ o N key) A k = beside (F := T.bare o N) A k := by
  have : simHost (T.signer κ o N key) k.pub = simHost (T.bare o N) k.pub := by funext x s; cases x <;> rfl
  rw [Proof.beside, this]; rfl
theorem light_bare (T : Test) (N : Test.Counts) (small : ∀ A, T.size A ≤ N.L) (κ : T.Known) (o) : Light (T.bare o N) (1024 * (N.L + 1) + 1) :=
  ⟨fun _ x _ => by cases x <;> trivial, (light N small κ o (.pure 0)).sim⟩
/-- The game that opens every attempt does not read the bound on masses. -/
theorem hostAll_eq (T : Test) (N κ o key key' k) (ε ε' : ℝ) :
    hostAll (T.signer κ o N key) ⟨N.a, 1024, ε⟩ k = hostAll (T.signer κ o N key') ⟨N.a, 1024, ε'⟩ k := by
  have : ∀ pk, answerAll (S := T.Latent × Pair) ⟨N.a, 1024, ε⟩ pk = answerAll ⟨N.a, 1024, ε'⟩ pk := fun pk => by
    funext x s; cases x <;> rfl
  funext x s; cases x
  · rfl
  · rw [hostAll, this]; rfl
theorem forges_exact (T : Test) (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (R : ℝ)
    (A : T.Player (Bytes × Sig)) (q m : ℕ) (meets : T.Meets good n) (hL : 0 < N.L) (small : ∀ B, T.size B ≤ N.L)
    (hR : (deal.toOuterMeasure {d | pass d}).toReal * R = 1) (calls : A.Calls q m) :
    T.forgery N (given deal pass) A ≤ JointTest.spoilt (given deal pass) good + freshTerm n N q m + N.a * n.k ^ n.h * (n.tail + n.rare) +
      (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
        (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + (q + 2 ^ 12 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α) := by
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have p0 : 0 < (deal.toOuterMeasure {d | pass d}).toReal := ENNReal.toReal_nonneg.lt_of_ne fun z => by simp [← z] at hR
  have R0 : 0 < R := (mul_pos_iff_of_pos_left p0).1 (hR ▸ one_pos)
  have ratio : RatioLe (.ofReal R) (given deal pass) deal := by
    refine (ratioLe_given deal pass).mono (le_of_eq ?_)
    rw [eq_inv_of_mul_eq_one_right hR, ENNReal.ofReal_inv_of_pos p0, ENNReal.ofReal_toReal (event_ne_top _ _)]
  have sends (o) : Sends Sum.isLeft (fun _ : Unit => A o) m := fun _ => by
    convert (calls o).2 using 1; funext x; cases x <;> rfl
  set e : ℝ := (q + 2 ^ 12 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513
  set x := keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) with hx
  have e0 : 0 < e := by positivity
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  obtain ⟨-, -, c, D, hc, hD, line, touch⟩ := tangent (stages_ok N meets hL) (y := R * (x + e)) (by positivity)
  let u := Common.unif (Rho × Mat)
  let F (d : T.Known × Pair) (key : PMF Key) := T.signer d.1 (T.seen d.1) N key
  let G (a : Rho × Mat) (d : T.Known × Pair) := law (gameAll (F d (.pure (a, d.2))) (caps n N) (A (T.seen d.1))) (fun _ => none) True
  let S (a : Rho × Mat) (d : T.Known × Pair) := law (beside (F := T.bare (T.seen d.1) N) (A (T.seen d.1)) (a, d.2)) (fun _ => none) True
  let X (a : Rho × Mat) (d : T.Known × Pair) := law (T.forger N A (T.seen d.1) (a, image a.2 d.2) >>= fun r =>
    accepts call 75 (.of a (image a.2 d.2)) r.1 r.2) (fun _ => none) True
  have f0 : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  have e1 : T.forgery N (given deal pass) A = (mean u fun a => mean (given deal pass) (G a)).toReal := by
    refine congrArg ENNReal.toReal (mean_congr u fun a _ => mean_congr _ fun d _ => ?_)
    refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe (PMF.pure_bind (a, d.2) _)) True).symm
    show law ((Prog.serve _ _ _ >>= _) >>= _) _ True = law (Prog.serve _ _ _ >>= _) _ True
    rw [hostAll_eq T N _ _ _ (.pure (a, d.2)) _ 0 (n.k / 2 ^ 6900)]
    refine (congrArg (law · _ True) (Law.bind_assoc ..)).trans ?_
    simp only [F, true_and]
    rfl
  have e2 : x = (mean u fun a => mean deal (X a)).toReal :=
    congrArg ENNReal.toReal (mean_congr u fun a _ => mean_map deal (fun d => (T.seen d.1, d.2)) _)
  have one (a d) (h : good d.1 (a, d.2)) : G a d ≤ .ofReal c * S a d + .ofReal (D + freshTerm n N q m) := by
    have := one_key (F := F d (.pure (a, d.2))) (A (T.seen d.1)) rfl h (fresh_caps N meets _ _ _) (close N meets hL _ _)
      (div_nonneg hk (pow_nonneg zero_le_two _)) (light N small _ _ _) (calls _).1 (sends _) hc hD line
    rw [beside_eq] at this
    rw [← ENNReal.ofReal_toReal (a := G a d) (law_top _), ← ENNReal.ofReal_toReal (a := S a d) (law_top _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) (add_nonneg hD f0)]
    refine ENNReal.ofReal_le_ofReal (this.trans (add_le_add_right (add_le_add_right ?_ _) _))
    simp only [caps, freshTerm, ← mul_div_assoc]
    have : ((((1024 + 2) * (1024 * (N.L + 1) + 1) + 7) * (m + 2) : ℕ) : ℝ) ≤ (2 ^ 21 * (N.L + 2) * (m + 2) : ℕ) :=
      Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.cast_mul (2 ^ 21 * _), Nat.cast_mul (2 ^ 21), Nat.cast_pow, Nat.cast_add N.L, Nat.cast_add m, Nat.cast_ofNat] at this
    gcongr
  have two (d) : mean u (S · d) ≤ mean u (X · d) + .ofReal e := by
    refine beside_le (F := T.bare (T.seen d.1) N) (A (T.seen d.1)) d.2 (light_bare T N small d.1 _) (calls _).1 (sends _) ?_
    have : ((q + (m * (4 * (1024 * (N.L + 1) + 1)) + 3) + 1 : ℕ) : ℝ) ≤ (q + 2 ^ 12 * (N.L + 2) * m + 4 : ℕ) :=
      Nat.cast_le.2 (by nlinarith)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (this.trans (le_of_eq ?_)) 2) (by positivity)
    push_cast; ring
  have := average u (G := G) (X := X) hc (add_nonneg hD f0) R0.le e0.le (fun _ _ => PMF.coe_le_one ..) (fun _ _ => PMF.coe_le_one ..)
    ratio one two
  rw [← e1, ← e2] at this
  simp only [stages, chain, Real.rpow_one, add_zero] at touch
  rw [mul_assoc _ R, JointTest.spoilt]
  linarith
end Glaze.Game.Joined.Test
