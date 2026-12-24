import Ml87.Glaze.Game.Proof.Untested.StrictPlan
import Ml87.Glaze.Game.Proof.Untested.StrictNearMass
import Ml87.Glaze.Game.Proof.Untested.Near
-- A copy of `Glaze.Game.Proof.Untested.StrictNear` at the constants of ML-DSA-87.
/-! # All rules: one pool beside a simulated pool -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run Glaze.Game.Prem Real
open Finset hiding image
open scoped ENNReal
namespace StrictNear
variable {Γ : Setting} {P : Probe Γ} (g : Run.Table Γ) {r : ℝ} {k : Public} {d : Deal Γ.ρ} (mu : Bytes)

/-- What the network hears of a release. -/
def heardOf (A : Mat) (pick : Common.Vec 8 Fq → Option Chal) (s : Common.Vec 7 ℤ) (o : Option (Pair × ℤ)) : Option Heard :=
  o.bind fun y => heardAt A pick s y.1
theorem thinned_eq {ρ : Row} (row : ρ ∈ rows) {A : Mat} (hA : Smooth A) (pick x s) (V : PMF ℤ) {a : ℝ≥0∞} (a1 : a ≤ 1) :
    thinned ρ A pick (onReals ρ x) s a = (feignedAt pick ρ A x V a).map (heardOf A pick s) := ext_mean fun φ => by
  rw [mean_map, mean_feignedAt pick a1, thinned, mean_bind]
  refine congrArg _ (funext fun t => ?_)
  cases e : pick t with
  | none => exact mean_pure ..
  | some c =>
    simp only [Option.elim_some, mean_bind, mean_biased, min_eq_left a1, if_true, Bool.false_eq_true, if_false, mean_map, mean_pure, heardOf,
      Option.bind_some, Option.bind_none, mean_const]
    exact congrArg (a * · + _) (mean_congr _ fun y hy => by rw [heardAt, Nonce.coset_image row hA hy, e]; rfl)
theorem mean_strict (W : Score → Prop) (F : Option Heard → ℝ≥0∞) : mean (fixed g (bareAt P W k d mu)) F =
    mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (Γ.Δ.rest d P.S P.i))) fun e => mean Γ.R.twist fun w => mean Γ.ρ.coin fun E =>
      mean (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e P.n) w) fun y =>
        (pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2))).elim (F none) fun p =>
          mean (scored Γ.ρ (Γ.Δ.rest d P.S P.i) (e P.n).1.κ y.1.2 p.c) fun θ =>
            F (if (∀ n, (e n).1.Fits) ∧ W (E.1 + θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ) ∧ (e P.n).1.Proves Γ.ρ w p.c y.1.1 θ then
              some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none) := by
  refine (mean_bind ..).trans (congrArg _ (funext fun e => (mean_bind ..).trans (congrArg _ (funext fun w =>
    (mean_bind ..).trans (congrArg _ (funext fun E => (mean_bind ..).trans (congrArg _ (funext fun y => ?_))))))))
  refine (congrArg (mean · F) (Witness.fixed_bind g (steered ..) _)).trans ?_
  erw [(reads_fixed g).steered (H := g.H) (fun _ => rfl), PMF.pure_bind]
  cases pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2)) with
  | none => exact mean_pure ..
  | some p => exact (mean_bind ..).trans (congrArg _ (funext fun θ => mean_pure ..))
theorem pick_fit (t c) (e : pickOf P g k mu t = some c) : Fit c := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
  exact fit_of_pick hp
/-- The pool differs from the attempt only at long entries, failed proofs and odd passes. -/
theorem strict_cpl (W : Gate Γ.ρ) (s : Sane P r k d) : Coupled Eq 1 (2⁻¹ ^ 163) (fixed g (bareAt P W.test k d mu))
    ((shownAt W (pickOf P g k mu) Γ.R k.1.2 (Γ.Δ.rest d P.S P.i) (Γ.Δ.shape #P.S (Γ.Δ.rest d P.S P.i))).map
      (heardOf k.1.2 (pickOf P g k mu) d.secret.1)) := by
  intro F F' h1 hF
  have c := s.check
  have ch := Qty.figured _ s.haar _ s.row
  let x := Γ.Δ.rest d P.S P.i
  let pick := pickOf P g k mu
  let G (z : Run.Listed × Drawn) := mean (step W pick k.1.2 x z) fun o => F' (heardOf k.1.2 pick d.secret.1 o)
  let bad (w : Twist Γ.R) (z : Run.Listed × Drawn) := TwiceRate.atPick pick Γ.ρ k.1.2 x z fun c θ => ind ¬ z.1.1.Proves Γ.ρ w c z.2.1.1 θ
  let odd (z : Run.Listed × Drawn) := TwiceRate.atPick pick Γ.ρ k.1.2 x z fun _ θ => mean Γ.ρ.coin fun E => ind (Odd W (E.1 + θ, E.2))
  have swap (φ : Twist Γ.R → Run.Listed × Drawn → ℝ≥0∞) : mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)) (fun e =>
      mean Γ.R.twist fun w => mean (committed Γ.ρ k.1.2 x (e P.n) w) fun y => φ w (e P.n, y)) =
      mean Γ.R.twist fun w => mean (Passing.front Γ.ρ k.1.2 x (Γ.Δ.shape #P.S x) w) (φ w) := by
    rw [Gauss.mean_each_coord _ P.n fun e => mean Γ.R.twist fun w => mean (committed Γ.ρ k.1.2 x e w) fun y => φ w (e, y), mean_comm]
    simp only [Passing.front, mean_bind, mean_map]
  rw [mean_strict, mean_map, one_mul]
  calc _ ≤ mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)) fun e => mean Γ.R.twist fun w =>
        mean (committed Γ.ρ k.1.2 x (e P.n) w) fun y => G (e P.n, y) + (ind (¬ ∀ n, (e n).1.Fits) + bad w (e P.n, y) + odd (e P.n, y)) := by
        refine mean_mono _ fun e _ => mean_mono _ fun w _ => (mean_comm ..).trans_le (mean_mono _ fun y _ => ?_)
        simp only [G, bad, odd, pick, mean_step, TwiceRate.atPick]
        have at_ : pickOf P g k mu (image k.1.2 y.2) = (pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2))).map (·.c) := rfl
        cases hp : pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2)) with
        | none => rw [at_, hp]; exact (mean_const ..).trans_le (le_add_right (hF _ _ rfl))
        | some p =>
          rw [hp] at at_
          simp only [at_, Option.elim_some, Option.map_some]
          rw [mean_comm, ← mean_const (scored Γ.ρ x (e P.n).1.κ y.1.2 p.c) (ind _), ← mean_add, ← mean_add, ← mean_add]
          refine mean_mono _ fun θ _ => ?_
          rw [← mean_const Γ.ρ.coin (ind _ + ind _), ← mean_add, ← mean_add]
          refine mean_mono _ fun E _ => ?_
          by_cases f : ∀ n, (e n).1.Fits; swap
          · rw [ind_pos f]; exact (h1 _).trans (le_add_left (le_add_right le_self_add))
          by_cases q : (e P.n).1.Proves Γ.ρ w p.c y.1.1 θ; swap
          · rw [ind_pos q]; exact (h1 _).trans (le_add_left (le_add_right le_add_self))
          by_cases o : Odd W (E.1 + θ, E.2)
          · rw [ind_pos o]; exact (h1 _).trans (le_add_left le_add_self)
          refine le_add_right (hF _ _ ?_)
          by_cases a : Plain W (E.1 + θ, E.2)
          · rw [if_pos a, if_pos ⟨f, W.sound _ a.2, q⟩, heardOf, Option.bind_some, heardAt, at_]; rfl
          · rw [if_neg a, if_neg fun h => o ⟨h.2.1, a⟩]; rfl
    _ = mean Γ.R.twist (fun w => mean (Passing.front Γ.ρ k.1.2 x (Γ.Δ.shape #P.S x) w) G) +
        (mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)) (fun e => ind ¬ ∀ n, (e n).1.Fits) +
          mean Γ.R.twist (fun w => mean (Passing.front Γ.ρ k.1.2 x (Γ.Δ.shape #P.S x) w) (bad w)) +
          mean Γ.R.twist fun w => mean (Passing.front Γ.ρ k.1.2 x (Γ.Δ.shape #P.S x) w) odd) := by
        rw [← swap fun _ => G, ← swap bad, ← swap fun _ => odd]
        simp only [mean_add, mean_const]
    _ ≤ _ := by
        refine add_le_add (le_of_eq ?_) ((add_le_add ((add_le_add (Near.unfit s _) (TwiceRate.fail_pick pick
          (fun t c' e => signer s.row s.smooth c.2 (pick_fit g mu t c' e)) fun t c' e =>
            ch.fail _ c' c.1 (pick_fit g mu t c' e) (room s.row c.2 (pick_fit g mu t c' e)))).trans Near.small)
          (mean_le _ fun w _ => (at_pick pick s.row s.smooth c.2 (pick_fit g mu) w _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal es_le)
            (mul_le_mul' (mean_ind_le_one ..) (figures W s.row).1)))).trans ?_)
        · simp only [shownAt, mean_bind]; rfl
        · rw [one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
            ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
end StrictNear
open StrictNear

theorem nearAt {W : Row → Score → Prop} {b : ℕ} (h : ∀ ρ ∈ rows, ρ.T' = ρ.T → ∃ G : Gate ρ, G.test = W ρ ∧ .ofReal (1.001 * 2⁻¹ ^ b) ≤ StrictNear.ideal G) : NearAt W b := by
  intro Γ row one
  obtain ⟨G, test, low⟩ := h _ row one
  rw [← test]
  have Z1 : 1 ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 73) := ENNReal.one_le_ofReal.2 (by norm_num)
  have a1 : StrictNear.ideal G / ENNReal.ofReal (1 + 2⁻¹ ^ 73) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add.trans (ideal_add G row))
  refine ⟨StrictNear.ideal G / ENNReal.ofReal (1 + 2⁻¹ ^ 73), le_trans ?_ (ENNReal.div_le_div_right low _), a1, fun P g r k d mu s => ?_⟩
  · rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨V, h⟩ := moment_at (R := Γ.R) G (pickOf P g k mu) row s.smooth s.check.2 (pick_fit g mu) Z1
    ENNReal.ofReal_ne_top (ideal_add G row) ((ENNReal.ofReal_pos.2 (by positivity)).trans_le low).ne'
  refine ⟨_, strict_cpl g mu G s, ?_⟩
  rw [show realRest Γ d P.S P.i = onReals Γ.ρ (Γ.Δ.rest d P.S P.i) from rfl, thinned_eq row s.smooth _ _ _ V a1]
  exact (renyi_map (by norm_num) ..).trans (h.trans figure)
theorem strictNear : StrictNear := nearAt fun _ r e => ⟨full r e, rfl, (ENNReal.ofReal_le_ofReal (by norm_num)).trans (le_ideal r e)⟩

end Glaze.Game.Untested.Proof
