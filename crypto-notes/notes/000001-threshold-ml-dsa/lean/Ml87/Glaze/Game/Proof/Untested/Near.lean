import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.Game.Proof.Honest.Passing
import Ml87.Glaze.Game.Proof.Figures.All
import Ml87.Glaze.JointTest.Proof.CosetMass
-- A copy of `Glaze.Game.Proof.Untested.Near` at the constants of ML-DSA-87.
/-! # One pool beside a centred nonce that is always answered -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run Glaze.Game.Prem Real
open Finset hiding image
open scoped ENNReal
namespace Near
variable {Γ : Setting} {P : Probe Γ} (g : Table Γ) {r : ℝ} {k : Public} {d : Deal Γ.ρ} (mu : Bytes)

theorem rows_K : ∀ ρ ∈ rows, ρ.K ≤ 375 := by decide +kernel
/-- The draws of one pool at a table. -/
theorem mean_bare (F : Option Heard → ℝ≥0∞) : mean (fixed g (P.bare k d mu)) F =
    mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (Γ.Δ.rest d P.S P.i))) fun e => mean Γ.R.twist fun w =>
      mean (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e P.n) w) fun y =>
        (pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2))).elim (F none) fun p =>
          mean (scored Γ.ρ (Γ.Δ.rest d P.S P.i) (e P.n).1.κ y.1.2 p.c) fun θ =>
            F (if (∀ n, (e n).1.Fits) ∧ (e P.n).1.Proves Γ.ρ w p.c y.1.1 θ then
              some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none) := by
  refine (mean_bind ..).trans (congrArg _ (funext fun e => (mean_bind ..).trans (congrArg _ (funext fun w =>
    (mean_bind ..).trans (congrArg _ (funext fun y => ?_))))))
  refine (congrArg (mean · F) (Witness.fixed_bind g (steered ..) _)).trans ?_
  erw [(reads_fixed g).steered (H := g.H) (fun _ => rfl), PMF.pure_bind]
  cases pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2)) with
  | none => exact mean_pure ..
  | some p => exact (mean_bind ..).trans (congrArg _ (funext fun θ => mean_pure ..))
/-- The honest proof fails at a challenge that is read off the image. -/
theorem fails (s : Sane P r k d) (pick : Common.Vec 8 Fq → Option Pick) (fit : ∀ t, ∀ p ∈ pick t, Fit p.c) :
    mean Γ.R.twist (fun w => mean (listed (Γ.Δ.shape #P.S (Γ.Δ.rest d P.S P.i))) fun e =>
      mean (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) e w) fun y => (pick (image k.1.2 y.2)).elim 0 fun p =>
        mean (scored Γ.ρ (Γ.Δ.rest d P.S P.i) e.1.κ y.1.2 p.c) fun θ => ind ¬ e.1.Proves Γ.ρ w p.c y.1.1 θ) ≤
      .ofReal Numbers.es * .ofReal (2⁻¹ ^ 169) := by
  have c := s.check
  simp only [fun (w : Twist Γ.R) (e : Run.Listed) (y : Drawn) => Passing.tsum_cases (image k.1.2 y.2) fun t => (pick t).elim 0 fun p =>
    mean (scored Γ.ρ (Γ.Δ.rest d P.S P.i) e.1.κ y.1.2 p.c) fun θ => ind ¬ e.1.Proves Γ.ρ w p.c y.1.1 θ, Passing.mean_tsum]
  rw [← one_mul (_ * _), ← inside.tsum_coe, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun t => ?_
  cases e : pick t with
  | none => simp
  | some p =>
    have f := fit t p e
    calc _ = mean Γ.R.twist fun w => mean (Prem.drawn Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (Γ.Δ.shape #P.S (Γ.Δ.rest d P.S P.i)) w p.c)
          fun z => ind (image k.1.2 z.2.2.1 = t ∧ ¬ z.1.Proves Γ.ρ w p.c z.2.1 z.2.2.2) := by
          simp only [Prem.drawn, mean_bind', mean_pure', Option.elim_some, ind_and, mean_mul]
      _ ≤ mean Γ.R.twist fun w => .ofReal Numbers.es * inside t * failGiven Γ.ρ _ w p.c :=
          mean_mono _ fun w _ => drawn_fail (signer s.row s.smooth c.2 f).honest w t
      _ ≤ .ofReal Numbers.es * inside t * .ofReal (2⁻¹ ^ 169) := by
          rw [mean_mul, ← failure_eq]
          exact mul_le_mul_right ((Qty.figured _ s.haar _ s.row).fail _ _ c.1 f (room s.row c.2 f)) _
      _ = _ := by ring
/-- Some entry of the pool does not fit. -/
theorem unfit (s : Sane P r k d) (κ : Fin 128 → ℤ) :
    mean (each Γ.ρ.K fun _ => listed κ) (fun e => ind ¬ ∀ n, (e n).1.Fits) ≤ 375 * .ofReal (2⁻¹ ^ 185) := by
  refine le_trans (mean_ind_mono _ fun e _ h => let ⟨n, hn⟩ := not_forall.1 h; ⟨n, mem_univ n, hn⟩)
    ((mean_ind_exists_le univ _ fun n (e : Fin Γ.ρ.K → Run.Listed) => ¬ (e n).1.Fits).trans
      ((sum_le_card_nsmul _ _ (.ofReal (2⁻¹ ^ 185)) fun n _ => ?_).trans ?_))
  · rw [Gauss.mean_each_coord _ n fun e : Run.Listed => ind ¬ e.1.Fits, ← mean_map _ (fun e : Run.Listed => ¬ e.1.Fits) ind, mean_ind_true]
    exact (Qty.figured _ s.haar _ s.row).long κ
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast rows_K _ s.row) _
theorem small : 375 * .ofReal (2⁻¹ ^ 185) + .ofReal Numbers.es * .ofReal (2⁻¹ ^ 169) ≤ (2⁻¹ ^ 164 : ℝ≥0∞) := by
  have a : 0 ≤ Numbers.es ∧ Numbers.es ≤ 1.5 := by
    unfold Numbers.es smoothFactor
    exact ⟨by norm_num, by norm_num⟩
  rw [← ENNReal.ofReal_ofNat 375, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul a.1,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg a.1 (by positivity)), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right a.2 (by positivity))) (by norm_num))
/-- A nonce on a coset has the image of the coset. -/
theorem image_coset {ρ : Row} (row : ρ ∈ rows) (A : Mat) (t : Common.Vec 8 Fq) : ∀ y ∈ (coset ρ A 0 t).support, image A y = t := by
  obtain ⟨d1, d2⟩ := (rowFacts row).dev
  obtain ⟨C, c, e⟩ := Proof.around_apply (τ := ρ.dev) (by linarith) (by linarith) 0
  obtain ⟨y, hy⟩ := image_surjective A t
  refine fun _ m => given_passes (test := (image A · = t)) (event_ne_zero_iff.2 ⟨y, hy, ?_⟩) m
  rw [PMF.mem_support_iff, e]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (Proof.densR_pos (by linarith) (by linarith) _ _)).ne' (ENNReal.ofReal_pos.2 c).ne'
theorem tally {a b u v : ℝ} (e : a + b = 1) (e' : u + v = 1) (h : b ≤ (1 + 2⁻¹ ^ 66) * v + 2⁻¹ ^ 164) (z : 0 ≤ u) : u - 2⁻¹ ^ 65 ≤ a := by
  norm_num at h ⊢
  linarith
end Near
open Near

theorem bareNear (h : NearCentred) : BareNear := by
  intro Γ P g r k d mu s F F' h1 hF
  have c := s.check
  let x := Γ.Δ.rest d P.S P.i
  let pick (t : Common.Vec 8 Fq) := pickAt g.H (Γ.rules #P.S) k mu (cells t)
  let G (y : Pair) := F' (heardAt k.1.2 (pickOf P g k mu) d.secret.1 y)
  let bad (e : Run.Listed) (w : Twist Γ.R) (y : Drawn) : ℝ≥0∞ := (pick (image k.1.2 y.2)).elim 0 fun p =>
    mean (scored Γ.ρ x e.1.κ y.1.2 p.c) fun θ => ind ¬ e.1.Proves Γ.ρ w p.c y.1.1 θ
  rw [mean_bare, mean_map]
  calc _ ≤ mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)) fun e => mean Γ.R.twist fun w =>
        mean (committed Γ.ρ k.1.2 x (e P.n) w) fun y => G y.2 + (ind (¬ ∀ n, (e n).1.Fits) + bad (e P.n) w y) := by
        refine mean_mono _ fun e _ => mean_mono _ fun w _ => mean_mono _ fun y _ => ?_
        simp only [G, bad, pick, heardAt, pickOf]
        cases pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2)) with
        | none => exact le_add_right (hF _ _ rfl)
        | some p =>
          simp only [Option.elim_some, Option.map_some]
          rw [← mean_const (scored Γ.ρ x (e P.n).1.κ y.1.2 p.c) (ind _), ← mean_add,
            ← mean_const (scored Γ.ρ x (e P.n).1.κ y.1.2 p.c) (F' _), ← mean_add]
          refine mean_mono _ fun θ _ => ?_
          split_ifs with a
          · exact le_add_right (hF _ _ rfl)
          · refine (h1 _).trans (le_add_left ?_)
            rcases not_and_or.1 a with a | a <;> rw [ind_pos a]
            exacts [le_self_add, le_add_self]
    _ = mean Γ.R.twist (fun w => mean (unrejected Γ.ρ k.1.2 x (Γ.Δ.shape #P.S x) w) G) +
        (mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S x)) (fun e => ind ¬ ∀ n, (e n).1.Fits) +
          mean Γ.R.twist fun w => mean (listed (Γ.Δ.shape #P.S x)) fun e => mean (committed Γ.ρ k.1.2 x e w) (bad e w)) := by
        simp only [mean_add, mean_const, unrejected, mean_bind', Common.mean_map']
        rw [Gauss.mean_each_coord _ P.n fun e => mean Γ.R.twist fun w => mean (committed Γ.ρ k.1.2 x e w) fun y => G y.2,
          Gauss.mean_each_coord _ P.n fun e => mean Γ.R.twist fun w => mean (committed Γ.ρ k.1.2 x e w) (bad e w),
          mean_comm, mean_comm (listed _)]
    _ ≤ _ := add_le_add (mean_le _ fun w _ => (h _ s.row _ _ _ _ w (fun _ => 0) s.smooth c.2).mean_le G)
        ((add_le_add (unfit s _) (fails s pick fun _ _ => fit_of_pick)).trans small)

theorem answers' (h : BareNear) : Answers := by
  intro Γ P r a d mu g row haar sound size same ls member smooth pass k
  have c := h Γ P g r k d mu ⟨row, haar, sound, size, same, ls, member, smooth, pass⟩ (fun o => ind ¬ o ≠ none) (fun o => ind ¬ o ≠ none)
    (fun _ => ind_le_one _) fun _ _ e => e ▸ le_rfl
  have e : mean ((centred₀ Γ.ρ k.1.2).map (heardAt k.1.2 (pickOf P g k mu) d.secret.1)) (fun o => ind ¬ o ≠ none) =
      mean (Common.unif (Pad 11)) fun x => ind ¬ pickAt (Table.H g) (Γ.rules #P.S) k mu x ≠ none := by
    rw [mean_map, centred₀, mean_bind, ← Proof.inside_cells 0, mean_map]
    refine congrArg _ (funext fun t => (mean_congr _ fun y hy => ?_).trans (mean_const ..))
    simp only [heardAt, pickOf, image_coset row _ t y hy, add_zero, ne_eq, Option.map_eq_none_iff]
  have u := congrArg ENNReal.toReal (mean_ind_add_not (Common.unif (Pad 11)) fun x => pickAt (Table.H g) (Γ.rules #P.S) k mu x ≠ none)
  have v := congrArg ENNReal.toReal (mean_ind_add_not (fixed g (P.bare k d mu)) (· ≠ none))
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at u v
  have w := toReal_le_mul_add (mean_ind_ne_top _ _) (by simp) (by simp) (e ▸ c)
  have p : (Env.fixed g).Pr ((· ≠ none) <$> P.bare k d mu) = (mean (fixed g (P.bare k d mu)) fun o => ind (o ≠ none)).toReal := by
    rw [Env.Pr, Env.law_fixed, ← mean_ind_true]
    exact congrArg _ ((congrArg (mean · ind) (Witness.fixed_map g _ _)).trans (mean_map ..))
  rw [p]
  refine (congrArg (· - _) (Passing.pr_steers g mu _ k)).trans_le ?_
  rw [ENNReal.toReal_add (by simp) (by simp)] at w
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one] at w
  exact tally v u w ENNReal.toReal_nonneg

end Glaze.Game.Untested.Proof
