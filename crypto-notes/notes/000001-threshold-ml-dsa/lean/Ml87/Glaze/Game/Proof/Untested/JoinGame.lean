import Ml87.Glaze.Game.Proof.Untested.JoinTools
import Ml87.Glaze.Game.Witness.Forged
-- A copy of `Glaze.Game.Proof.Untested.JoinGame` at the constants of ML-DSA-87.
/-! # The tests on scores are needed: the parts joined -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
namespace Join
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {Qa Qs : ℕ} {pool : PoolCode κ Γ} {f : PoolDraw Γ} (g : Table Γ)

/-! ## Goals that read the last state -/
theorem fixed_goal (M : Model (κ.scheme Γ)) (C) (A : Adversary (κ.scheme Γ) α) (W : α → Config (κ.scheme Γ) → Prop) :
    fixed g (M.game C (fun a c => pure (W a c)) A) True = mean (fixed g (M.play C A)) fun r => ind (W r.1 r.2) := by
  rw [Model.game, Witness.fixed_bind, ← mean_ind_true, mean_bind]
  exact congrArg _ (funext fun r => mean_pure ..)
/-- The network that names the dealt key beside its estimate. -/
abbrev finder (κ : Duties) (P : Probe Γ) (pool : PoolCode κ Γ) : Adversary (κ.scheme Γ) (Holding (types Γ) × Common.Vec 7 ℤ) :=
  fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network κ pool x
theorem play_finder (M : Model (κ.scheme Γ)) (C) : fixed g (M.play C (finder κ P pool)) =
    (fixed g (M.play C (P.network κ pool))).map fun r => ((holding r.2.log.pub.1, leastSquares r.1), r.2) := by
  simp only [Model.play, Witness.fixed_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨pub, st, sh⟩ => ?_)
  simp only [serve_map, Witness.fixed_map]
  refine Witness.bind_congr_support _ _ _ fun r hr => ?_
  rw [Run.fixed_serve] at hr
  have e : r.2.log.pub = pub := lawWith_inv (h := game g M) (Inv := fun c => c.log.pub = pub)
    (fun x c e r m => (game_pub g M x c r m).trans e) _ rfl _ hr
  simp only [Function.comp, e]
/-- The game of key secrecy. -/
abbrev secrecy (κ : Duties) (P : Probe Γ) (Qa Qs : ℕ) (pool : PoolCode κ Γ) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop :=
  (κ.model Γ Qa Qs).game P.C ((κ.model Γ Qa Qs).recovered fun g _ => FirstPart κ g) (finder κ P pool)
theorem fixed_secrecy : fixed g (secrecy κ P Qa Qs pool) = (fixed g ((κ.model Γ Qa Qs).play P.C (P.network κ pool))).map fun r =>
    (κ.model Γ Qa Qs).Protects r.2.log false (holding r.2.log.pub.1) ∧ FirstPart κ r.2 (leastSquares r.1) := by
  rw [secrecy, Model.game, Witness.fixed_bind, play_finder, PMF.bind_map]
  rfl
/-- The estimate is the first part of a deal with these holdings. -/
def Right (x : Public × (Party Γ.ρ → Deal Γ.ρ) × List Heard) : Prop := ∃ d : Deal Γ.ρ, (∀ l, x.2.1 l = d.heldBy l) ∧ leastSquares x.2.2 = d.secret.1
/-- The answers under a key. -/
abbrev lists (P : Probe Γ) (f : PoolDraw Γ) (k : Public) (d : Deal Γ.ρ) : PMF (List Heard) :=
  listLaw (fixed g (f k d (muAt g.H k.pk P.M))) P.ids.length
theorem wins (pl : Played κ P Qa Qs pool f) :
    overKeys (fun k d => mean (lists g P f k d) fun l => ind (leastSquares l = d.secret.1)) ≤ fixed g (secrecy κ P Qa Qs pool) True := by
  rw [fixed_secrecy, ← mean_ind_true, mean_map]
  refine le_trans ?_ (Witness.event_ge (E' := Right) (pl g) fun r x e w => ⟨e.2, by rw [e.1] at w; exact w⟩)
  rw [mean_plainWith]
  exact mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun l _ => ind_mono fun e => ⟨d, fun _ => rfl, e⟩
theorem loses (pl : Played κ P Qa Qs pool f) : fixed g (Not <$> secrecy κ P Qa Qs pool) True ≤
    overKeys fun k d => mean (lists g P f k d) fun l => ind (leastSquares l ≠ d.secret.1) := by
  rw [Witness.fixed_map, fixed_secrecy, ← mean_ind_true, mean_map, mean_map]
  refine (pl g _ (fun x => ind ¬ Right x) (fun _ => ind_le_one _) fun r x e => ind_mono fun n w => n ⟨e.2, by rw [e.1] at w; exact w⟩).trans ?_
  rw [one_mul, add_zero, mean_plainWith]
  exact mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun l _ => ind_mono fun n e => n ⟨d, fun _ => rfl, e⟩

/-! ## Answers on centred nonces -/
variable {r : ℝ} {k : Public} {d : Deal Γ.ρ}
theorem lists_le (near : BareNear) (s : Sane P r k d) (few : P.ids.length ≤ 2 ^ 64) (E : List Heard → Prop) :
    mean (lists g P P.bare k d) (fun l => ind (E l)) ≤ 2 * mean (each P.ids.length fun _ => centred₀ Γ.ρ k.1.2) (fun y =>
      ind (E ((List.ofFn y).filterMap (heardAt k.1.2 (pickOf P g k (muAt g.H k.pk P.M)) d.secret.1)))) + 2⁻¹ ^ 100 := by
  have := (listLaw_cpl (near Γ P g r k d (muAt g.H k.pk P.M) s) P.ids.length).mean_le' (F := fun l => ind (E l)) fun _ => ind_le_one _
  rw [listLaw_map, mean_map] at this
  exact this.trans (add_le_add (mul_le_mul_left (factor_le few) _) (error_le few))
theorem pick_fit (mu t) : ∀ c ∈ pickOf P g k mu t, Fit c := fun c hc => by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact fit_of_pick hp
theorem image_centred (mgf : CosetMgf) (s : Sane P r k d) : (centred₀ Γ.ρ k.1.2).map (fun y => cells (image k.1.2 y)) = Common.unif (Pad 11) := by
  rw [← Proof.inside_cells 0, centred₀, PMF.map_bind]
  refine congrArg _ (funext fun t => ?_)
  refine .trans ?_ (PMF.bind_const (coset Γ.ρ k.1.2 0 t) _)
  exact Witness.bind_congr_support _ _ _ fun y hy => by rw [Function.comp, Function.comp, (mgf _ s.row _ s.smooth t).1 y hy, add_zero]
theorem narrow_eq (mgf : CosetMgf) (s : Sane P r k d) (n : ℕ) : mean (each n fun _ => centred₀ Γ.ρ k.1.2) (fun y =>
    ind ¬ Varied ((List.ofFn y).filterMap (heardAt k.1.2 (pickOf P g k (muAt g.H k.pk P.M)) d.secret.1))) = fixed g (narrow #P.S k P.M n) True := by
  have one : fixed g (do steered (Γ.rules #P.S) (world Γ).hash k (muAt g.H k.pk P.M) (← sample (Common.unif (Pad 11)))) =
      (centred₀ Γ.ρ k.1.2).map fun y => pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (cells (image k.1.2 y)) := by
    rw [← Function.comp_def (pickAt g.H (Γ.rules #P.S) k _), ← PMF.map_comp, image_centred mgf s]
    exact congrArg _ (funext fun x => (reads_fixed g).steered (H := g.H) (fun _ => rfl) ..)
  symm
  rw [← mean_ind_true]
  refine (congrArg (mean · ind) (Witness.fixed_bind g (digest ..) _)).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_bind, fixed_each, one, mean_bind]
  simp only [← Subgaussian.pi_eq_each, Subgaussian.pi_map, mean_map]
  refine congrArg _ (funext fun y => (mean_pure ..).trans (ind_congr (not_congr (forall_congr' fun j => ?_))))
  rw [List.map_filterMap, ← List.sum_ofFn]
  refine iff_of_eq (congrArg _ ?_)
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filterMap_map]
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]
    simp only [Function.comp, heardAt, pickOf]
    cases pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (cells (image k.1.2 (y b))) <;> simp
end Join

end Glaze.Game.Untested.Proof
