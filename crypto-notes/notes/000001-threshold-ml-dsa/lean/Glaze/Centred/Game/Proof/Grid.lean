import Glaze.Centred.Game.Proof.GridRows
import Glaze.Centred.Game.Proof.Top
import Common.Tools.GaussVec
import Common.Tools.Ring
-- A copy of `Glaze.Game.Proof.Grid` for lists of rows, files and three widths.
/-! # The deal as the forger sees it is covered by the output of the map -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Gauss Common.Subgaussian Common.KeyOnly JointTest Classical Function
open Rime.Estimates.Grid (keep one_sub_add one_sub_mul)
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} (U : PieceSet ρ) {ι : Type} [Fintype ι]

/-- Columns of bare estimates and of one more integer, regrouped as pairs. -/
def pack : (Common.Vec 5 ((ι → ℤ) × ℤ)) × (Common.Vec 6 ((ι → ℤ) × ℤ)) ≃ (ι → Pair) × Pair where
  toFun x := (fun k => (fun c => (x.1 c).1 k, fun c => (x.2 c).1 k), (fun c => (x.1 c).2, fun c => (x.2 c).2))
  invFun h := (fun c => (fun k => (h.1 k).1 c, h.2.1 c), fun c => (fun k => (h.1 k).2 c, h.2.2 c))
  left_inv _ := rfl
  right_inv _ := rfl
theorem columns (p₁ p₂ : ℝ) (V₁ V₂ : ι → ℝ) :
    ((gauss₂ √p₁ √p₂).bind fun s => (indep fun k => gauss₂ √(V₁ k) √(V₂ k)).map fun z => (fun k => s + z k, s)) =
      ((each _ fun _ => Grid.joint p₁ V₁).bind fun a => (each _ fun _ => Grid.joint p₂ V₂).map (a, ·)).map pack := by
  refine PMF.ext fun ⟨y, s⟩ => ?_
  rw [map_equiv_apply, PMF.bind_apply, tsum_eq_single s fun a ha => by simp [PMF.map_apply, ha.symm], PMF.map_apply,
    tsum_eq_single (fun k => y k - s), if_pos (by simp), indep_apply]
  · refine Eq.trans ?_ (Grid.pair_apply _ _ _ _).symm
    simp only [gauss₂_eq, indep₂_apply, each_apply, Grid.joint_apply, prod_mul_distrib, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    rw [mul_mul_mul_comm, prod_comm, prod_comm (t := (univ : Finset (Fin (6 * 256))))]
  · exact fun z hz => if_neg fun h => hz (funext fun k => eq_sub_of_add_eq' (congrFun (Prod.ext_iff.1 h).1 k).symm)

/-- The open values and the key, from bare estimates and a value in place of the piece of `U`. -/
def assemble (h : (Holder U → Pair) × Pair) : PMF (Deal ρ × Pair) := (deal ρ).map fun d =>
  let s := update d.piece U 0
  let o : Deal ρ := ⟨s, fun G => if q : Holds U G then ∑ V with Disjoint V.1 G, s V + h.1 ⟨G, q⟩ else d.estimate G⟩
  (o, h.2 + o.secret)
theorem held_update (s : PieceSet ρ → Pair) (x : Pair) (G : Finset (Party ρ)) : ∑ V with Disjoint V.1 G, update s U x V =
    ∑ V with Disjoint V.1 G, update s U 0 V + if Disjoint U.1 G then x else 0 := by
  have e (V) : update s U x V = update s U 0 V + if V = U then x else 0 := by
    by_cases h : V = U <;> simp [h]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
theorem seen_deal : (deal ρ).map (fun d => ((⟨update d.piece U 0, d.estimate⟩ : Deal ρ), d.secret)) =
    ((wide ρ ρ.piece).bind fun s => (indep fun G : Holder U => wide ρ (ρ.var G.1)).map fun z => (fun G => s + z G, s)).bind (assemble U) := by
  let est (s : PieceSet ρ → Pair) (G : Finset (Party ρ)) : PMF Pair :=
    (ρ.noise G).elim (pure 0) fun _ => (∑ V with Disjoint V.1 G, s V + ·) <$> wide ρ (ρ.var G)
  have d : deal ρ = (indep fun _ => wide ρ ρ.piece).bind fun s => (indep (est s)).map fun e => ⟨s, e⟩ := rfl
  have off (s x) (G) (h : ¬ Holds U G) : est s G = est (update s U x) G := by
    cases q : ρ.noise G with
    | none => simp [est, q]
    | some a =>
      have no : ¬ Disjoint U.1 G := fun c => h ⟨c, by simp [q]⟩
      have := held_update U s (s U) G
      rw [update_eq_self] at this
      simp only [est, held_update U s x, this, if_neg no]
  have held (s x) : (indep fun G : Holder U => est (update s U x) G) = (indep fun G : Holder U => wide ρ (ρ.var G.1)).map
      fun z G => ∑ V with Disjoint V.1 G.1, update s U 0 V + (x + z G) := by
    rw [indep_eq_pi, indep_eq_pi, ← pi_map _ fun (G : Holder U) z => ∑ V with Disjoint V.1 G.1, update s U 0 V + (x + z)]
    refine congrArg _ (funext fun G => ?_)
    obtain ⟨a, q⟩ := Option.isSome_iff_exists.1 G.2.2
    simp only [est, q, held_update U s x, if_pos G.2.1, add_assoc, Option.elim_some, PMF.monad_map_eq_map]
  simp only [assemble, d, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
  conv_lhs => rw [indep_update _ U]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => ?_)
  rw [indep_again _ (est s) (Holds U) (off s x), held]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, comp_def, update_idem]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun z => congrArg _ (funext fun e => congrArg _ (Prod.ext rfl ?_)))
  simpa using Deal.secret_split ⟨update s U x, _⟩ U

/-- The open values and the key that the map gives on a real instance. -/
def mappedDeal : PMF (Deal ρ × Pair) :=
  (onGrid (ρ.grid.1, ρ.grid.2)).bind fun x => (toOpen U x.1).map fun o => (o.1, x.2 + o.2)
theorem mappedDeal_eq (h₁ : 0 ≤ ρ.grid.1) (h₂ : 0 ≤ ρ.grid.2) : mappedDeal U =
    (((each _ fun _ => Grid.mapped (ρ.piece ρ.width.1) (noises U ρ.width.1) (ρ.width.1 ^ 2 / ρ.budget ρ.width.1)
        (ρ.width.1 ^ 2 / ρ.budget ρ.width.1 - ρ.grid.1 ^ 2)).bind fun a =>
      (each _ fun _ => Grid.mapped (ρ.piece ρ.width.2) (noises U ρ.width.2) (ρ.width.2 ^ 2 / ρ.budget ρ.width.2)
        (ρ.width.2 ^ 2 / ρ.budget ρ.width.2 - ρ.grid.2 ^ 2)).map (a, ·)).map pack).bind (assemble U) := by
  have one {m : ℕ} {x : ℚ} {σ : ℝ} (hσ : 0 ≤ σ) :
      each m (fun _ => Grid.mapped (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2)) =
      (each m fun _ => gauss (64 * σ)).bind fun e => (each m fun c => kept U x σ (e c % 64)).map
        fun a c => ((a c).1, e c / 64 + (a c).2) := by
    have r : √(4096 : ℝ) = 64 := by rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have k (r) : Grid.kept (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) r = kept U x σ r := by
      rw [Grid.kept, ← trial_eq U]; rfl
    simp only [← pi_eq_each, Grid.mapped, k, sub_sub_cancel, root _ hσ, r, pi_bind, pi_map]
  have t (r : Pair) : toOpen U r = (each _ fun i => kept U ρ.width.1 ρ.grid.1 (r.1 i)).bind fun a =>
    (each _ fun i => kept U ρ.width.2 ρ.grid.2 (r.2 i)).bind fun b => assemble U (pack (a, b)) := rfl
  have g (a b : ℝ) : gauss₂ a b = (each _ fun _ => gauss a).bind fun x => (each _ fun _ => gauss b).map (x, ·) := rfl
  rw [one (x := ρ.width.1) (by exact_mod_cast h₁), one (x := ρ.width.2) (by exact_mod_cast h₂)]
  simp only [mappedDeal, onGrid, t, g, PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def]
  refine congrArg _ (funext fun e₁ => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e₂ => congrArg _ (funext fun b => ?_)))
  simp only [assemble, PMF.map_comp, comp_def, ← add_assoc]
  rfl

theorem covers {Γ : Setting} (U : PieceSet Γ.ρ) (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N) :
    RatioLe (.ofReal (1 + 2⁻¹ ^ 16)) (shownDeal U) (mappedDeal U) := by
  obtain ⟨f₁, f₂⟩ := rows_fine _ row lt
  have n := card_holder U row
  have ratio {α : Type} {p p' : PMF α} {L : ℝ} {k : ℝ≥0∞} (m : ℕ) (h0 : 0 ≤ L) (h1 : m * L < 1) (hk : .ofReal (1 - L) ≤ k)
      (h : ∀ x, k * p x ≤ p' x) : RatioLe (.ofReal (1 - m * L)⁻¹) (each m fun _ => p) (each m fun _ => p') := fun x => by
    have pos := sub_pos.2 h1
    rw [ENNReal.ofReal_inv_of_pos pos, ← ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 pos).ne' ENNReal.ofReal_ne_top, each_apply,
      each_apply]
    refine (mul_le_mul_left ((one_sub_mul h0 m).trans (pow_le_pow_left' hk m)) _).trans ?_
    rw [← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun c _ => h _
  have a := ratio (5 * 256) (by positivity) (by norm_num) (keep_ge (delta_small.1.trans_eq' (by norm_num)) n)
    (Grid.covers_one (f₁.facts U row (by simp)))
  have b := ratio (6 * 256) (by positivity) (by norm_num) (keep_ge (delta_small.2.trans_eq' (by norm_num)) n)
    (Grid.covers_one (f₂.facts U row (by simp)))
  have shown := seen_deal U
  simp only [wide] at shown
  rw [columns] at shown
  rw [mappedDeal_eq U (le_trans (by norm_num) f₁.2.1) (le_trans (by norm_num) f₂.2.1), shownDeal, keyed, PMF.map_comp]
  refine shown ▸ (((a.bind fun _ _ => b.map _).map _).bind_left _).mono ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem keyOnly_le {K : Type} {δ δ' : PMF (K × Pair)} {F : ℝ} (hF : 0 ≤ F) (h : RatioLe (.ofReal F) δ δ')
    (B : K → Public → P (Bytes × Sig)) : keyOnly δ B ≤ F * keyOnly δ' B :=
  (RatioLe.bind_right _ fun _ _ => h.bind_left _).apply_toReal_le hF True

theorem decides_shift {K K' : Type} (δ : PMF (K' × Pair)) (f : K' → PMF (K × Pair)) (D : K → Rho × Mat → Common.Vec 6 Fq → P Prop) :
    decides (δ.bind fun x => (f x.1).map fun o => (o.1, x.2 + o.2)) D =
      decides δ fun r a b => (do let o ← sample (f r); D o.1 a (b + image a.2 o.2) : P Prop) := by
  have e {K : Type} (δ : PMF (K × Pair)) (D : K → Rho × Mat → Common.Vec 6 Fq → P Prop) : decides δ D =
      (((Common.unif _).bind fun a => δ.bind fun d => law (D d.1 a (image a.2 d.2)) fun _ => none) True).toReal -
      (((Common.unif _).bind fun a => δ.bind fun d => (Common.unif _).bind fun t => law (D d.1 a t) fun _ => none) True).toReal := rfl
  have draw {α : Type} (p : PMF α) (k : α → P Prop) (T) : law (sample p >>= k) T = p.bind fun a => law (k a) T := rfl
  have shift (a : Rho × Mat) (r : K') : ((f r).bind fun o => (Common.unif _).bind fun t => law (D o.1 a t) fun _ => none) =
      (Common.unif _).bind fun b => (f r).bind fun o => law (D o.1 a (b + image a.2 o.2)) fun _ => none := by
    rw [PMF.bind_comm (Common.unif _)]
    refine congrArg _ (funext fun o => ?_)
    conv_lhs => rw [← unif_map_add (image a.2 o.2), PMF.bind_map]
    simp only [comp_def, add_comm]
  simp only [e, draw, PMF.bind_bind, PMF.bind_map, comp_def, image_add, shift]

theorem toGrid_of (top : ToKeyOnly) (ends : Ends) : ToGrid := by
  intro Γ n C U j A fit sub cnt lt σ B
  refine (top Γ n C U j A fit sub cnt).trans (Numbers.bound_mono fit _ (keyOnly_nonneg _ _)
    ((keyOnly_le (by positivity) (covers U fit.row lt) B).trans (mul_le_mul_of_nonneg_left (((ends _ B).1 _).trans_eq ?_) (by positivity))))
  refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis65 (solving known B)) ?_)
  rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl
theorem toLattices_of (top : ToKeyOnly) (ends : Ends) : ToLattices := by
  intro Γ n C U j A fit sub cnt e
  obtain ⟨split, shift⟩ := ends _ (forger n C U j A)
  refine (top Γ n C U j A fit sub cnt).trans (Numbers.bound_mono fit _ (keyOnly_nonneg _ _) ((split _).trans_eq ?_))
  rw [← shift _ _ Deal.secret, ← shown_full U fit.row e]

end Glaze.Game
