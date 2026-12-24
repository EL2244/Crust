import Ml87.Glaze.Centred.Game.Proof.Plan
import Ml87.Glaze.JointTest.Nonce.Main
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.Tools.Product
-- A copy of `Glaze.Centred.Game.Proof.Keys` at the constants of ML-DSA-87.
/-! # The key: good matrices, the rate of the check, and the deal at `T = N` -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Subgaussian JointTest Classical Function
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {ι α β : Type}

theorem indep_eq_pi [Fintype ι] (p : ι → PMF α) : indep p = pi p := PMF.ext (indep_apply p)
theorem indep_pure [Fintype ι] (x : ι → α) : indep (fun i => PMF.pure (x i)) = PMF.pure x := (indep_eq_pi _).trans (pi_pure x)
/-- The draws at the indices that meet `P` may be made again, and what was drawn there before does not matter. -/
theorem indep_again [Fintype ι] (p p' : ι → PMF α) (P : ι → Prop) [DecidablePred P] [F : Fintype {i // P i}]
    (same : ∀ i, ¬ P i → p' i = p i) : indep p = (indep p').bind fun x =>
      (indep fun i : {i // P i} => p i).map fun y i => if h : P i then y ⟨i, h⟩ else x i := by
  obtain rfl := Subsingleton.elim F (Subtype.fintype P)
  have split (q : PMF ({i // P i} → α)) (r : PMF ({i // ¬ P i} → α)) (z : ι → α) :
      (q.bind fun a => r.map fun b i => if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩) z = q (fun i => z i) * r fun i => z i := by
    have e (a : {i // P i} → α) (b : {i // ¬ P i} → α) :
        (z = fun i => if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩) ↔ a = (fun i => z i.1) ∧ b = fun i => z i.1 :=
      ⟨fun h => by subst h; exact ⟨funext fun i => by simp [i.2], funext fun i => by simp [i.2]⟩,
        fun h => by rw [h.1, h.2]; funext i; simp⟩
    rw [PMF.bind_apply, tsum_eq_single (fun i => z i.1) fun a ha => by simp [PMF.map_apply, e, ha], PMF.map_apply]
    refine congrArg _ ((tsum_eq_single (fun i : {i // ¬ P i} => z i.1) fun b hb => ?_).trans (if_pos ((e _ _).2 ⟨rfl, rfl⟩)))
    exact if_neg fun h => hb ((e (fun i => z i.1) b).1 h).2
  have whole (p : ι → PMF α) : indep p = (indep fun i : {i // P i} => p i).bind fun a => (indep fun i : {i // ¬ P i} => p i).map
      fun b i => if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩ := PMF.ext fun z => by
    rw [split, indep_apply, indep_apply, indep_apply, Fintype.prod_subtype_mul_prod_subtype P fun i => p i (z i)]
  have e (a : {i // P i} → α) (b : {i // ¬ P i} → α) : (fun (a' : {i // P i} → α) i => if h : P i then a' ⟨i, h⟩ else
      if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩) = fun a' i => if h : P i then a' ⟨i, h⟩ else b ⟨i, h⟩ :=
    funext₂ fun a' i => by split <;> rfl
  rw [whole p', funext fun i : {i // ¬ P i} => same i i.2]
  conv_lhs => rw [whole]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, e, PMF.bind_const]
  exact PMF.bind_comm ..
/-- One draw may be made again. -/
theorem indep_update [Fintype ι] [DecidableEq ι] (p : ι → PMF α) (j : ι) :
    indep p = (indep p).bind fun x => (p j).map (update x j) := by
  refine (indep_again p p (· = j) (F := Unique.fintype) fun _ _ => rfl).trans (congrArg _ (funext fun x => ?_))
  have : @indep _ _ Unique.fintype (fun i : {i // i = j} => p i) = (p j).map fun a _ => a := PMF.ext fun y => by
    rw [indep_apply, Fintype.prod_unique]
    exact (map_equiv_apply (p j) (Equiv.funUnique {i // i = j} α).symm y).symm
  rw [this, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun a => funext fun i => by simp [update_apply])

theorem Deal.secret_split (d : Deal ρ) (U : PieceSet ρ) :
    d.secret = d.piece U + (Deal.mk (update d.piece U 0) d.estimate).secret := by
  simp only [Deal.secret]
  rw [sum_update_of_mem (mem_univ U), zero_add, ← add_sub_assoc, sdiff_singleton_eq_erase, add_sum_erase _ _ (mem_univ U)]
theorem card_compl_set (U : PieceSet ρ) (h : 0 < ρ.T) (h' : ρ.T ≤ ρ.N) : #U.1ᶜ = ρ.m := by
  rw [card_compl, U.2, Fintype.card_fin, Row.m]; omega
/-- The number `T'` of signers. -/
theorem rows_signers : ∀ ρ ∈ rows, 0 < ρ.T' ∧ ρ.T' ≤ ρ.N ∧ ρ.T ≤ ρ.T' := by decide +kernel
/-- The threshold `T`. -/
theorem rows_sizes : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.N ∧
    (ρ.T = ρ.N → ρ.α = 1 ∧ ρ.α₀ = none ∧ ρ.groups = [] ∧ ρ.fixed = false ∧ 0 ≤ ρ.width.1 ∧ 0 ≤ ρ.width.2) := by decide +kernel
/-- At `T = N` the piece of `U` is drawn apart from what the forger sees. -/
theorem shown_full {Γ : Setting} (U : PieceSet Γ.ρ) (row : Γ.ρ ∈ rows) (e : Γ.ρ.T = Γ.ρ.N) :
    shownDeal U = (do let o ← (shownDeal U).map (·.1); pure (o, (← gauss₂ Γ.ρ.width.1 Γ.ρ.width.2) + o.secret)) := by
  obtain ⟨a, a₀, gs, fx, wd⟩ := (rows_sizes _ row).2.2 e
  have w : wide Γ.ρ Γ.ρ.piece = gauss₂ Γ.ρ.width.1 Γ.ρ.width.2 := by
    simp only [wide, Row.piece, Row.variance, a, fx, one_mul, Bool.false_eq_true, if_false, Rat.cast_pow]
    rw [Real.sqrt_sq (Rat.cast_nonneg.2 wd.1), Real.sqrt_sq (Rat.cast_nonneg.2 wd.2)]
  have z (G) : Γ.ρ.noise G = none := by simp [Row.noise, a₀, gs]
  have shown : shownDeal U = (indep fun _ : PieceSet Γ.ρ => gauss₂ Γ.ρ.width.1 Γ.ρ.width.2).map fun s =>
      (⟨update s U 0, 0⟩, s U + (Deal.mk (update s U 0) 0).secret) := by
    simp only [shownDeal, keyed, deal, z, w, Option.elim_none, PMF.map_comp]
    rw [show (indep fun _ : Finset (Party Γ.ρ) => (pure 0 : PMF Pair)) = PMF.pure 0 from indep_pure 0]
    change PMF.map _ (PMF.bind _ fun s => PMF.bind _ fun e => PMF.pure _) = _
    simp only [PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    exact congrArg _ (funext fun s => congrArg PMF.pure (Prod.ext rfl (Deal.secret_split _ U)))
  rw [shown, PMF.map_comp]
  conv_lhs => rw [indep_update _ U]
  change _ = PMF.bind _ fun o => PMF.bind _ fun x => PMF.pure _
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, update_idem, update_self]
  rfl

theorem keys : Keys := by
  intro Γ n U fit
  obtain ⟨h0, h1, -⟩ := rows_sizes _ fit.row
  have rate : (keyed Γ.ρ).toOuterMeasure {d | Passed Γ d} = (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} :=
    PMF.toOuterMeasure_map_apply ..
  refine ⟨?_, rate ▸ fit.dealer.rate, card_compl_set U h0 h1⟩
  · have some : (keyed Γ.ρ).toOuterMeasure {d | Passed Γ d} ≠ 0 := fun z => by
      have := fit.dealer.rate; rw [← rate, z] at this; simp at this
    have m := goodMatrices
    rw [GoodMatrices, Smoothing.Mostly] at m
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (m.trans (le_of_eq ?_)))
    · rw [mean_unif_prod]
      refine mean_le _ fun r _ => mean_mono _ fun A _ => mean_le _ fun d hd => ind_mono fun bad even => bad ⟨?_, given_passes some hd, ?_⟩
      · rwa [one_div, ← inv_pow] at even
      · obtain ⟨d', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (support_given_subset hd); rfl
    · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), one_div, ENNReal.inv_pow]; simp

end Glaze.Game
