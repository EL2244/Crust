import Ml87.Glaze.Game.Proof.Untested.PoolHear
-- A copy of `Glaze.Game.Proof.Untested.Pool` at the constants of ML-DSA-87.
/-! # One pool has the distribution of the draws -/
noncomputable section
namespace Glaze.Game.Untested.Proof.OnePool
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {κ : Duties} {P : Probe Γ} {g : Table Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32}

theorem rows_few : ∀ ρ ∈ rows, 1 * ρ.K < 2 ^ 16 := by decide +kernel
theorem fixed_steered (x : Pad 11) (mu : Bytes) {β : Type} (f : Option Pick → (world Γ).Prog β) :
    fixed g (steered (Γ.rules #P.S) (world Γ).hash k mu x >>= f) = fixed g (f (pickAt g.H (Γ.rules #P.S) k mu x)) := by
  exact (Witness.fixed_bind g _ _).trans ((congrArg (PMF.bind · _)
    ((reads_fixed g).steered (H := g.H) (hash := (world Γ).hash) (fun _ => rfl) (Γ.rules #P.S) k mu x)).trans (PMF.pure_bind _ _))
/-- One turn of `bareTwice`. -/
theorem fixed_turn (δ : Pad 11) (e : Run.Listed) (t : Twist Γ.R) (E : ℤ) (y : Drawn) : fixed g (show (world Γ).Prog (Option Chal) from do
      let some p ← steered (Γ.rules #P.S) (world Γ).hash k (muAt g.H k.pk P.M) (cells (image k.1.2 y.2) + δ) | pure none
      let θ ← sample (scored Γ.ρ (Γ.Δ.rest d P.S P.i) e.1.κ y.1.2 p.c)
      pure (if Γ.ρ.InWindow (E + θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ) ∧ e.1.Proves Γ.ρ t p.c y.1.1 θ then some p.c else none)) =
    (scoreFor P g k d δ e y).map fun θ => (result ⟨True, True, False⟩ P g k d δ e t E y θ).map (·.1) := by
  refine (fixed_steered _ _ _).trans ?_
  simp only [scoreFor, result]
  change fixed g (match pickFor P g k δ y with | some p => _ | _ => _) = _
  cases pickFor P g k δ y with
  | none => exact (PMF.pure_map (fun _ : ℤ => (none : Option Chal)) 0).symm
  | some p =>
    refine congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_)
    simp only [Option.bind_some, true_imp_iff, apply_ite (Option.map _), Option.map_some, Option.map_none, add_sub_assoc, Int.cast_add]
theorem result_some {δ e t E y θ h} (e' : result κ P g k d δ e t E y θ = some h) : h.2 = modq y.2.1 + scale h.1 (modq d.secret.1) := by
  obtain ⟨p, -, e'⟩ := Option.bind_eq_some_iff.1 e'
  split_ifs at e'
  cases e'; rfl
theorem result_free (drop : ¬ (κ.window ∧ κ.proofs)) (δ e t E y θ) : result κ P g k d δ e t E y θ = (pickFor P g k δ y).bind fun p =>
    if e.1.Proves Γ.ρ t p.c y.1.1 θ then some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none :=
  congrArg _ (funext fun _ => if_congr (and_iff_right fun a b => (drop ⟨a, b⟩).elim) rfl rfl)

theorem _root_.Glaze.Game.Untested.Proof.askGives : AskGives := by
  intro κ Γ Qa Qs P drop row ⟨size, ls, mem, other, _, _, _, _, same⟩ g k d K st id w hst fresh
  refine (prepare_law (G := fun e t E y => (scoreFor P g k d 0 e y).map (result κ P g k d 0 e t E y)) size same ls mem (rows_few _ row)
    (fun Q pl sd y w a dr t => (Cpl.map_eq ((hear_cpl row size same mem other hst pl 0 (.inl a) dr t).imp fun _ _ e => e.1))) fresh).trans ?_
  refine congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun t => ?_))
  simp only [funext (result_free drop _ _ _ _ _), PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  refine .trans ?_ (fixed_steered _ _ _).symm
  simp only [scoreFor, pickFor, add_zero]
  cases pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (cells (image k.1.2 y.2)) with
  | none => split_ifs; exacts [PMF.pure_map _ _, rfl]
  | some p =>
    split_ifs with fit
    · refine congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_)
      exact if_congr (and_iff_right fit).symm rfl rfl
    · refine .trans (PMF.bind_const _ _).symm (congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_))
      exact (if_neg fun h => fit h.1).symm

theorem _root_.Glaze.Game.Untested.Proof.twiceGives : TwiceGives := by
  intro Γ Qa Qs P δ row ⟨size, ls, mem, other, _, _, _, _, same⟩ g k d K st id w hst fresh
  let res := result ⟨True, True, False⟩ P g k d
  refine (prepare_law (rest := fun cm => do pure ((← P.hear _ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id 0 cm) -
      (← P.hear _ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id δ cm)))
    (G := fun e t E y => (scoreFor P g k d 0 e y).bind fun θ => (scoreFor P g k d δ e y).map fun θ' =>
      (res 0 e t E y θ).bind fun h => (res δ e t E y θ').map (h - ·)) size same ls mem (rows_few _ row) (fun Q pl sd y w a dr t => ?_) fresh).trans ?_
  · rw [run_seq, PMF.map_bind]
    refine Cpl.eq ((hear_cpl row size same mem other hst pl 0 (.inl a) dr t).bind ?_)
    rintro ⟨o, w⟩ θ ⟨e, next⟩
    refine Coupled.of_eq ?_
    simp only [res, ← e]
    cases o with
    | none => exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
    | some h =>
      obtain ⟨a, dr, t⟩ := next (by simp)
      rw [Option.elim_some, run_seq, PMF.map_bind]
      refine Cpl.eq ((hear_cpl row size same mem other hst pl δ (.inr ⟨not_false, a⟩) dr t).bind ?_)
      rintro ⟨o', w'⟩ θ' ⟨e', -⟩
      refine Coupled.of_eq ?_
      simp only [Function.comp, ← e']
      cases o' <;> exact PMF.pure_map _ _
  refine congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun t => congrArg (PMF.bind _) (funext fun E =>
    congrArg (PMF.bind _) (funext fun y => ?_))))
  refine .trans ?_ ((Witness.fixed_bind g _ _).trans (congrArg₂ PMF.bind (fixed_turn 0 (e P.n) t E.1 y) (funext fun c =>
    (Witness.fixed_bind g _ _).trans (congrArg (PMF.bind · _) (fixed_turn δ (e P.n) t E.1 y))))).symm
  simp only [PMF.bind_map, Function.comp_def]
  split_ifs with fit
  · refine congrArg (PMF.bind _) (funext fun θ => congrArg (PMF.bind _) (funext fun θ' => congrArg PMF.pure ?_))
    simp only [res]
    cases e₁ : result ⟨True, True, False⟩ P g k d 0 (e P.n) t E.1 y θ with
    | none => rfl
    | some h =>
      cases e₂ : result ⟨True, True, False⟩ P g k d δ (e P.n) t E.1 y θ' with
      | none => rfl
      | some h' =>
        refine congrArg some (Prod.ext rfl ?_)
        change h.2 - h'.2 = scale (h.1 - h'.1) _
        rw [result_some e₁, result_some e₂, sub_scale, add_sub_add_left_eq_sub]
  · exact ((congrArg (PMF.bind _) (funext fun _ => PMF.bind_const _ _)).trans (PMF.bind_const _ _)).symm

end Glaze.Game.Untested.Proof.OnePool
