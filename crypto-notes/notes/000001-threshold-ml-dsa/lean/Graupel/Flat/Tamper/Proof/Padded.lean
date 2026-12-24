import Common.Threshold.Main
import Graupel.Flat.Tamper.Proof.Outer
/-! # Flat Graupel after a choice and a change: the count on pad inputs in the game with random functions -/
noncomputable section
namespace Graupel.Flat.Tamper.Padded
open Classical Finset Function Common Common.Threshold
open Common.Hop Graupel.Proof.Text Graupel.Proof.Hops.Tool
open Graupel.Out (settle fixed_side lazy_side)
open Graupel.Flat.Tamper.Outward
open Graupel.Flat.Outside (host conf route host_via keyed_via)
variable (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
def routedWith {Z : Type} {V : Z → Type} (win : Goal (scheme F T N) (Forgery types)) (ora : (z : Oracle) → Prog Z V z.Ans)
    (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Keygen.Adversary G F T N) : Prog Z V Bool :=
  stage G F T N C ora (host F T N ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) () A >>=
    fun r => Outward.ended F T N (fun f g => (fun b => decide b) <$> (win f (conf F T N g)).via ora) false r.1 r.2
theorem with_run (win) (A : Keygen.Adversary G F T N) : (toPrfAt F T N C G win).run A () =
    aside Oracle.dist (routedWith G F T N C win (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  unfold toPrfAt
  dsimp only
  rw [replaying_eq]
  refine congrArg (aside _) ((play_stage ..).trans ?_)
  unfold routedWith
  congr 3
theorem with_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (win ora hidden A) :
    (routedWith G F T N C win ora hidden A).via r =
      routedWith G F T N C win (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  have e (p x) : (route F C ora hidden p x).via r = route F C (fun z => (ora z).via r) (fun c => (hidden c).via r) p x := by
    cases x <;> simp only [route, Hop.via_pure, keyed_via]
  simp only [routedWith, Hop.via_bind, stage_via, host_via, ended_via, Hop.via_map, e, via_twice]
theorem with_false (win) (A : Keygen.Adversary G F T N) : (prf F false).chance (fun _ => (toPrfAt F T N C G win).run A ()) =
    (lazy Cell.dist (routedWith G F T N C win Outside.cell Outside.tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, with_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, with_via]
  rfl
theorem random_padded (A : Keygen.Adversary G F T N) :
    (prf F false).chance (fun _ => (toPrfAt F T N C G (unpadded F T N)).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf G F T N C).run A ()) := by
  rw [show toPrf G F T N C = toPrfAt F T N C G (goal F T N) from rfl, with_false, with_false]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [routedWith, fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ended_le F T N g rfl ?_
  simp only [unpadded, goalOf, Hop.via_bind, Hop.via_pure]
  rw [then_map, then_map, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun v _ => ?_
  by_cases u : v ∧ ∀ l r' : Context, (model F T N).New (conf F T N r.2.2.2).log
      (fun i x => ∃ y : Mark, y.lock = l ∧ y.response = r' ∧ (conf F T N r.2.2.2).log.Released y i x) true 4 r.1
  · refine (PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_))
    exact (congrArg (PMF.pure · true) (@decide_eq_true _ (propDecidable _) ⟨u.1, fun y _ => Model.New.mono _ _ (fun c r e => ⟨y, rfl, rfl, e⟩)
      (u.2 y.lock y.response)⟩)).trans (PMF.pure_apply_self _)
  · exact le_of_eq_of_le ((congrArg (PMF.pure · true) (@decide_eq_false _ (propDecidable _) u)).trans (PMF.pure_apply_of_ne false true nofun)) zero_le
theorem random_count : Keygen.RandomCount := fun G _ F T N C A => ⟨rfl, random_padded G F T N C A⟩
end Graupel.Flat.Tamper.Padded
