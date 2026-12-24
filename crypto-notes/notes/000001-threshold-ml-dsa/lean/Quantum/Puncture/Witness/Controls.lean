import Quantum.Puncture.Witness.Examples
import Common.Hardness
/-! # Controls on the limits, and witnesses for stops, reports and random oracles -/
noncomputable section
namespace Quantum.Puncture.Witness
open Classical Common Reset
open Textbook (M pr Pair Queries)
open scoped ENNReal

/-- With no layer the two games give 0 and 1/8, so the term for classical finds cannot be dropped. -/
def NeedsClassical : Prop := pr (Env.closed.law ((exposing false).run early.shadow ())) (· = true) = 0 ∧
  pr (Env.closed.law ((exposing true).run early.shadow ())) (· = true) = 1 / 8
/-- The exposing message meets the premises of Stops. For a set that stays it does not, and a stop there lowers the
chance of a find from 1 to 0. -/
def Stopped : Prop := let L := exposing false; let stop (_ : Fin 8 × Bool) (x : Option (Fin 8)) := x = none
  (∀ s x, s.2 = true → ¬ unexposed s x) ∧ (∀ x s, s.2 = true ∨ stop s x → Leaves (fun r => r.2.2 = true) (L.host x s)) ∧
  finds L .closed () late (fun s x => x = some s.1) none' false = 1 ∧ finds L .closed () late (fun s x => x = some s.1) stop false = 0
/-- The reporter around probe outputs the marked point with chance 1/8. -/
def Reported : Prop := let L := game Textbook.Witness.spot false Bool
  chance L .closed () (reporter L probe (fun w x => x ∈ Textbook.Witness.spot.S w) none')
    (fun r => ∃ y ∈ r, ∃ x ∈ y.1, x ∈ Textbook.Witness.spot.S y.2) = 1 / 8
/-- A layer that stores its input and makes no call, and an adversary with one classical call. -/
def store (J : Type) : Layer Unit (fun _ : Unit => Unit) Unit J (fun _ : Empty => Unit) Unit :=
  ⟨J, Empty, fun _ => Unit, fun _ => .pure (), fun j => .ret ((), j), fun _ s => .ret ((), s), fun a _ => .ret a⟩
def idle : Attacker Unit Unit (fun _ => Unit) Unit := ⟨Wit.one 1, Wit.first 1, fun _ => .ask () .ret⟩
/-- The test of a set has no price here: the watched run of an idle adversary decides any predicate of the input. -/
def FreeTest : Prop := ∀ (J : Type) (φ : J → Prop) j,
  Fits (store J) .closed idle (fun _ => true) (fun _ => true) (fun _ => true) 0 0 0 1 ∧
  finds (store J) .closed j idle (fun s _ => φ s) none' false = if φ j then 1 else 0
/-- The premise of Hidden. -/
def Unnamed {I Q α : Type} {R : Q → Type} {α' : Type} (L : Layer I R α Unit (fun _ : Empty => Unit) α') (mine : L.σ → Q → Prop)
    (μ : ℝ) : Prop := ∀ p : I → Prog Q R (Option Q),
  pr (Env.closed.law (aside L.ν (L.first () >>= fun y => (p y.1).serve L.host y.2))) (fun r => ∃ x ∈ r.1, mine r.2 x) ≤ μ
/-- The moving set meets it at μ = 1/8. If the input fixes a point of the set, it forces μ to be at least 1. -/
def Statistical : Prop := Unnamed (exposing false) unexposed (1 / 8) ∧ ∀ (I X Y α : Type) (D : Pair I X Y) (g : I → X) μ,
  (∀ w, g (D.z w) ∈ D.S w) → Unnamed (game D false α) (fun w x => x ∈ D.S w) μ → 1 ≤ μ
/-- The layer that hands each query on to the environment. -/
def pass (I α : Type) : Layer I (fun _ : Bytes => Out) α I (fun _ : Bytes => Out) α :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), fun i => .ret (i, ()), fun x s => .ask (.inl x) fun r => .ret (r, s), fun a _ => .ret a⟩
/-- A challenger's random oracle on byte strings fits below it. -/
def RandomFits : Prop := ∀ (I α : Type) (A : Attacker I Bytes (fun _ => Out) α) q d n, Queries A q d n →
  Fits (pass I α) World.rom.env A (fun _ => true) (fun _ => true) (fun _ => true) 1 q d n
def Controls : Prop := NeedsClassical ∧ Stopped ∧ Reported ∧ FreeTest ∧ Statistical ∧ RandomFits

theorem law_early (b : Bool) :
    Env.closed.law ((exposing b).run early.shadow ()) = (unif (Fin 8)).map fun w => b && decide (0 = w) := by
  simp only [Env.law, Env.closed, Env.fixed, PMF.pure_bind]
  show ((unif (Fin 8)).bind fun w => PMF.pure (((b || false) && decide ((0 : Fin 8) = w)), ())).map Prod.fst = _
  rw [PMF.map_bind]; simp only [PMF.pure_map, Bool.or_false]; rfl
theorem needsClassical : NeedsClassical := by
  unfold NeedsClassical
  rw [law_early, law_early]
  constructor
  · simp [pr]
  · have := Textbook.Witness.pr_point (0 : Fin 8)
    simp only [pr, PMF.toOuterMeasure_map_apply] at this ⊢
    have e : (fun w : Fin 8 => true && decide (0 = w)) ⁻¹' {a | a = true} = {a | a = 0} := by ext w; simp [eq_comm]
    rw [e, this]; simp
theorem stopped : Stopped := by
  refine ⟨fun s x h k => by simp [unexposed, h] at k, fun x s h => ?_, exposed.2.2.2.1, ?_⟩
  · rcases x with _ | x
    · rfl
    · exact h.resolve_right (by simp)
  · have law : Env.closed.law (aside (exposing false).ν ((watched (exposing false) late (fun s x => x = some s.1)
        (fun _ x => x = none)).shadow ())) = PMF.pure Verdict.stopped := by
      simp only [Env.law, Env.closed, Env.fixed, PMF.pure_bind, watched, Attacker.shadow, late, exposing, sample, Functor.map, Prog.bind,
        after, watch, Function.comp]
      simp [Tree.shadow, aside, Prog.serve, Functor.map, Prog.bind, lawWith, PMF.pure_map]
    exact (congrArg (pr · (· = Verdict.found false)) law).trans (by simp [Textbook.pr])
theorem reported : Reported := by
  obtain ⟨F, a, b, -⟩ := marked
  exact (reports _ _ _ _ _ _ _ _ _ _ () probe _ _ _ _ _ _ _ F _ none').trans (by rw [a, b, add_zero])
theorem freeTest : FreeTest := fun J φ j => by
  refine ⟨⟨⟨Wit.mass_first (by norm_num), fun _ => ⟨by simp, fun _ => trivial⟩⟩, fun _ _ _ => ⟨.ret (), trivial, rfl⟩,
    tabled_still fun x => x.elim⟩, ?_⟩
  unfold finds Puncture.chance
  by_cases h : φ j <;>
  simp [Env.law, Env.closed, Env.fixed, watched, Attacker.shadow, idle, store, after, watch, h, aside, Prog.serve,
    Functor.map, Prog.bind, lawWith, PMF.pure_map, Textbook.pr]
abbrev NoCall := Two (fun _ : Empty => Unit) (fun _ : Empty => Unit)
def noTable : (z : Empty ⊕ Empty) → NoCall z | .inl e => e.elim | .inr e => e.elim
theorem law_noCall {α : Type} (ν) (P : Prog (Empty ⊕ Empty) NoCall α) (T) :
    (lawWith Env.closed.answer (Prod.fst <$> P.serve (keeps ν) T) ()).map Prod.fst = fixed noTable P := by
  induction P generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw p k ih => exact (PMF.map_bind _ _ _).trans (congrArg p.bind (funext fun b => ih b T))
  | ask x k ih => rcases x with e | e <;> exact e.elim
abbrev Named : Set (Option (Option (Fin 8)) × (Fin 8 × Bool)) := {r | ∃ x ∈ r.1, unexposed r.2 x}
def wins (p : Prog (Option (Fin 8)) Reply (Option (Option (Fin 8)))) (s : Fin 8 × Bool) : ℝ≥0∞ :=
  (fixed noTable (p.serve (exposing false).host s) : PMF (Option (Option (Fin 8)) × (Fin 8 × Bool))).toOuterMeasure Named
theorem wins_draw {β : Type} (q : PMF β) (k) (s) : wins (.draw q k) s = ∑' b, q b * wins (k b) s := PMF.toOuterMeasure_bind_apply _ _ _
theorem wins_ret (a s) : wins (.ret a) s = if (a, s) ∈ Named then 1 else 0 := by
  have := PMF.toOuterMeasure_pure_apply (a, s) Named
  exact Eq.trans this (by split_ifs <;> rfl)
theorem wins_dead (p) (w) : wins p (w, true) = 0 := by
  induction p with
  | ret a => rw [wins_ret, if_neg]; simp [Named, unexposed]
  | draw q k ih => simp [wins_draw, ih]
  | ask x k ih => rcases x with _ | x <;> exact ih _
theorem wins_sum (p) : ∑ w, wins p (w, false) ≤ 1 := by
  induction p with
  | ret a =>
    simp only [wins_ret, Named, unexposed, Set.mem_ofPred_eq, true_and]
    rcases a with _ | _ | v <;> simp [Finset.sum_ite_eq]
  | draw q k ih =>
    simp only [wins_draw, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.mul_sum]
    exact (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _).trans (by simp)
  | ask x k ih =>
    rcases x with _ | x
    · exact (Finset.sum_eq_zero fun w _ => wins_dead (k w) w).le.trans zero_le_one
    · exact ih false
theorem statistical : Statistical := by
  refine ⟨fun p => ?_, fun I X Y α D g μ hg h => ?_⟩
  · have e : Env.closed.law (aside (exposing false).ν ((exposing false).first () >>= fun y => (p y.1).serve (exposing false).host y.2)) =
        (unif (Fin 8)).bind fun w => fixed noTable ((p ()).serve (exposing false).host (w, false)) :=
      (PMF.pure_bind _ _).trans (law_noCall _ _ _)
    rw [e]
    have : (((unif (Fin 8)).bind fun w => (fixed noTable ((p ()).serve (exposing false).host (w, false)) :
        PMF (Option (Option (Fin 8)) × (Fin 8 × Bool)))).toOuterMeasure Named) ≤ 1 / 8 := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
      exact (mul_le_mul_right (wins_sum (p ())) _).trans (by simp)
    exact (ENNReal.toReal_mono (by simp) this).trans (by simp)
  · refine le_trans (le_of_eq ?_) (h fun z => .ret (some (g z)))
    beta_reduce
    have e : Env.closed.law (aside (game D false α).ν ((game D false α).first () >>= fun y =>
        (Prog.ret (some (g y.1)) : Prog X (fun _ => Y) (Option X)).serve (game D false α).host y.2)) =
        D.ω.map fun w => (some (g (D.z w)), w) := by
      simp only [Env.law, Env.closed, Env.fixed, PMF.pure_bind]
      show (D.ω.bind fun w => PMF.pure ((some (g (D.z w)), w), ())).map Prod.fst = _
      rw [PMF.map_bind]; simp only [PMF.pure_map]; rfl
    rw [e]
    have k : (D.ω.map fun w => (some (g (D.z w)), w)).toOuterMeasure {a : Option X × D.Ω | ∃ x ∈ a.1, x ∈ D.S a.2} = 1 := by
      refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun r hr => ?_
      rw [PMF.support_map] at hr
      obtain ⟨w, -, rfl⟩ := hr
      exact ⟨_, rfl, hg w⟩
    exact (ENNReal.toReal_one.symm.trans (congrArg ENNReal.toReal k.symm))
theorem randomFits : RandomFits := fun _ _ _ _ _ _ h =>
  ⟨h, fun x _ _ => ⟨.ask (.inl x) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, Lifting.tabled_random (fun _ => unif Out) _⟩
theorem controls : Controls := ⟨needsClassical, stopped, reported, freeTest, statistical, randomFits⟩
end Quantum.Puncture.Witness
