import Graupel.Keygen.Links.Proof.Own.Plan
import Graupel.Keygen.Links.Proof.Own.Guess
/-! # From real tests on a random function of side and input to ideal tests on the store -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) {X υ : Type} {RX : X → Type} (H : Cuts J RX υ)

/-- The host low with its table left open. -/
def pipe : (y : (Later J loads F Q).Z ⊕ X ⊕ Probe (Read (Program.setup T N C R)) Key) → υ × Crossed.Sides J.plan →
    Prog (Outer J ⊕ Probe (Probed.Cell J) Key) (Two Outer.Ans (Probe.Ans Broad))
      (Two (Later J loads F Q).V (Two RX (Probe.Ans (Wide.Ans J.engine))) y × υ × Crossed.Sides J.plan)
  | .inl (.inl z), u => .ask (.inl (.inl z)) fun r => .ret (r, u)
  | .inl (.inr (.inl y)), u => let x : Bool × J.Plain := (y.1.1 = some y.1.2.2, .inr y.2)
      .ask (.inr (.inl (cell u.2 x))) fun r => .ret (r.2, u.1, mark u.2 x)
  | .inl (.inr (.inr y)), u => .ask (.inl (.inr y)) fun r => .ret (r, u)
  | .inr (.inl x), u => (fun r => (r.1.1, r.1.2, r.2)) <$> (H x u.1).serve (fun s M => pure ((), more M s)) u.2
  | .inr (.inr (.inl y)), u => .ask (.inr (.inl (cell u.2 (side y)))) fun r => .ret (r.1, u.1, mark u.2 (side y))
  | .inr (.inr (.inr y)), u => .ask (.inr (.inr (cell u.2 (side y.1), y.2))) fun r => .ret (r, u.1, mark u.2 (side y.1))
variable {loads F Q} (U : υ) (p : OpenP (Later J loads F Q) J.engine RX Prop)
def piped : Prog (Outer J ⊕ Probe (Probed.Cell J) Key) (Two Outer.Ans (Probe.Ans Broad)) Prop :=
  (fun r => r.1 ∧ ¬ r.2.2.late) <$> p.serve (pipe loads F Q H) (U, ⟨fun _ => False, fun _ => False, False⟩)
theorem apart_piped : apartChance H U (p.via (forgetO _)) =
    (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) ((piped H U p).via (forget (·.1.1.1)))) := by
  rw [apartChance, Crossed.apart, piped, serve_via, via_map, via_serve, serve_map, serve_serve_pair,
    Functor.map_map, Functor.map_map]
  erw [serve_via]
  congr 4; funext y u
  rcases y with (z | y | y) | x | y | y
  any_goals rfl
  refine (serve_call _ (Sum.inr (Sum.inl x)) u).trans ?_
  rw [pipe, via_map, via_serve, Join.beneath]
  erw [serve_via]
  rfl
theorem piped_stored : Prod.fst <$> (piped H U p).serve (ideal (·.1.1.1)) (fun _ => none) = stored H U p := by
  rw [piped, stored, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine Eq.trans ?_ (congrArg _ (serve_abs (fun u : (υ × Crossed.Sides J.plan) × (Probed.Cell J → Option Broad) => (u.1.1, u.1.2, u.2))
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (pipe loads F Q H x u.1).serve (ideal (·.1.1.1)) u.2) ?_ p ((U, _), _)))
  · rw [Functor.map_map]
  rintro ((z | y | y) | x | y | y) u
  any_goals rfl
  · simp only [pipe, low, Probed.look, Prog.serve, ideal, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  · rw [pipe, low, serve_map, Join.passed_serve (g' := fun s M => pure ((), more M s)) fun _ _ _ => rfl]
    simp only [Functor.map_map]
  · simp only [pipe, low, probe, Probed.look, Prog.serve, ideal, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
theorem tests_piped {t} (h : p.Calls (isTestO _) t) : (piped H U p).Calls (Sum.elim (fun _ => false) Sum.isRight) t := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) ?_ h _).mono (one_mul _).le)
  rintro ((z | y | y) | x | y | y) u
  all_goals first | exact ⟨le_rfl, fun _ => trivial⟩ | exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0)
    (fun _ _ => by trivial) (.none _ 0) _)
theorem first_unif {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α :=
  ext_mean fun f => by rw [mean_map, mean_unif_prod]; simp only [mean_const]
theorem tag_unif : (unif Broad).map (·.1.1.1) = unif Key := by
  rw [← first_unif (α := Key) (β := Moulin.Engine.Dealt), ← first_unif (α := Key × Moulin.Engine.Dealt) (β := EngineWire.Pad),
    ← first_unif (α := (Key × Moulin.Engine.Dealt) × EngineWire.Pad) (β := Lines), PMF.map_comp, PMF.map_comp]
  rfl
theorem card_key : (Fintype.card Key : ℝ) = 2 ^ 256 := card_cast (by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.card_fin]; exact (pow_mul 2 8 32).symm)
theorem stores : Stores := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ H U p t h => by
  rw [apart_piped, ← piped_stored, ← card_key]
  exact Probed.guesses _ _ _ _ _ _ _ _ t tag_unif (tests_piped H U p h)
end Graupel.Keygen.Links.Own
