import Refine.Nunatak.Proof.Keygen.Linked.Step
/-! # The game on the public calls, over links that are bound to their run -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)
open Game (Move)

theorem returns_of (b : Keygen.Bound) : Returns := fun W B C T Yb F c keys A p k => by
  have never {α : Type} (q : world.Prog α) : Leaves (fun _ => ¬ False) q := by
    induction q with
    | ret a => exact id
    | draw l k ih => exact ih
    | ask x k ih => exact ih
  have := (twin_nest (steps_of b W B C T Yb F c keys p k) A Inv.start).eq (fun _ => ()) (E := (·.2.broke = true)) (E' := fun _ => False)
    fun _ _ r => by simp [r.2.1]
  refine (Game.world_pr _ _).trans ((congrArg ENNReal.toReal ((congrArg (· True) this).trans ?_)).trans ENNReal.toReal_zero)
  exact Game.fixed_never (S := world.R) _ (never _)
theorem same_of (b : Keygen.Bound) : Same := fun W B C Yb F c keys A k => by
  unfold chance Game.chance
  rw [Game.mean_eq, Game.mean_eq]
  refine congrArg _ (MeasureTheory.lintegral_congr_ae (Game.points.mono fun T p => congrArg (fun l : PMF Prop => l True) ?_))
  have := (twin_nest (steps_of b W B C T Yb F c keys p k) A Inv.start).eq (fun _ => ()) (E := (·.1)) (E' := (·.1.1)) fun _ _ r => r.1
  refine this.trans (congrArg _ ?_)
  unfold Game.play stripped
  rw [serve_map]
  erw [Functor.map_map]
theorem strip_calls {B : Hashes} {Yb : Type} (c keys) {u : Move B Yb → Bool}
    (h : ∀ k i a b a' b', u (.deliver k i a' b') = u (.deliver k i a b)) (m : Move B Yb) (N) :
    (strip c keys m N).Calls u (1 * (u m).toNat) := by
  rw [one_mul]
  cases m with
  | start ρ => exact .bind_le (.call _) (fun _ => .pure _ 0) le_rfl
  | deliver k i bad honest =>
    simp only [strip]
    split
    · trivial
    · split
      · trivial
      · exact .map ((Prog.Calls.call _).mono (by rw [h k i bad honest]))
  | _ => exact .map (.call _)
theorem counted : Counted := fun B Yb c keys A n => by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩ <;>
    exact .map ((Prog.Calls.serve (strip_calls c keys fun _ _ _ _ _ _ => rfl) a []).mono (one_mul _).le)
theorem secureRead_of (s : Same) (r : Game.SecureRead) : SecureRead := fun W h B C Yr Yb _ _ _ _ rd F c keys A n d q k t e x y z => by
  have := r W h B C.toOutside Yr Yb rd F c (stripped c keys A) n d q t e ((counted B Yb c keys A n).1 x)
    ((counted B Yb c keys A d).2.1 y) ((counted B Yb c keys A q).2.2.1 z)
  dsimp only at this ⊢
  rwa [s W B C Yb _ c keys A k]

end Refine.Nunatak.Keygen.Linked
