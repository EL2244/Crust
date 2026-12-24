import MoulinMajority.Adaptive.Proof.WrapKitsHom
/-! # The kit of the game -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
universe u
variable {G : Setup} {τ : Type} (g : Oracles) (C F : Finset (Party G))

/-- Nothing moves, and each party draws its wide masks. -/
def realKit (G : Setup) (g : Oracles) : Kit G Unit := ⟨fun _ _ _ t => pure (0, t), fun _ _ _ t => pure t, fun t _ _ _ => wideLaw g t, fun _ => True⟩
theorem realKit_fine : (realKit G g).Fine g C :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
def fixOn : Hom X (On Unit) where
  f p t := (fixed g p).map (·, t)
  pure' a := funext fun _ => PMF.pure_map _ _
  bind' p k := by
    funext t
    rw [fixed_bind]
    refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    rfl
  map' k p := by
    funext t
    rw [fixed_map, on_map₂, PMF.map_comp, PMF.map_comp]
    rfl
theorem real_carried (wide : Bool → X Vals) : Carried (fixOn g) (plainHooks wide) ((realKit G g).hooks g C) := by
  refine ⟨fun p => rfl, fun a x s => funext fun t => ?_⟩
  refine (PMF.pure_map ..).trans (Eq.trans ?_ (PMF.pure_map (·, t) s).symm)
  rw [bump_nil]
theorem real_enter [Bad] (e : Entry G) (s : State G) : ((realKit G g).plus e >>= fun e => State.enter ((realKit G g).hooks g C) e s) =
    (fixOn g).f (State.enter (plainHooks fun _ => drawWideMask) e s) := by
  have h := real_carried g C fun _ => drawWideMask
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  funext u
  cases t with
  | keygen ρ =>
    simp only [State.enter, Hom.bind', Hom.map', ← h.settle, bind_map_left]
    refine (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_))
    simp only [comp, Kit.hooks, map_pure, pure_bind, Pi.single_zero, add_zero]
  | batch S key K =>
    simp only [State.enter, Hom.bind', Hom.pure', ← h.settle, pure_bind]
    refine (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans ?_)
    simp only [comp, add_zero]
  | reshare S key ρ =>
    simp only [State.enter, Hom.bind', Hom.pure', ← h.settle, pure_bind]
    refine (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans ?_)
    simp only [comp, add_zero]
theorem real_carries : letI := Bad.of F; Hom.Carries (m' := Laws ((realKit G g).live g C F)) (beneath (fixOn g) (State G))
    (mode realHooks fun _ _ _ => pure 0) ((realKit G g).liveMode g C F) := by
  letI := Bad.of F
  have h : Carried (fixOn g) realHooks ((realKit G g).hooks g C) := real_carried g C _
  constructor
  · intro w
    refine funext fun z : State G × Unit => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [ fixOn, mode, realHooks, id, fixed_map, Up.fixed_sample, PMF.map_comp]
    rfl
  · intro w a
    refine funext fun z : State G × Unit => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [ fixOn, mode, realHooks, id, fixed_map, Up.fixed_sample, PMF.map_comp]
    exact PMF.map_comp ..
  · intro t j
    refine funext fun z : State G × Unit => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [ fixOn, mode, fixed_pure, PMF.pure_map]
    rfl
  · intro w a κ
    refine funext fun z : State G × Unit => Eq.trans ?_ (beneath_f _ _ z).symm
    simp only [ fixOn, mode, map_pure, fixed_pure, PMF.pure_map]
    exact PMF.pure_map ..
  · intro e
    funext z
    exact congrArg (PMF.map _) (congrFun (real_enter g C e z.1) z.2)
  · intro x
    funext z
    exact congrArg (PMF.map _) (congrFun (h.answer x z.1) z.2)
theorem realHost_eq : realHost g = (realKit G g).host g C := by
  funext x z
  cases x with
  | fall j =>
    refine (PMF.pure_map ..).trans (congrArg _ ?_)
    split_ifs <;> rfl
  | move x =>
    refine Eq.trans ?_ (move_eq (real_carried g C fun _ => drawWideMask) z.1 (real_carries g C z.1.fallen) x z.2)
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl

/-- A further state that no step reads. -/
def beside (σ : Type) : Hom (StateT σ PMF) (StateT (σ × Unit) PMF) where
  f p z := (p z.1).map fun r => (r.1, r.2, z.2)
  pure' a := funext fun _ => PMF.pure_map _ _
  bind' p k := by
    funext z
    refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    rfl
  map' k p := by
    funext z
    rw [on_map₂, on_map₂, PMF.map_comp, PMF.map_comp]
    rfl
theorem held_carries : letI := Bad.of C; Hom.Carries (m := Laws (heldOn G g fun _ => drawWideMask)) (m' := Laws ((realKit G g).held g C))
    (beside (Held G)) (heldMode g 0) ((realKit G g).heldMode g C) := by
  letI := Bad.of C
  constructor
  · intro w
    funext z
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl
  · intro w a
    funext z
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl
  · intro t j
    funext z
    exact (PMF.pure_map (fun r : Bool × Held G => (r.1, r.2, z.2)) (_, _)).symm
  · intro w a κ
    funext z
    simp only [Kit.heldMode, heldMode, mode', beside, true_and, Nat.not_lt_zero, and_false, exists_false, if_false]
    split_ifs
    · exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : (Party G → OutputShares) × Held G => (r.1, r.2, z.2)) (0, z.1)).symm
    · exact (PMF.pure_map (fun r : (Party G → OutputShares) × Held G => (r.1, r.2, z.2)) (0, _)).symm
  · intro e
    funext z
    exact (PMF.pure_map (fun r : Response G × Held G => (r.1, r.2, z.2)) (_, _)).symm
  · intro x
    funext z
    have e := congrFun ((real_carried g C fun _ => drawWideMask).reply (add := pure) (add' := (realKit G g).plus)
      (fun e s => by rw [pure_bind]; exact real_enter g C e s) x z.1) z.2
    refine (congrArg (PMF.map _) e).trans ((PMF.map_comp ..).trans ?_)
    rw [← reply_eq]
    rfl
theorem held_worth (pay : Win → Held G → ℝ≥0∞) (B : Prog (Move G) Move.Reply Win) : letI := Bad.of C
    val ((realKit G g).static g C) (fun o y => pay o y.2.1) B (.empty, .init, ()) ≤ worth Task.plan (heldMode g 0) pay B Held.init := by
  letI := Bad.of C
  refine val_le_rel (fun (y : World G × Held G × Unit) (y' : World G × Held G) => y' = (y.1, y.2.1)) (fun o y y' e => by rw [e])
    (fun x y y' F F' e hF => ?_) B _ _ rfl
  subst e
  have e := congrFun ((held_carries g C).answer Task.plan x y.1) y.2
  refine le_of_eq_of_le (congrArg (fun p => avg (PMF.map _ p) F) e) ?_
  refine le_of_eq_of_le ((avg_map ..).trans (avg_map ..)) (le_of_le_of_eq ?_ (avg_map ..).symm)
  exact avg_le_avg fun r _ => hF _ _ _ rfl
end MoulinMajority.Adaptive.Wrap
