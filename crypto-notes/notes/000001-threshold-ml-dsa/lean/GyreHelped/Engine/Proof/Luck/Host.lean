import GyreHelped.Engine.Proof.Luck.Parts
/-! # The run of the game through its host

The game runs the adversary against `answer`, with the private oracles drawn at first use (`aside`). Read as one host on the
engine's state and the table of private oracles (`host`), the run has the same law. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

theorem keeps_law {σ : Type} (g : (x : Empty) → σ → PMF (Unit × σ)) (z : Empty ⊕ Oracle p L) (T : Tab p L) (u : σ) :
    (lawWith g (keeps Oracle.law z T) u).map (fun r => (r.1.1, r.1.2)) = tabHost z T := by
  rcases z with e | z
  · exact e.elim
  · cases h : T z with
    | none =>
      simp only [keeps, tabHost, h]
      rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
      rfl
    | some v =>
      simp only [keeps, tabHost, h]
      rw [lawWith_pure, PMF.pure_map]

section
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- Programs of the host under the table: the private oracles drawn at first use, with any host below that is never called. -/
theorem tab_law {σ : Type} (g : (x : Empty) → σ → PMF (Unit × σ)) {α : Type} (q : Act p L Empty (fun _ => Unit) α)
    (T : Tab p L) (u : σ) :
    (lawWith (fun x (w : Tab p L × σ) => (lawWith g (keeps Oracle.law x w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)) q
      (T, u)).map (fun r => (r.1, r.2.1)) = lawWith tabHost q T :=
  lawWith_abs Prod.fst (fun x w => by rw [PMF.map_comp]; exact keeps_law g x w.1 w.2) q (T, u)

theorem real_law {σ : Type} (g : (x : Empty) → σ → PMF (Unit × σ)) (ω : Table p L) (𝒜 : Adversary p L) (u : σ) :
    (lawWith g (real H expandA sl 𝒜 ω) u).map Prod.fst =
      (lawWith (host H expandA sl ω) 𝒜 (State.empty, fun _ => none)).map fun r => (r.1, r.2.1) := by
  unfold real aside
  rw [lawWith_map, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  have e := lawWith_abs (h := fun (mv : Move p L) (w : State p L × (Tab p L × σ)) =>
      (lawWith (fun x (w' : Tab p L × σ) => (lawWith g (keeps Oracle.law x w'.1) w'.2).map fun r => (r.1.1, r.1.2, r.2))
        (answer H expandA sl ω mv w.1) w.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun w : State p L × (Tab p L × σ) => (w.1, w.2.1)) (h' := host H expandA sl ω)
    (fun mv w => by
      rw [PMF.map_comp]
      simp only [host]
      rw [← tab_law g (answer H expandA sl ω mv w.1) w.2.1 w.2.2, PMF.map_comp]
      rfl) 𝒜 (State.empty, (fun _ => none, u))
  rw [← e, PMF.map_comp]
  rfl

theorem law_real (ω : Table p L) (𝒜 : Adversary p L) :
    Env.closed.law (real H expandA sl 𝒜 ω) =
      (lawWith (host H expandA sl ω) 𝒜 (State.empty, fun _ => none)).map fun r => (r.1, r.2.1) :=
  (PMF.pure_bind _ _).trans (real_law H expandA sl _ ω 𝒜 _)

theorem law_play (𝒜 : Adversary p L) :
    Env.closed.law (play (Q := Empty) (R := fun _ => Unit) H expandA sl 𝒜) =
      (unif (Table p L)).bind fun ω => (lawWith (host H expandA sl ω) 𝒜 (State.empty, fun _ => none)).map
        fun r => (r.1, r.2.1, ω) := by
  unfold play
  rw [Env.law_sample_seq]
  refine congrArg _ (funext fun ω => ?_)
  refine (Env.law_map (E := Env.closed) (fun ys => (ys.1, ys.2, ω)) (real H expandA sl 𝒜 ω)).trans ?_
  rw [law_real, PMF.map_comp]
  rfl

/-- The chance of an event of the end of the game, through the host. -/
theorem pr_play (φ : State p L → Table p L → Prop) (𝒜 : Adversary p L) :
    ENNReal.ofReal ((Layer.W H expandA).Pr (do let (_, s, ω) ← play H expandA sl 𝒜; pure (φ s ω))) =
      mean (unif (Table p L)) fun ω => mean (lawWith (host H expandA sl ω) 𝒜 (State.empty, fun _ => none))
        fun r => ind (φ r.2.1 ω) := by
  have e : (do let (_, s, ω) ← play H expandA sl 𝒜; pure (φ s ω) : (Layer.W H expandA).Prog Prop) =
      (fun z => φ z.2.1 z.2.2) <$> play H expandA sl 𝒜 := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  show ENNReal.ofReal (Env.closed.Pr ((fun z => φ z.2.1 z.2.2) <$> play (Q := Empty) (R := fun _ => Unit) H expandA sl 𝒜)) = _
  rw [Env.ofReal_pr, Env.law_map, law_play, PMF.map_bind, ← mean_ind_true, mean_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [PMF.map_comp, mean_map]
  rfl
end
end GyreHelped.Engine.Luck
