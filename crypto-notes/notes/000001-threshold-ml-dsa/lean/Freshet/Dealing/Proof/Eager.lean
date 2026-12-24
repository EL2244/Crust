import Freshet.Dealing.Statement.Lazy
import Freshet.Dealing.Proof.Fixed
import Common.Hops.Proof.Eval
import Common.Threshold.Proof.Fixed
/-! # The lazy game with hidden values read at the deal

The eager form of the lazy game (`Dealing.Statement.Lazy`): at an honest deal it also reads the dealer's hidden points
(`hidRead`'s points for each lot, seed and the master, and the coins, whose rows' values at 0 are hidden) and the salts of
the dealer's links, and drops the answers. The lazy game reads the same points at their first use, so at every fixed
oracle the two games are one (`eager_fixed`), and so is their law under drawn oracles (`eagerChance_eq`). The eager game
stands next to the real game, which reads its dealer's values at the deal as well. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}

/-- The reads of dealer `l`'s hidden points and link salts in session `κ`, answers dropped. -/
def prefillReads (κ : Fin G.U) (l : Party G) : O G Unit := do
  let _ ← each G.Λ fun a => do let _ ← read (.draw (κ, l, a) 0); read (.list κ l 0 a)
  let _ ← (if h : 0 < G.Λ then (fun _ => ()) <$> read (.list κ l 1 ⟨0, h⟩) else pure ())
  let _ ← read (.coins κ l)
  let _ ← each G.N fun j => read (.salt κ l j)
  pure ()

/-- A step of the eager game: the lazy game's step, and after an honest party's first deal, the reads of its hidden
points. -/
def eagerAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) : (x : Ask G) → LM G (Option x.Value)
  | .deal => do
    let st ← get
    if st.s.dealt κ l then lazyAct κ a l .deal else do
      let r ← lazyAct κ a l .deal
      StateT.lift (prefillReads κ l)
      pure r
  | x => lazyAct κ a l x

/-- The eager game's host. -/
def eHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G) → LState G → O G (x.Reply × LState G)
  | .ask κ l x, st => if l ∈ G.C then pure (none, st) else (eagerAct κ a l x).run st
  | x, st => lHost a sk x st
/-- A run of the eager game. -/
def ePlay (a : Rho × Mat) (𝒜 : Adversary G) : O G (Ending G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => read (.h x); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (eHost a fun i => (k i).2) .empty
  pure ⟨a, pub, r.1, ← passes a pub r.1, r.2.s⟩
/-- **The eager game**, and the chance of an event at its end. -/
def eagerGame (𝒜 : Adversary G) : O G (Ending G) := do ePlay (← sample (unif (Rho × Mat))) 𝒜
def eagerChance (𝒜 : Adversary G) (E : Ending G → Prop) : ℝ :=
  (lazy Point.law (E <$> eagerGame 𝒜) (fun _ => none) True).toReal

/-! ## Eager and lazy are one at every fixed oracle -/
theorem noDraw_prefill (κ : Fin G.U) (l : Party G) : NoDraw (prefillReads κ l) := by
  unfold prefillReads
  refine Hop.noDraw_bind (Hop.noDraw_each fun a => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_call _) fun _ => ?_
  refine Hop.noDraw_bind ?_ fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_call _) fun _ => Hop.noDraw_pure _
  split
  · exact Hop.noDraw_map _ (Hop.noDraw_call _)
  · exact Hop.noDraw_pure _

theorem fixed_prefill (g : (z : Point G) → z.Ans) (κ : Fin G.U) (l : Party G) {β : Type} (k : Unit → O G β) :
    fixed g (prefillReads κ l >>= k) = fixed g (k ()) := by
  obtain ⟨u, hu⟩ := Threshold.Witness.fixed_noDraw (g := g) _ (noDraw_prefill κ l)
  rw [Hop.fixed_bind, hu, PMF.pure_bind]

theorem eHost_fixed (g : (z : Point G) → z.Ans) (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G)
    {γ : Type} (k : x.Reply × LState G → O G γ) :
    fixed g (eHost a sk x st >>= k) = fixed g (lHost a sk x st >>= k) := by
  cases x with
  | ask κ l y =>
    simp only [eHost, lHost]
    split
    · rfl
    · cases y with
      | deal =>
        show fixed g ((eagerAct κ a l .deal).run st >>= k) = fixed g ((lazyAct κ a l .deal).run st >>= k)
        simp only [eagerAct, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hd : st.s.dealt κ l
        · simp only [hd, if_true]
        · simp only [hd, if_false, StateT.run_bind, StateT.run_map, StateT.run_lift, bind_assoc, Hop.fixed_bind]
          congr 1
          obtain ⟨u, hu⟩ := Threshold.Witness.fixed_noDraw (g := g) _ (noDraw_prefill κ l)
          simp only [hu, PMF.pure_bind, StateT.run_pure, Hop.fixed_pure, Prod.mk.eta, PMF.bind_pure]
      | _ => rfl
  | _ => rfl

/-! ## Countable answers -/
instance countable_weights : Countable (Weights G) :=
  Function.Injective.countable (f := fun w : Weights G => (w.f, w.e)) fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
instance countable_coins : Countable (Coins G) := by
  have : Countable (Lot G → Op × (Fin G.f → Op)) := inferInstance
  have : Countable (Lot G → Fin G.f → Op) := inferInstance
  have : Countable (Lot G → Fin G.f → Share G) := inferInstance
  have : Countable (Op × (Fin G.f → Op)) := inferInstance
  have : Countable (Fin G.V → Fin 4 → Row G) := inferInstance
  have : Countable (Fin G.reps → Fq × (Fin G.f → Fq)) := inferInstance
  have : Countable (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq)) := inferInstance
  exact Function.Injective.countable (f := fun c : Coins G => (c.seed, c.opCoef, c.extra, c.master, c.rows, c.maskF, c.maskE))
    fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; subst h1 h2 h3 h4 h5 h6 h7; rfl
instance countable_gin (z : Views.GIn G.views) : Countable z.Ans := by
  cases z <;> infer_instance
instance countable_ans (z : Point G) : Countable z.Ans := by
  cases z <;> first | infer_instance | exact countable_gin _

/-! ## The eager game is the lazy game -/
/-- **At every fixed oracle, the eager game is the lazy game.** -/
theorem eager_fixed (g : (z : Point G) → z.Ans) (𝒜 : Adversary G) (E : Ending G → Prop) :
    fixed g (E <$> eagerGame 𝒜) = fixed g (E <$> lazyGame 𝒜) := by
  rw [Hop.fixed_map, Hop.fixed_map]
  refine congrArg (fun p => PMF.map E p) ?_
  show fixed g (sample (unif (Rho × Mat)) >>= fun a => ePlay a 𝒜) = fixed g (sample (unif (Rho × Mat)) >>= fun a => lPlay a 𝒜)
  rw [Hop.fixed_bind, Hop.fixed_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  unfold ePlay lPlay
  rw [Hop.fixed_bind, Hop.fixed_bind]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  exact fixed_serve_eq g (fun x s _ k' => eHost_fixed g a _ x s k') _ _ _

/-- **The eager game and the lazy game have one law.** -/
theorem eagerChance_eq (𝒜 : Adversary G) (E : Ending G → Prop) : eagerChance 𝒜 E = lazyChance 𝒜 E := by
  unfold eagerChance lazyChance
  rw [lazy_eq_of_fixed Point.law fun g => eager_fixed g 𝒜 E]
end Freshet.Dealing
