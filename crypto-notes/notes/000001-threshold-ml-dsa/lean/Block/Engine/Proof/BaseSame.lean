import Block.Engine.Proof.BaseFlow
open Common Shared.Circuit Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ σ υ : Type} {exact : Bool}

def Same (exact : Bool) (p p' : PartyProg G α) : Prop :=
  ∀ (σ : Type) (h : Network G σ) (s : σ), flows exact h p s = flows exact h p' s
theorem Same.refl (p : PartyProg G α) : Same exact p p := fun _ _ _ => rfl
theorem Same.symm {p p' : PartyProg G α} (hp : Same exact p p') : Same exact p' p := fun σ h s => (hp σ h s).symm
theorem Same.trans {p p' p'' : PartyProg G α} (hp : Same exact p p') (hp' : Same exact p' p'') : Same exact p p'' :=
  fun σ h s => (hp σ h s).trans (hp' σ h s)
theorem Same.lift {p p' : PartyProg G α} (hp : Same exact p p') : Same exact (OptionT.lift p : Steps G α).run (OptionT.lift p').run :=
  fun σ h s => by rw [flows_run_lift, flows_run_lift, hp σ h s]
theorem Same.worth {p p' : Steps G α} (hp : Same exact p.run p'.run) (h : Network G σ) (s : σ) (g : α → σ → ℝ≥0∞) :
    Engine.worth exact h p s g = Engine.worth exact h p' s g := by
  unfold Engine.worth; rw [hp σ h s]
theorem Same.of_lawD {p p' : PartyProg G α} (hp : Quiet p) (hp' : Quiet p') (h : lawD exact p = lawD exact p') : Same exact p p' :=
  fun _ k s => by rw [flows_quiet k hp, flows_quiet k hp', h]
theorem Same.drop {q : PartyProg G α} (hq : Quiet q) (p : PartyProg G β) : Same exact (q >>= fun _ => p) p :=
  fun σ h s => by
    rw [flows_quiet_bind h hq, PMF.bind_const]
theorem Same.run_drop {q : PartyProg G α} (hq : Quiet q) (p : Steps G β) : Same exact (OptionT.lift q >>= fun _ => p).run p.run := by
  rw [run_lift_bind]; exact .drop hq _
theorem Same.change {q : PartyProg G α} {q' : PartyProg G β} (hq : Quiet q) (hq' : Quiet q') (f : α → β)
    (hf : (lawD exact q).map f = lawD exact q') (k : β → PartyProg G γ) : Same exact (q >>= fun x => k (f x)) (q' >>= k) :=
  fun σ h s => by
    rw [flows_quiet_bind h hq, flows_quiet_bind h hq', ← hf, PMF.bind_map]; rfl
theorem Same.run_change {q : PartyProg G α} {q' : PartyProg G β} (hq : Quiet q) (hq' : Quiet q') (f : α → β)
    (hf : (lawD exact q).map f = lawD exact q') (k : β → Steps G γ) :
    Same exact (OptionT.lift q >>= fun x => k (f x)).run (OptionT.lift q' >>= k).run := by
  rw [run_lift_bind, run_lift_bind]; exact .change hq hq' f hf fun y => (k y).run
theorem flows_serve (h : Network G σ) (k : (x : Port G) → υ → PartyProg G (x.Reply × υ)) (hk : ∀ l u, k (.draw l) u = (·, u) <$> draw l)
    (p : PartyProg G α) (u : υ) (s : σ) : flows exact h (p.serve k u) s = (flows exact (fun m w =>
      (flows exact h (k (.send m) w.1) w.2).map fun r => ((r.1.1, r.1.2, r.2) : Got G × υ × σ)) p (u, s)).map
      fun r => ((r.1, r.2.1), r.2.2) := by
  induction p generalizing u s with
  | ret v => exact (PMF.pure_map (fun r : α × υ × σ => ((r.1, r.2.1), r.2.2)) (v, u, s)).symm
  | coin n f ih => exact (congrArg (PMF.bind _) (funext fun i => ih i u s)).trans (PMF.map_bind _ _ _).symm
  | ask x f ih =>
    cases x with
    | draw l =>
      rw [serve_ask, hk, bind_map_left]
      exact (congrArg (PMF.bind _) (funext fun i => ih i u s)).trans (PMF.map_bind _ _ _).symm
    | send m =>
      rw [serve_ask, flows_bind]
      refine (congrArg (PMF.bind _) (funext fun r : (Got G × υ) × σ => ih r.1.1 r.1.2 r.2)).trans ?_
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      rw [PMF.bind_map]; rfl
def Network.logged (h : Network G σ) : Network G (Option (Log G) × σ) := fun m w => (h m w.2).map fun r =>
  ({ r.1 with coin := if m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three then m.coin.getD r.1.coin else r.1.coin },
    w.1 <|> some (r.1.body.ring, m.body.ring, r.1.rest), r.2)
theorem flows_logged (h : Network G σ) (p : Steps G α) (s : σ) :
    flows exact h (logged p) s = (flows exact h.logged p.run (none, s)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [logged, flows_serve h _ (fun _ _ => rfl)]
  congr 2
  funext m w
  rw [flows_map, flows_fly, PMF.map_comp]; rfl
theorem worth_scene_run (h : Network G σ) (D : Scene G) (j : Party G) (own : Code G) (s : σ) (g : Kept G → σ → ℝ≥0∞) :
    worth exact h (D.run j own) s g = worth exact h.logged (OptionT.lift (drawn j D.L.block) >>= own D j) (none, s)
      fun kept w => if ∃ y ∈ w.1, D.Sound y.1 y.2.1 y.2.2 kept then g kept w.2 else 0 := by
  refine (congrArg (mean · _) (flows_map h s _ _)).trans ?_
  rw [flows_logged, mean_map, mean_map]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | a, u, s'⟩ := r
  · rfl
  · simp only [Option.filter, decide_eq_true_eq, Option.elim_some]; split <;> rfl
end MoulinBlock.Engine
