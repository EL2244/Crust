import MoulinTables.Proof.Engine.Layer.Shield
import MoulinTables.Proof.Engine.Opened.Late

/-! # The late world behind the layer as one host -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Layer
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Step
open scoped ENNReal
variable {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) (M : G.Program → G.Matching) (x₀ : V.S.Other) (S : Finset G.H) {α : Type}

/-- The draws that stand through a run. -/
abbrev Draws := (G.Dg → G.Sets → G.Stream) × (V.P.Dg → V.S.short.Fn) × V.S.long.Streams
def whole (c : V.Call) (v : Draws V × Below V) : Prog G.Hash (Hash.Ans G) (c.Ans V.O.Ans × Draws V × Below V) :=
  (fun r => (r.1, v.1, r.2)) <$> deep V X M v.1.1 v.1.2.1 v.1.2.2 c v.2
def starts : PMF (Draws V × Below V) := (unif (G.Dg → G.Sets → G.Stream)).bind fun k => (first V.S V.O.simulator).bind fun u =>
  (unif (G.Dg → G.Stream)).map fun t => ((k, u.1, u.2.1), (u.2.2.1, u.2.2.2, fun _ => none), opening t)
/-- The host. -/
def world : Env V.Call (Outer.Ans V.O.Ans) :=
  ⟨(Draws V × Below V) × G.oracle.σ, (starts V).bind fun v => G.oracle.start.map (v, ·), under G.oracle.answer (whole V X M)⟩
/-- A run on fixed draws. -/
def run (θ : Draws V) (s : Below V) (A : V.Game α) : PMF α := G.oracle.law (Prod.fst <$> A.serve (deep V X M θ.1 θ.2.1 θ.2.2) s)
theorem serve_whole (A : V.Game α) (θ : Draws V) (s) : A.serve (whole V X M) (θ, s) = (fun r => (r.1, θ, r.2)) <$> A.serve (deep V X M θ.1 θ.2.1 θ.2.2) s :=
  (serve_abs (h := deep V X M θ.1 θ.2.1 θ.2.2) (h' := whole V X M) (θ, ·) (fun _ _ => rfl) A s).symm
theorem world_law (A : V.Game α) : (world V X M).law A = (starts V).bind fun v => run V X M v.1 v.2 A := by
  have e (v : Draws V × Below V) : run V X M v.1 v.2 A = (G.oracle.served (whole V X M) v).law A := by
    rw [← Env.law_serve, run, serve_whole, Functor.map_map]
  simp only [e]
  exact PMF.bind_bind ..
theorem late_eq (A : V.Game Prop) : late X M (opened V.T X V.I M V.O.opens V.O.simulator A) = ((world V X M).law A True).toReal := by
  rw [late, world_law, starts, PMF.bind_bind]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun k => ?_))
  rw [opened_eq, via_bind, via_sample, Env.law_sample_seq, PMF.bind_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [Steps.func_law, PMF.bind_map]
  refine congrArg _ (funext fun t => congrArg _ ?_)
  rw [serve_via, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  rfl
/-- A uniform table under the label leaves the hidden streams uniform. -/
theorem mean_mix (φ : V.S.long.Streams → ℝ≥0∞) :
    (mean (unif (G.KeyName → V.S.long.Out x₀)) fun κ => mean (unif V.S.long.Streams) fun g => φ (mix V x₀ g κ)) = mean (unif V.S.long.Streams) φ := by
  let f (y : (G.KeyName → V.S.long.Out x₀) × V.S.long.Streams) : (G.KeyName → V.S.long.Out x₀) × V.S.long.Streams :=
    (fun a => if a ∈ hiddenKeys {G.plus} then y.2 (.inr (a, x₀)) else y.1 a, mix V x₀ y.2 y.1)
  have inv : Involutive f := by
    rintro ⟨κ, g⟩
    refine Prod.ext (funext fun a => ?_) (funext fun l => ?_)
    · by_cases c : a ∈ hiddenKeys {G.plus} <;> simp [f, mix, c]
    · rcases l with u | ⟨a, x⟩
      · rfl
      · by_cases c : x₀ = x ∧ a ∈ hiddenKeys {G.plus}
        · obtain ⟨rfl, c⟩ := c; simp [f, mix, c]
        · simp only [f, mix, dif_neg c]
  have := mean_unif_equiv inv.toPerm fun y => φ y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_const, Involutive.coe_toPerm, f] using this

theorem shields : Shields := by
  intro G _ V X M x₀ S hX
  refine ⟨world V X M, fun A => (late_eq V X M A).trans (congrArg ENNReal.toReal ?_)⟩
  simp only [world_law, ← mean_ind_true, starts, first, mean_bind, mean_map, mean_bind', mean_pure']
  refine ((mean_comm ..).trans (mean_congr _ fun k _ => (mean_comm ..).trans (mean_congr _ fun F _ => Eq.symm ?_))).symm
  rw [← mean_mix V x₀]
  refine mean_congr _ fun κ _ => mean_congr _ fun g _ => mean_congr _ fun z _ => mean_congr _ fun t _ => ?_
  have d : Drew S ∅ (opening t) := ⟨fun _ h => absurd rfl h, fun _ _ h => by simp [opening] at h, fun _ _ h => False.elim h⟩
  exact congrArg (fun x => mean (G.oracle.law x) ind) (run_shielded V X M x₀ S k F g κ hX A (s := (_, opening t)) d).symm

end MoulinTables.Layer
