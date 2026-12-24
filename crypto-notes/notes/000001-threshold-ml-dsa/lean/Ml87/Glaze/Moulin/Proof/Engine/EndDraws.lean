import Ml87.Glaze.Moulin.Proof.Engine.EndLaw
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.EndThrough
-- A copy of `Moulin.Proof.Engine.EndDraws`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {κ : Dist → ℝ≥0∞} {m : Bool} {b b' : ℝ≥0∞}

theorem Rel.more {p p' : Mid F α} (hp : Rel κ m (fun _ _ => True) b p p') (h : b ≤ b') :
    Rel κ m (fun _ _ => True) b' p p' := by
  induction hp generalizing b' with
  | ret _ => exact .ret trivial
  | coin _ ih => exact .coin fun i => ih i h
  | same hx _ ih => exact .same hx fun r => ih r h
  | paid hb hk _ => exact .paid (hb.trans h) hk
theorem quiet_all (p : Mid F α) : Quiet κ false p := fun b => by
  induction p with
  | ret a => exact .ret rfl
  | coin n k ih => exact .coin ih
  | ask x k ih => exact .same (by cases x <;> simp [Free]) ih
variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop)
def hits (y : (α × World G) × U.σ) : ℝ≥0∞ := if event y.1.1 y.2 then 1 else 0
theorem hits_le (y : (α × World G) × U.σ) : hits U event y ≤ 1 := by unfold hits; split <;> simp
def after (μ : Crs G → Trapdoor G → Mode F) (s : Crs G) (k : F.I) : Mid F (α × World G) :=
  trapdoor >>= fun π => runs ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k
def chanceBy (δ : Bool → Dist → PMF ℤ) (ent : Bool) (μ : Crs G → Trapdoor G → Mode F) : ℝ≥0∞ :=
  mean (stringP G) fun s => pays U H δ ent (after ρ 𝒜 μ s) (hits U event)
theorem chanceBy_le (δ ent μ) : chanceBy H ρ 𝒜 U event δ ent μ ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (hits_le U event)
theorem planted_eq (μ : Crs G → Trapdoor G → Mode F) :
    planted H ρ 𝒜 U event μ = (chanceBy H ρ 𝒜 U event (fun e l => l.pmf e) true μ).toReal := by
  unfold planted PrM chanceBy
  rw [lawM_true, lawM_string]
  congr 2; funext s
  exact (lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans (mean_play U _ _)

theorem draws_of (hc : Counts) (hb : Built) : Draws := by
  intro G F α H ρ 𝒜 U event _ i
  have rel (s : Crs G) (k : F.I) : Rel price false (fun _ _ => True) (.ofReal (2 ^ (-75.791 : ℝ)))
      (after ρ 𝒜 (fun s π => hybrid ρ s π i none false) s k)
      (after ρ 𝒜 (fun s π => hybrid ρ s π i (some fun D => D.party) false) s k) := by
    refine (quiet_all trapdoor _).bind fun π b h => ?_
    have e (s : Crs G) : hybrid (F := F) ρ s π i (some fun D => D.party) false =
        { hybrid ρ s π i none false with exact := fun c => c < i ∨ c = i } := by
      simp only [hybrid, Option.isSome_some, and_true, Option.filter_none, Option.getD_none]
      congr 1; funext c; by_cases c = i <;> simp [Option.filter, *]
    beta_reduce; rw [e]
    refine (through price false G F α ρ _ (hybrid ρ _ π i none false) (fun c => c < i ∨ c = i) {i} (total price) 𝒜 k
      (fun c _ => ?_) (fun _ _ _ _ _ => quiet_all _) fun c t j => hc price G _ j).more (by simpa [h] using hb.2)
    by_cases c = i <;> simp [hybrid, *]
  rw [gameAt, gameAt, planted_eq, planted_eq, ← ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (chanceBy_le ..))) ?_
  unfold chanceBy pays
  rw [← mean_mul]; refine mean_mono _ fun s _ => ?_
  rw [← mean_mul]; refine mean_mono _ fun r _ => ?_
  have := (rel s r.1).factor (H := H) (U := U) (δ := fun e l => l.pmf e) hb.1 ENNReal.ofReal_ne_top r.2 (hits U event)
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

theorem map_two {A B C D : Type} (p : Mid F A) (q : Mid F B) (k : A → B → Mid F (C × D)) :
    (p >>= fun s => q >>= fun π => Prod.fst <$> k s π) = p >>= fun s => Prod.fst <$> (q >>= k s) := by
  simp only [map_bind]
theorem boxed_of (ν : PMF (Crs G)) (δ) (P : F.I → Mid F α) (A : Crs G → F.I → Mid F (α × World G))
    (h : ∀ i u (g : α × U.σ → ℝ≥0∞), mean (distM H ((P i).serve (shut U) u)) g =
      mean ν fun s => mean (ev (top H U δ false) (A s i) u) fun r => g (r.1.1, r.2)) :
    distM H (do let (i, w) ← U.init; let (f, w) ← (P i).serve (shut U) w; pure (decide (event f w))) true =
      mean ν fun s => pays U H δ false (A s) (hits U event) := by
  unfold pays
  rw [mean_comm, lawM_true]
  refine congrArg (mean _) (funext fun ⟨i, w⟩ => ?_)
  exact (lawM_decide ((P i).serve (shut U) w) fun y : α × U.σ => event y.1 y.2).trans (h _ _ _)
theorem boxedAt_eq : boxedAt H ρ 𝒜 U event =
    (chanceBy H ρ 𝒜 U event (fun e l => l.pmf e) false fun s π => hybrid ρ s π ρ.nb none false).toReal := by
  have sim (i : F.I) (u : U.σ) (g : α × U.σ → ℝ≥0∞) : mean (distM H ((sim ρ 𝒜 i).serve (shut U) u)) g = mean (stringP G) fun s =>
      mean (ev (top H U (fun e l => l.pmf e) false) (after ρ 𝒜 (fun s π => hybrid ρ s π ρ.nb none false) s i) u)
        fun r => g (r.1.1, r.2) := by
    have e : Engine.sim ρ 𝒜 i = crs >>= fun s => Prod.fst <$> after ρ 𝒜 (fun s π => hybrid ρ s π ρ.nb none false) s i := by
      unfold Engine.sim after
      exact map_two crs trapdoor fun s π => runs ρ (s.withTrapdoor π) (hybrid ρ (s.withTrapdoor π) π ρ.nb none false) 𝒜 i
    rw [lawM_shut, e, ev_bind, Has.string u, PMF.bind_map, mean_bind]
    exact congrArg (mean _) (funext fun s => by rw [Function.comp_apply, ev_map, mean_map])
  unfold boxedAt PrM chanceBy
  exact congrArg ENNReal.toReal (boxed_of H U event _ _ _ _ sim)
theorem ends : Ends := by
  intro G F α H ρ 𝒜 U event _
  rw [gameAt, planted_eq, boxedAt_eq]
  unfold chanceBy pays after
  refine congrArg _ (congrArg _ (funext fun s => congrArg _ (funext fun r => congrArg (mean · _) ?_)))
  rw [ev_bind, ev_bind, Has.plant U _ _ _, Has.plant U _ _ _, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun π => ?_)
  refine (through 0 true G F α ρ _ (hybrid ρ _ π ρ.nb none false)
    (hybrid (F := F) ρ (s.withTrapdoor π) π ρ.nb none false).exact (range ρ.nb) ⊤ 𝒜 r.1 (fun c hc => ?_)
    (fun u c a v hc => ?_) fun c t j => le_top).shut r.2
  · simp [hybrid, hc]
  · simp only [hybrid, hc, true_or, if_true, World.finalCall]
    split
    · split
      exacts [.inTop _, .pure _]
    · exact .pure _
end Moulin.Engine.End
