import MoulinUnaided.Carries.Proof.Engine.EndCountMember
import MoulinUnaided.Carries.Proof.Engine.EndThrough
import MoulinUnaided.Carries.Proof.Shared.Plan
import MoulinUnaided.Proof.Shared.EndDraws
open _root_.Common Moulin.Base Moulin.Engine Moulin.Engine.End
noncomputable section
namespace MoulinUnaided.Engine.Shared.End
open Classical Finset
open Moulin.Engine.End
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {κ : Moulin.Engine.Dist → ℝ≥0∞} {m : Bool} {b B : ℝ≥0∞} {paid : Finset ℕ}

theorem move_relC {ρ : Rules G} (s : Crs G) {μ : Mode F} {exact : ℕ → Bool} {w : World G}
    (hf : Flags m paid ρ μ exact) (hg : ∀ u c a v, c < ρ.nb → Quiet κ m (μ.pass u c a v))
    (hB : ∀ s c t j, cost κ (drawn j) + ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run ≤ B) (hw : Funded κ paid B ρ w b)
    (x : Move F) : End.Rel κ m (fun r b' => Funded κ paid B ρ r.2 b') b (Moulin.Engine.answerC ρ s μ x w)
      (Moulin.Engine.answerC ρ s { μ with exact := exact } x w) := by
  cases x with
  | start j t => exact start_relC hf (hB _) hw j t
  | reply c r held off => exact reply_relC hf hw c r held off
  | look => exact .ret hw
  | base x =>
    simp only [Moulin.Engine.answerC, Moulin.Engine.answer]; split
    · exact (Quiet.call (x := .base x) trivial b).map fun _ _ h => h ▸ hw
    · exact .ret hw
  | audit c =>
    refine .ret ?_
    rcases h : w.runs[c]?.filter (·.kept.isNone) with _ | a <;> simp only [h, Option.elim]
    · exact hw
    · exact ⟨by simpa using hw.1,
        (owed_drop (List.getElem?_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).1 a).trans hw.2⟩
  | coin e d =>
    simp only [Moulin.Engine.answerC, Moulin.Engine.answer]; split
    · split
      · exact (four_rel w d).map fun y b' ⟨h1, h2⟩ => by unfold Funded; rw [h1, h2]; exact hw
      · exact .ret hw
    · exact .ret hw
  | pass c v =>
    simp only [Moulin.Engine.answerC, Moulin.Engine.answer]; split
    swap; · exact .ret hw
    rename_i a ha
    split
    swap; · exact .ret hw
    refine (hg w c a v ((List.getElem?_eq_some_iff.1 ha).1.trans_le hw.1) b).map fun r b' h => ?_
    dsimp only; split <;> exact h ▸ hw
theorem answer_relC {ρ : Rules G} (S : Moulin.Engine.Task G → Crs G) {μ : Mode F} {exact : ℕ → Bool} {w : World G}
    (hf : Flags m paid ρ μ exact) (hg : ∀ u c a v, c < ρ.nb → Quiet κ m (μ.pass u c a v))
    (hB : ∀ s c t j, cost κ (drawn j) + ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run ≤ B) (hw : Funded κ paid B ρ w b)
    (x : Move F) : End.Rel κ m (fun r b' => Funded κ paid B ρ r.2 b') b (answerC ρ S μ x w)
      (answerC ρ S { μ with exact := exact } x w) := by
  by_cases h : Peeks w x
  · rcases x with _ | _ | _ | ⟨e, d⟩ | _ | _ | _ <;> try exact h.elim
    rw [answer_earlyC _ _ _ h, answer_earlyC _ _ _ h]; exact .ret hw
  · rw [answer_lateC _ _ _ h, answer_lateC _ _ _ h]; exact move_relC _ hf hg hB hw x
variable (ν : Naming G)
theorem throughC (ρ : Rules G) (s : Crs ν.N) (μ : Mode F) (exact : ℕ → Bool) (paid : Finset ℕ) (B : ℝ≥0∞)
    (𝒜 : Adv F ν α) (i : F.I) (hf : Flags m paid ρ μ exact) (hg : ∀ u c a v, c < ρ.nb → Quiet κ m (μ.pass u c a v))
    (hB : ∀ s c t j, cost κ (drawn j) + ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run ≤ B) :
    End.Rel κ m (fun _ _ => True) (#paid * B) (runsC ν ρ s μ 𝒜 i) (runsC ν ρ s { μ with exact := exact } 𝒜 i) :=
  Rel.serve (Funded κ paid B ρ) (fun x _ _ hw => answer_relC _ hf hg hB hw x) _ ⟨zero_le, by simp [owed]⟩

variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F ν α) (U : Upper F) (event : α → U.σ → Prop)
def afterC (μ : Crs ν.N → Trapdoor ν.N → Mode F) (s : Crs ν.N) (k : F.I) : Mid F (α × World G) :=
  trapdoors ν >>= fun π => runsC ν ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k
def chanceByC (δ : Bool → Moulin.Engine.Dist → PMF ℤ) (ent : Bool) (μ : Crs ν.N → Trapdoor ν.N → Mode F) : ℝ≥0∞ :=
  mean (stringP ν.N) fun s => pays U H δ ent (afterC ν ρ 𝒜 μ s) (hits U event)
theorem chanceBy_leC (δ ent μ) : chanceByC ν H ρ 𝒜 U event δ ent μ ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (hits_le U event)
theorem planted_eqC (μ : Crs ν.N → Trapdoor ν.N → Mode F) :
    plantedC ν H ρ 𝒜 U event μ = (chanceByC ν H ρ 𝒜 U event (fun e l => l.pmf e) true μ).toReal := by
  unfold plantedC PrM chanceByC
  rw [lawM_true, lawM_string]
  congr 2; funext s
  exact (lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans (mean_play U _ _)

theorem draws_atC (i : ℕ) : gameAtC ν H ρ 𝒜 U event i none false ≤
    Real.exp (2 ^ (-75.791 : ℝ)) * gameAtC ν H ρ 𝒜 U event i (some fun D => D.partyC) false := by
  have rel (s : Crs ν.N) (k : F.I) : End.Rel price false (fun _ _ => True) (.ofReal (2 ^ (-75.791 : ℝ)))
      (afterC ν ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) i none false) s k)
      (afterC ν ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) i (some fun D => D.partyC) false) s k) := by
    refine (quiet_all (trapdoors ν) _).bind fun π b h => ?_
    have e (S : Moulin.Engine.Task G → Crs G) : hybridC (F := F) ρ S (ν.keys π) i (some fun D => D.partyC) false =
        { hybridC ρ S (ν.keys π) i none false with exact := fun c => c < i ∨ c = i } := by
      simp only [hybridC, Option.isSome_some, and_true, Option.filter_none, Option.getD_none]
      congr 1; funext c; by_cases c = i <;> simp [Option.filter, *]
    beta_reduce; rw [e]
    refine (throughC (κ := price) (m := false) ν ρ _ (hybridC ρ _ (ν.keys π) i none false) (fun c => c < i ∨ c = i) {i}
      (total price) 𝒜 k (fun c _ => ?_) (fun _ _ _ _ _ => quiet_all _) fun s c t j => countsC price G _ j).more
      (by simpa [h] using built.2)
    by_cases c = i <;> simp [hybridC, *]
  rw [gameAtC, gameAtC, planted_eqC, planted_eqC, ← ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (chanceBy_leC ..))) ?_
  unfold chanceByC pays
  rw [← mean_mul]; refine mean_mono _ fun s _ => ?_
  rw [← mean_mul]; refine mean_mono _ fun r _ => ?_
  have := (rel s r.1).factor (H := H) (U := U) (δ := fun e l => l.pmf e) built.1 ENNReal.ofReal_ne_top r.2 (hits U event)
  rwa [ENNReal.toReal_ofReal (by positivity)] at this
theorem drawsC : DrawsC := fun _ _ _ ν H ρ 𝒜 U event _ => draws_atC ν H ρ 𝒜 U event

theorem boxedAt_eqC : boxedAtC ν H ρ 𝒜 U event = (chanceByC ν H ρ 𝒜 U event (fun e l => l.pmf e) false
    fun s π => hybridC ρ (ν.str s) (ν.keys π) ρ.nb none false).toReal := by
  have sim (i : F.I) (u : U.σ) (g : α × U.σ → ℝ≥0∞) : mean (distM H ((simC ν ρ 𝒜 i).serve (shut U) u)) g =
      mean (stringP ν.N) fun s => mean (ev (top H U (fun e l => l.pmf e) false)
        (afterC ν ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) ρ.nb none false) s i) u) fun r => g (r.1.1, r.2) := by
    have e : Shared.simC ν ρ 𝒜 i = crs >>= fun s => Prod.fst <$>
        afterC ν ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) ρ.nb none false) s i := by
      unfold Shared.simC afterC
      exact congrArg (crs >>= ·) (funext fun s => (map_bind _ _ _).symm)
    rw [lawM_shut, e, ev_bind, Has.string u, PMF.bind_map, mean_bind]
    exact congrArg (mean _) (funext fun s => by rw [Function.comp_apply, ev_map, mean_map])
  unfold boxedAtC PrM chanceByC
  exact congrArg ENNReal.toReal (boxed_of H U event _ _ _ _ sim)
theorem ends_atC : gameAtC ν H ρ 𝒜 U event ρ.nb none false = boxedAtC ν H ρ 𝒜 U event := by
  rw [gameAtC, planted_eqC, boxedAt_eqC]
  unfold chanceByC pays afterC
  refine congrArg _ (congrArg _ (funext fun s => congrArg _ (funext fun r => congrArg (mean · _) ?_)))
  rw [ev_bind, ev_bind, has_planting ν H U _ _ _, has_planting ν H U _ _ _, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun π => ?_)
  refine (throughC (κ := 0) (m := true) ν ρ _ (hybridC ρ _ (ν.keys π) ρ.nb none false)
    (hybridC (F := F) ρ (ν.str (s.withTrapdoor π)) (ν.keys π) ρ.nb none false).exact (range ρ.nb) ⊤ 𝒜 r.1 (fun c hc => ?_)
    (fun u c a v hc => ?_) fun _ c t j => le_top).shut r.2
  · simp [hybridC, hc]
  · simp only [hybridC, hc, true_or, if_true, World.finalCall]
    split
    · split
      exacts [.inTop _, .pure _]
    · exact .pure _
theorem endsC : EndsC := fun _ _ _ ν H ρ 𝒜 U event _ => ends_atC ν H ρ 𝒜 U event
end MoulinUnaided.Engine.Shared.End
