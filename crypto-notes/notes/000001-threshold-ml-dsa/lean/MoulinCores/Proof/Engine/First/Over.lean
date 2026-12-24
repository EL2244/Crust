import MoulinCores.Proof.Engine.First.Forms

/-! # From the functionality to ideal batches, first kind: the steps put together -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly SeedEngine SeedEngine.Setting Frame Over Core Client Joined.FirstKind
open scoped ENNReal
namespace Client
/-- The service draws by `l`. -/
@[reducible] def lawDraws (l : Profile → Vec 5 Short → PMF Pair) : Draws where
  law := l
  tau _ := 0
  move {p} := Wire.moveWith (l p)
  hash _ _ _ _ _ _ := rfl
  other C C' N key x a b s h := by
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact h.elim
  enter _ _ _ _ _ _ _ _ _ _ _ := rfl
/-- The game with a sampler. -/
@[reducible] def bySampler (ν : Vec 5 Short → PMF Pair) : @FirstDraws (lawDraws fun _ => ν) := @FirstDraws.mk (lawDraws fun _ => ν)
  (fun panel => Wire.First.moveWith panel ν) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) fun panel C C' N key x s h => by
    rcases x with _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, a, b, c⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact (h _ _ _ _ rfl).elim
/-- The game with exact noise. -/
@[reducible] def byExact : @FirstDraws (lawDraws fun p a => p.noise a 0) := @FirstDraws.mk (lawDraws fun p a => p.noise a 0)
  Wire.First.move (fun panel C C' N key n i j E a b c s => by
    rw [move_enter, Wire.First.moveWith]
    exact congrArg _ (Joined.entry_same (g := early key) n i j E 0 _ _ rfl).symm) fun _ _ _ _ _ _ _ _ => rfl

theorem push {α β γ : Type} (μ : PMF α) (μ' : PMF β) (l : PMF γ) (f : α → β → γ → ℝ≥0∞) :
    (mean μ fun a => mean μ' fun b => mean l (f a b)) = mean l fun c => mean μ fun a => mean μ' fun b => f a b c :=
  (congrArg _ (funext fun _ => mean_comm ..)).trans (mean_comm ..)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}
theorem over_by [D : Draws] [E : FirstDraws] (good : ProgramsGood) (star : StarLeft) (a : ∀ D, @ClientLeft D) (b : ∀ D, @CoreLeft D)
    (c : ∀ D, @CoreSim D) (d : ∀ D, @CoreRight D) (tau : TauRight) (e : ClientRight) {k ε} (J : First.Tagged panel X k)
    (ok : Wire.First.Ok F.rings panel ε) (N : Counts) {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → First.RunPlayer F C C' (Bytes × Sig)) :
    First.onRuns panel N (D.law p) X show' P ≤ Pr (sample (ideal Stock.key) >>= fun key => sample (show' key.2.1) >>= fun w =>
      aside Wire.First.Table.law ((First.translate panel N X (P w)).serve (hostOf (E.move panel C C'.1 N key)) {}) >>= ending key) := by
  have g₀ := good p F C C' X J.1.profile J.1.frame J.1.rules J.1.setting.within
  have g : Given X := ⟨J.1.profile, J.1.frame, J.1.setting, J.1.rules, g₀.1, g₀.2⟩
  rw [First.onRuns, Env.Pr, ← mean_ind_true, star D p F C C' X g, Common.Pr, law_eq_lazy, ← mean_ind_true, Blur.lazy_ro, mean_map]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) ?_
  simp only [mean_lawWith_sample_seq]
  have l (τ t) := @left_form (D.withTau F τ) p F panel C C' N X Y show' P (first t)
  refine (congrArg _ (funext fun τ => congrArg _ (funext fun t => l τ t))).trans_le ?_
  rw [push]
  refine mean_mono _ fun key _ => ?_
  rw [push]
  refine mean_mono _ fun w _ => ?_
  rw [right_form, push]
  refine mean_mono _ fun k₀ _ => .trans ?_ (e p F panel C C' X N key (P w) k₀ ε g J.2.1 J.2.2 ok)
  rw [← odds_right, ← tau p F C C' X N key _ g]
  refine mean_mono _ fun τ _ => ?_
  refine (mean_mono _ fun t _ => (a (D.withTau F τ) p F panel C C' X N key (P w) t k₀ g).trans_eq
    (@odds_left (D.withTau F τ) p F panel C C' N X (P w) key k₀ _).symm).trans ((b (D.withTau F τ) p F C C' X N key _ g).trans ?_)
  exact ((c (D.withTau F τ) p F C C' X N key g).trans (d (D.withTau F τ) p F C C' X N key g)) Prop _ ind ind_le_one
end Client

theorem First.overRuns_of (good : ProgramsGood) (star : StarLeft) (a : ∀ D, @ClientLeft D) (b : ∀ D, @CoreLeft D) (c : ∀ D, @CoreSim D)
    (d : ∀ D, @CoreRight D) (tau : ∀ D, @TauRight D) (e : ∀ D E, @ClientRight D E) : First.OverRuns := fun p F panel C C' X N k ε J ok =>
  ⟨fun P => by
    refine (@Client.over_by p F panel C C' X (lawDraws fun p a => p.noise a 0) byExact good star a b c d (tau _) (e _ _) k ε J ok N Unit (fun _ => pure ()) fun _ => P).trans_eq
      (Hash.pr_same ?_)
    rw [game_eq]
    exact .right _ fun key => .sample_pure _ _,
  fun ν P => by
    rw [shown_eq]
    exact @Client.over_by p F panel C C' X (lawDraws fun _ => ν) (bySampler ν) good star a b c d (tau _) (e _ _) k ε J ok N _ opened P⟩

end MoulinCores.Run
