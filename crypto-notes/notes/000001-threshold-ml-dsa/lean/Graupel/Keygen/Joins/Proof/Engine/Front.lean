import Graupel.Keygen.Joins.Proof.Engine.Plan
import Graupel.Keygen.Whole.Proof.Front
import Graupel.Keygen.Whole.Proof.Plants
/-! # Key generation before any later game: all draws and the answers on the coins may be made before the run -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs
open Classical Finset Function Common _root_.Graupel.Keygen.Joins Common.Hop Early Planting
open scoped ENNReal
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α)
def shown (w : Held) (u : Stage F) : Bool × (host T N C loads F).S :=
  (u.1.isSome, { u.2.1 with held := u.1.elim 0 (handed N C · w) }, u.2.2)
/-- No party moves before the shares are named. -/
def Waits (u : Stage F) : Prop := u.1 = none → ∀ j, u.2.1.round j = 21
theorem fixed_waits (w lift x u) (hu : Waits F u) : Leaves (fun r => Waits F r.2) (fixed T N C loads F w lift x u) := by
  obtain ⟨n, s, f, o, g⟩ := u
  rcases x with (x | z | ⟨i, r, d⟩) | σ
  · exact leaves_bind (leaves_map (P := fun r : _ × Run × _ => r.2.1 = s) _ fun _ => rfl) fun r e h => e ▸ hu h
  · exact fun _ => hu
  · show Leaves _ (ite _ _ _)
    split_ifs
    · rcases n with _ | σ
      · rw [step_waits T N C loads (s := s.holding N C none w) (hu rfl i)]; exact hu
      · exact leaves_map _ fun _ => nofun
    · exact hu
  · rcases n with _ | σ <;> exact nofun
theorem raised_zero (i ι d y u) : raisedNote T N C F 0 i ι d y u = noted T N C F i ι d y u := by
  obtain ⟨_ | m | p, s⟩ := y
  · rfl
  · simp only [raisedNote, noted, add_zero]
  · simp only [raisedNote, noted, add_zero]
theorem fixed_shown (w x u) (hu : Waits F u) : (fun r => (r.1, shown T N C loads F w r.2)) <$> fixed T N C loads F w 0 x u =
    known N C (host T N C loads F) w x (shown T N C loads F w u) := by
  obtain ⟨n, s, f, o, g⟩ := u
  rcases x with (x | z | ⟨i, r, d⟩) | σ
  · exact (Functor.map_map ..).trans (maps_on (leaves_true _) fun _ _ => rfl)
  · rfl
  · refine maps_ite Iff.rfl (fun _ => rfl) fun _ => ?_
    rcases n with _ | σ
    · exact maps_pure (step_waits T N C loads (s := s.holding N C none w) (hu rfl i) r)
        (step_waits T N C loads (s := { s with held := 0 }) (hu rfl i) r) rfl
    · refine maps_on (step_held T N C loads (s.holding N C (some σ) w) i r) ?_
      rintro ⟨y, _, _, _, _, _, _, _, _, _, _⟩ e
      cases e
      exact congrArg (fun z => (y.bind Sum.getLeft?, true, _, z)) (raised_zero T N C F ..)
  · rcases n with _ | σ <;> rfl

variable (A : Adversary T N C loads F)
/-- The chance of a win for the sum w of all shares and the first state s. -/
def wins (w : Held) (s : Run) : ℝ≥0∞ := mean (lawWith (ro dist) (program T N C loads F A w s 0) fun _ => none) fun r => ind r.1.1
theorem forge_eq : .ofReal (forge T N C loads F A) = mean (indep fun _ => Draw.law) fun f => mean (unif _) fun x =>
    mean (unif _) fun K => mean Drawn.law fun d => wins T N C loads F A d.whole (Early.opening f x K) := by
  have same : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  rw [forge, Host.chance, Env.ofReal_pr, Env.law_true, same]
  refine (mean_pure ..).trans ?_
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i f x K
  refine (mean_lawWith_seq _ _ ((A ()).serve ((host T N C loads F).ideal N C) (false, Early.opening f x K, firstRest F)) _ _).trans ?_
  refine (serve_early N C (host T N C loads F) _ _ _ _ _).trans (congrArg _ (funext fun d => ?_))
  have := serve_abs_on (shown T N C loads F d.whole) (fixed_shown T N C loads F d.whole) (fixed_waits T N C loads F d.whole 0) (A ())
    (none, Early.opening f x K, firstRest F) fun _ _ => rfl
  refine (congrArg (fun p => mean (lawWith _ p _) _) this.symm).trans ((mean_lawWith_map ..).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (mean_lawWith_seq ..).symm
  exact (mean_lawWith_map _ (fun r : (Prop × Run) × _ => ind r.1.1) (fun a => (a, _)) ((host T N C loads F).last r.1.1 r.1.2.2) r.2).symm
theorem front : Front := fun T N C loads D α F A _ => by
  have run (κ f ω R) : mean (outcome T N C loads F A (fun _ => none) (real κ f) ω R 0) (fun r => ind r.1) =
      wins T N C loads F A ((real κ f).whole ω R) ((real κ f).start N C R) := mean_map ..
  rw [forge_eq, overall, mean_indep_update _ (lead N C)]
  simp only [run, whole_eq, start_eq, Drawn.law, Others.law, mean_bind', mean_pure']
  refine Eq.trans (congrArg _ (funext fun f => congrArg _ (funext fun _ => ?_))) (reorder ..)
  refine (mean_unif_add (Pi.single (lead N C) fun j => Tamper.away C j • f.dealt) _).trans ?_
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_unif_add ..)))
theorem plants : Plants := fun T N C loads D α F A φ => by
  have one (κ f ω R) : mean (outcome T N C loads F A (fun _ => none) (real κ f) ω R 0) (φ κ f ω R) = mean answers fun y =>
      mean (outcome T N C loads F A (withCoins ω y).planted (real κ f) ω R 0) (φ κ f ω R) := by
    simp only [outcome, mean_map]; exact planted ..
  rw [mean_law, overall]
  simp only [one]
  refine ((congrArg _ (funext fun κ => mean_comm ..)).trans (mean_comm ..)).trans (congrArg _ (funext fun ω => ?_))
  refine Eq.trans ?_ (mean_comm ..)
  refine congrArg _ (funext fun κ => Eq.trans ?_ (mean_comm ..))
  exact congrArg _ (funext fun f => mean_comm ..)
end Graupel.Keygen.Whole.Joins.Runs
