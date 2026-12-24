import MoulinCores.Statement.Profiles
import MoulinCores.Proof.Many

/-! # Keys with profiles of their own -/
noncomputable section
namespace MoulinCores.Profiles
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {G : ℕ} {p : Fin G → Profile} (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts)

/-- A bound by a finite sum under each fixed function holds for the random oracle. -/
theorem lift_sum {ι : Type} [Fintype ι] (x : P Prop) (y : ι → P Prop)
    (h : ∀ g, fixed (V := fun _ => Out) g x True ≤ ∑ i, fixed (V := fun _ => Out) g (y i) True) : Pr x ≤ ∑ i, Pr (y i) := by
  let _ : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have e (g : Bytes → Out) : cover (V := fun _ => Out) (fun _ => none) g = g := rfl
  have key : lazy (fun _ : Bytes => unif Out) x (fun _ => none) True ≤ ∑ i, lazy (fun _ : Bytes => unif Out) (y i) (fun _ => none) True := by
    simp only [← Whole.avg_true, lazy_eq_integral, e] at h ⊢
    refine (MeasureTheory.lintegral_mono h).trans (le_of_eq ?_)
    exact MeasureTheory.lintegral_finset_sum _ fun i _ => measurable_fixed (y i) _
  simp only [← Ladder.law_eq_lazy] at key
  have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => law_top (y i)) key
  rwa [ENNReal.toReal_sum fun i _ => law_top (y i)] at this

/-- All keys. -/
def allHost (key : Fin G → Key) : (x : Bytes ⊕ (g : Fin G) × Call (p g)) → Books p →
    P (Two (fun _ => Out) (fun x => x.2.Reply) x × Books p)
  | .inl x, st => (·, st) <$> call x
  | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole (C x.1) (N x.1) (key x.1) x.2 (st x.1)
/-- All keys but `g`. -/
def otherHost (g : Fin G) (key : Fin G → Key) : (x : Bytes ⊕ (g : Fin G) × Call (p g)) → Books p →
    Adversary (p g) (Two (fun _ => Out) (fun x => x.2.Reply) x × Books p)
  | .inl x, st => (·, st) <$> call (R := Two (fun _ => Out) (Call.Reply (p := p g))) (.inl x)
  | .inr ⟨j, x⟩, st => if e : j = g then (fun r => (by subst e; exact r, st)) <$>
        call (R := Two (fun _ => Out) (Call.Reply (p := p g))) (.inr (e ▸ x)) else
      (fun r => (r.1, update st j r.2)) <$> (whole (C j) (N j) (key j) x (st j)).via fun y =>
        call (R := Two (fun _ => Out) (Call.Reply (p := p g))) (.inl y)

theorem gameKeyed_eq (A : Keyed p) : gameKeyed C N A = (do
    let key ← sample (each G fun _ => ideal Stock.key); let r ← A.serve (allHost C N key) fun _ => ({}, {})
    won (key r.1.1) r.1.2 (r.2 r.1.1)) := by
  unfold gameKeyed
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem atKey_eq (g : Fin G) (A : Keyed p) : atKey C N g A = (do
    let key ← sample (each G fun _ => ideal Stock.key); (·.1.2) <$> A.serve (otherHost C N g key) fun _ => ({}, {})) := by
  unfold atKey
  refine congrArg _ (funext fun key => ?_)
  congr 2

variable (H : Bytes → Out) (A : Keyed p)
/-- The run of the adversary against the key `g` is the run with all keys. -/
theorem run_key (g : Fin G) (k : Fin G → Key) (k₀ : Key) :
    (fixed (V := fun _ => Out) H ((A.serve (otherHost C N g k) fun _ => ({}, {})).serve (oneHost (C g) (N g) k₀) ({}, {}))).map
      (fun r => (r.1.1, update r.1.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (allHost C N (update k g k₀)) fun _ => ({}, {})) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (otherHost C N g k) (allHost C N (update k g k₀)) (fun s t => update s g t)
    (fun _ _ => True) ?_ A _ ({}, {}) trivial).1.trans (by rw [update_eq_self])
  rintro (x | ⟨j, c⟩) s t -
  · rw [← fixed_lawWith]
    exact ⟨PMF.pure_map .., fun _ _ => trivial⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [← fixed_lawWith, otherHost, allHost, fixed_map]
    by_cases e : j = g
    · subst e
      rw [dif_pos rfl, update_self, update_self, serve_map, serve_call, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_idem])
    · rw [dif_neg e, update_of_ne e, update_of_ne e, ← via_map, passes, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_comm e])

theorem fixed_keys : fixed (V := fun _ => Out) H (gameKeyed C N A) True ≤
    ∑ g, fixed (V := fun _ => Out) H (game (C g) (N g) (atKey C N g A)) True := by
  have one (g : Fin G) (k₀ : Key) : mean (fixed (V := fun _ => Out) H ((atKey C N g A).serve (oneHost (C g) (N g) k₀) ({}, {})))
      (fun r => fixed (V := fun _ => Out) H (won k₀ r.1 r.2) True) =
      mean (each G fun _ => ideal Stock.key) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (allHost C N (update k g k₀)) fun _ => ({}, {}))) fun r =>
          fixed (V := fun _ => Out) H (won k₀ r.1.2 (r.2 g)) True := by
    rw [atKey_eq]
    show mean (PMF.bind _ fun k => fixed H (Prog.serve _ ((·.1.2) <$> A.serve (otherHost C N g k) _) _)) _ = _
    simp only [mean_bind]
    refine mean_congr _ fun k _ => ?_
    rw [← run_key, KeyOnly.mean_map', serve_map, fixed_map, KeyOnly.mean_map']
    simp only [update_self]
  simp only [gameKeyed_eq, game_whole, fixed_bind, fixed_sample, bind_true, one]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (won (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

end MoulinCores.Profiles

namespace MoulinCores
open Common Common.KeyOnly Profiles

theorem eachKey : EachKey := by
  intro G p C N A
  refine ⟨lift_sum _ _ fun H => fixed_keys C N H A, fun h m hl hr g => ?_⟩
  rw [atKey_eq]
  refine ⟨costs_iff.1 fun key _ => ?_, costs_iff.1 fun key _ => ?_⟩
  · refine (Costs.serve ?_ (Costs.two hl hr 1 4) _).map.le (by omega)
    rintro (x | ⟨j, x⟩) st
    · exact (Costs.call le_rfl).map
    · rw [otherHost]
      split
      · exact Costs.map (Costs.call (Nat.zero_le _))
      · exact Costs.map (Costs.via (fun _ => Costs.call le_rfl) (costs_whole _ _ _ _ _))
  · refine (Costs.serve ?_ (Costs.two hl hr 0 1) _).map.le (by omega)
    rintro (x | ⟨j, x⟩) st
    · exact (Costs.call le_rfl).map
    · rw [otherHost]
      split
      · exact Costs.map (Costs.call le_rfl)
      · exact Costs.map (Costs.via (fun _ => Costs.call le_rfl) (Costs.zero _ _))

theorem unforgeableKeyed (h₀ : Unforgeable) : UnforgeableKeyed := by
  intro G p C N A h m α ok h2 h1024 hl hr
  obtain ⟨a, b⟩ := eachKey G p C N A
  exact a.trans (Finset.sum_le_sum fun g _ => h₀ _ _ _ _ _ _ α (ok g).1 (ok g).2.1 (ok g).2.2 h2 h1024 (b h m hl hr g))

end MoulinCores
