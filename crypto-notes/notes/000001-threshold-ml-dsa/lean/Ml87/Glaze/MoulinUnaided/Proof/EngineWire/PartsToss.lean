import Ml87.Glaze.MoulinUnaided.Statement.EngineParts
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.PartsTable
import Ml87.Glaze.Common.Tools.Same
-- A copy of `MoulinUnaided.Proof.EngineWire.PartsToss`, cut to what is used here, with no constant changed.
/-! # The tosses over tables that draw whole values are the tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Classical Function Finset
open scoped ENNReal
variable {P : Plan} {σ : Parts.Split P.V} {σ' : Parts.Split P.U} {β : Type}

def join (z : State P) (T : Parts.Wholes (shape σ σ')) : State P := { z with toss := fun p => T (.inl p), crs := fun m => T (.inr m) }
variable (z : State P) (T : Parts.Wholes (shape σ σ'))
theorem join_toss {i₀ : DecidableEq (P.S × P.M ⊕ P.M)} {i : DecidableEq (P.S × P.M)} (p v) :
    join z (@update _ _ i₀ T (.inl p) (some v)) = { join z T with toss := @update _ _ i (join z T).toss p (some v) } := by
  refine congrArg₂ (fun a b => ({ z with toss := a, crs := b } : State P)) ?_ ?_
  · funext q; by_cases e : q = p
    · subst e; simp
    · simp [e, join]
  · funext q; simp [join]
theorem join_crs {i₀ : DecidableEq (P.S × P.M ⊕ P.M)} {i : DecidableEq P.M} (m u) :
    join z (@update _ _ i₀ T (.inr m) (some u)) = { join z T with crs := @update _ _ i (join z T).crs m (some u) } := by
  refine congrArg₂ (fun a b => ({ z with toss := a, crs := b } : State P)) ?_ ?_
  · funext q; simp [join]
  · funext q; by_cases e : q = m
    · subst e; simp
    · simp [e, join]
theorem commit_join (s j r) : hash (.commit s j r) (join z T) = (hash (.commit s j r) z).map fun y => (y.1, join y.2 T) := by
  simp only [hash, PMF.map_comp]; rfl
theorem vow_join (s j) : vow s j (join z T) = (vow s j z).map fun y => (y.1, join y.2 T) := by
  simp only [vow, commit_join, PMF.map_bind, PMF.map_comp]; rfl
theorem total_join (s k r) : ∀ l m (z : State P), total s k r l m (join z T) = (total s k r l m z).map fun y => (y.1, join y.2 T)
  | [], _, _ => by rw [total, total, PMF.pure_map]
  | j :: l, m, z => by
    simp only [total, commit_join, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun y => ?_)
    split_ifs
    exacts [total_join s k r l _ _, by rw [PMF.pure_map]]
theorem whole_toss (s m) (F : P.V × State P → ℝ≥0∞) :
    mean (Parts.atOnce (Λ := shape σ σ') (.whole (.inl (s, m))) T) (fun y => F (y.1, join z y.2)) = mean (hash (.toss s m) (join z T)) F := by
  simp only [Parts.atOnce, hash, value, mean_map]
  exact mean_congr _ fun v _ => congrArg (fun z => F (v, z)) (join_toss z T _ v)
theorem whole_crs (m) (F : P.U × State P → ℝ≥0∞) :
    mean (Parts.atOnce (Λ := shape σ σ') (.whole (.inr m)) T) (fun y => F (y.1, join z y.2)) = mean (hash (.crs m) (join z T)) F := by
  simp only [Parts.atOnce, hash, value, mean_map]
  exact mean_congr _ fun v _ => congrArg (fun z => F (v, z)) (join_crs z T _ v)
theorem law_table (c : Parts.Call (shape σ σ')) : lawWith Parts.atOnce (table σ σ' c) T = Parts.atOnce c T := lawWith_call ..
theorem reading_law (s m) (F : Option (P.V × P.U) × State P → ℝ≥0∞) :
    mean (lawWith Parts.atOnce (reading σ σ' s m) T) (fun y => F (y.1, join z y.2)) = mean (expand s m (join z T)) F := by
  rw [reading, expand, mean_bind, ← whole_toss, lawWith_seq, mean_bind, law_table]
  refine mean_congr _ fun y _ => ?_
  split_ifs
  · rw [mean_map, ← whole_crs, lawWith_map, mean_map, law_table]
  · rw [mean_pure, lawWith_map, mean_map, lawWith_pure, mean_pure]
theorem writing_law (s j k c v u) (F : P.Rnd × State P → ℝ≥0∞) :
    mean (lawWith Parts.atOnce (writing σ σ' s j k c v u z) T) (fun y => F (y.1.1, join y.1.2 y.2)) =
      mean (opening s j k c v u (join z T)) F := by
  simp only [writing, opening, lawWith_sample_seq, mean_bind, mean_map]
  refine mean_congr _ fun r _ => mean_congr _ fun pad _ => ?_
  by_cases h : ∀ i ∈ P.late s, update z.opened (s, j) (some k) (s, i) = some k ∧
      (update z.vowed (s, j) (some (c, some r)) (s, i)).map (·.1) = some (P.list s k i)
  · erw [if_pos h, if_pos h]
    rw [lawWith_seq, mean_bind, law_table, Parts.atOnce, mean_pure, lawWith_map, mean_map]
    split_ifs
    · rw [law_table, Parts.atOnce, mean_pure]
      dsimp only
      rw [join_crs, join_toss]; rfl
    · rw [lawWith_pure, mean_pure]
      dsimp only
      rw [join_toss]; rfl
  · erw [if_neg h, if_neg h]
    rw [lawWith_pure, mean_pure]; rfl
theorem steps_law (real : Bool) (x : Call P) (F : x.Ans × State P → ℝ≥0∞) :
    mean (lawWith Parts.atOnce (steps σ σ' real x z) T) (fun y => F (y.1.1, join y.1.2 y.2)) = mean (host real x (join z T)) F := by
  rcases x with (⟨s, j, r⟩ | ⟨s, m⟩ | m) | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · rw [steps, host, commit_join, lawWith_sample, mean_map, mean_map]
  · rw [steps, host, ← whole_toss, lawWith_map, mean_map, law_table]
  · rw [steps, host, ← whole_crs, lawWith_map, mean_map, law_table]
  · rw [steps, lawWith_sample, mean_map]
    simp only [host, show (join z T).vowed = z.vowed from rfl]
    rcases z.vowed (s, j) with _ | c
    · dsimp only; split_ifs
      · rw [vow_join, mean_map]
      · simp only [mean_map]; rfl
    · simp only [mean_pure]
  · simp only [steps, host, show (join z T).vowed = z.vowed from rfl]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · simp only [lawWith_pure, mean_pure]
    · simp only [lawWith_sample_seq, mean_bind, writing_law]
    · simp only [lawWith_pure, mean_pure]
  · rw [steps, host, total_join, lawWith_sample_seq, mean_bind, PMF.bind_map, mean_bind]
    refine mean_congr _ fun ⟨m, y⟩ _ => ?_
    simp only [Function.comp, show (join y T).done = y.done from rfl]
    rcases m with _ | m
    · simp only [lawWith_pure, mean_pure]
    rcases y.done s with _ | ⟨k', v⟩
    · simp only [lawWith_map, mean_map, reading_law]
    · dsimp only; split_ifs
      · simp only [lawWith_pure, mean_pure]
      · simp only [lawWith_map, mean_map, reading_law]
end MoulinUnaided.EngineWire.Tosses
