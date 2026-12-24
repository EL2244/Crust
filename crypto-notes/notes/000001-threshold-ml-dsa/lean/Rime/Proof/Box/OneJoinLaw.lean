import Rime.Proof.Box.OneJoinPlain
noncomputable section
namespace Rime.Core.Join
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Constants (Table onCoset coin wide centre)
open scoped ENNReal
variable {α β γ : Type}
theorem mean_each_succ {n : ℕ} (p : Fin (n + 1) → PMF α) (h : (Fin (n + 1) → α) → ℝ≥0∞) : mean (each (n + 1) p) h =
    mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => h (Fin.cons a w) := by
  show mean ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w)) h = _
  simp
theorem mean_each_pair {n : ℕ} (p : Fin n → PMF α) (q : Fin n → α → PMF β) (f : Fin n → α → β → γ) (h : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun m => (p m).bind fun a => (q m a).map (f m a)) h =
    mean (each n p) fun a => mean (each n fun m => q m (a m)) fun b => h fun m => f m (a m) (b m) := by
  induction n with
  | zero =>
    show mean (PMF.pure _) h = mean (PMF.pure _) fun a => mean (PMF.pure _) _
    simp only [mean_pure]; exact congrArg h (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ, mean_bind, mean_map, ih, Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun a => (mean_comm ..).trans ?_)
    refine congrArg _ (funext fun v => congrArg _ (funext fun b => congrArg _ (funext fun u => congrArg h ?_)))
    funext m; refine Fin.cases rfl (fun j => rfl) m
theorem each_support {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n p).support) (i : Fin n) : v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
variable {F : Frame} {A : Mat} {g : Table} {star key : Vec 6 Fq}
theorem drawLaw_support {a : Try F.t} {r : Drawn} (h : r ∈ (drawLaw F A g star key a).support) :
    r.coins.length = a.h ∧ (r.Z.isSome ↔ r.pick.isSome ∧ r.coins.all id) := by
  simp only [drawLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨c, -, w, -, o, -, Z, hZ, rfl⟩ := h
  refine ⟨List.length_ofFn, ?_⟩
  revert hZ
  generalize pickOn _ _ _ _ _ _ = p
  generalize (List.ofFn c).all id = ok
  rcases p with _ | p <;> cases ok <;> simp only [sumOf] <;> intro hZ
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hZ; simp
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hZ; simp
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hZ; simp
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hZ; simp
theorem centre_zero (D : ℕ) (c : Challenge) : centre D c 0 = 0 := by
  simp [centre, scale_zero, Prod.ext_iff, funext_iff]
def shows (r : Option Pick) (Z : Option Pair) (no : Fate) : Option (Pick × Tries.Result) :=
  r.map fun p => (p, Single.Fate.result ((Z.map .accept).getD no))
theorem one_attempt (P : Place) (r : ℝ) (mu : Dig) (off : F.t.Off) (u : Vec 6 Fq) :
    (do let w ← unif (Vec 6 Fq); let o ← unif (Fin 8 → Out)
        (pickOn g F.hidden key mu (cellsAt A F.t F.hidden off w) o).elim (pure (w, o, none)) fun p =>
          (fun x => (w, o, some (p, Single.Fate.result x))) <$> idealStep P r A (w + scale p.c (star + u))) =
    (drawLaw F A g star key ⟨mu, off, 1, P.V, 1, placeM P, 0, u, 0⟩).bind fun d =>
      (declined P r).map fun no => (d.w, d.o, shows d.pick d.Z no) := by
  refine ext_mean fun h => ?_
  simp only [drawLaw, mean_bind, mean_bind', mean_map, mean_each_succ]
  show _ = mean _ fun a => mean (PMF.pure _) _
  simp only [mean_pure]
  refine Eq.trans (congrArg _ (funext fun w => ?_)) (mean_comm ..)
  refine Eq.trans (congrArg _ (funext fun o => ?_)) (mean_comm ..)
  change mean ((pickOn g F.hidden key mu (Try.cells F A ⟨mu, off, 1, P.V, 1, placeM P, 0, u, 0⟩ w) o).elim _ _) h = _
  generalize pickOn _ _ _ _ _ _ = p
  rcases p with _ | p
  · simp [sumOf, shows]
  · simp only [Option.elim_some, idealStep, mean_map', mean_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b
    · simp [sumOf, shows]
    · simp [sumOf, shows, Try.law, Try.target, centre_zero]
theorem mean_attempts {K : ℕ} (P : Place) (r : ℝ) (mu : Dig) (off : Fin K → F.t.Off) (u : Vec 6 Fq)
    (h : (Fin K → Vec 6 Fq × (Fin 8 → Out) × Option (Pick × Tries.Result)) → ℝ≥0∞) :
    mean (each K fun m => do
      let w ← unif (Vec 6 Fq); let o ← unif (Fin 8 → Out)
      (pickOn g F.hidden key mu (cellsAt A F.t F.hidden (off m) w) o).elim (pure (w, o, none)) fun p =>
        (fun x => (w, o, some (p, Single.Fate.result x))) <$> idealStep P r A (w + scale p.c (star + u))) h =
    mean (each K fun m => drawLaw F A g star key ⟨mu, off m, 1, P.V, 1, placeM P, 0, u, 0⟩) fun d =>
      mean (each K fun _ => declined P r) fun no => h fun m => ((d m).w, (d m).o, shows (d m).pick (d m).Z (no m)) := by
  simp only [one_attempt]
  exact mean_each_pair _ (fun _ _ => declined P r) _ h
end Rime.Core.Join
