import Nunatak.Engine.Proof.Tools.Replay
import Nunatak.Engine.Proof.Honest.Tools
/-! # Replays, and points of a table that a program avoids -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Function Common Tools
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

@[simp] theorem replay_pure (T : Tab V) (a : α) : replay T (pure a : Prog Z V α) = some a := rfl
theorem replay_bind (T : Tab V) (p : Prog Z V α) (f : α → Prog Z V β) :
    replay T (p >>= f) = (replay T p).bind fun a => replay T (f a) := by
  induction p with
  | ret a => rfl
  | draw l k _ => rfl
  | ask z k ih =>
    show replay T (.ask z fun v => k v >>= f) = _
    simp only [replay]
    cases T z with
    | none => rfl
    | some v => exact ih v
theorem replay_call (T : Tab V) (z : Z) : replay T (call z) = T z := by
  simp only [call, replay]; cases T z <;> rfl
theorem replay_map (T : Tab V) (f : α → β) (p : Prog Z V α) : replay T (f <$> p) = (replay T p).map f := by
  rw [← bind_pure_comp, replay_bind]; cases replay T p <;> rfl
theorem replay_bind_some {T : Tab V} {p : Prog Z V α} {f : α → Prog Z V β} {b : β} :
    replay T (p >>= f) = some b ↔ ∃ a, replay T p = some a ∧ replay T (f a) = some b := by
  rw [replay_bind, Option.bind_eq_some_iff]

theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k _ => exact hp
  | ask z k ih => exact fun v => ih v (hp v)
theorem noDraw_map (f : α → β) {p : Prog Z V α} (hp : NoDraw p) : NoDraw (f <$> p) := by
  rw [← bind_pure_comp]; exact noDraw_bind hp fun _ => trivial
theorem noDraw_ite {c : Prop} [Decidable c] {p p' : Prog Z V α} (hp : NoDraw p) (hp' : NoDraw p') :
    NoDraw (if c then p else p') := by split <;> assumption

/-- No call of the program, on any path, lies at a point of `bad`. -/
def Avoids (bad : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids bad (k b)
  | .ask z k => ¬ bad z ∧ ∀ v, Avoids bad (k v)
variable {bad : Z → Prop}
theorem avoids_pure (a : α) : Avoids bad (pure a : Prog Z V α) := trivial
theorem avoids_sample (l : PMF α) : Avoids bad (sample l : Prog Z V α) := fun _ => trivial
theorem avoids_call {z : Z} (h : ¬ bad z) : Avoids bad (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem avoids_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Avoids bad p) (hf : ∀ a, Avoids bad (f a)) :
    Avoids bad (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem avoids_map (f : α → β) {p : Prog Z V α} (hp : Avoids bad p) : Avoids bad (f <$> p) := by
  rw [← bind_pure_comp]; exact avoids_bind hp fun _ => trivial
theorem avoids_ite {c : Prop} [Decidable c] {p p' : Prog Z V α} (hp : Avoids bad p) (hp' : Avoids bad p') :
    Avoids bad (if c then p else p') := by split <;> assumption
theorem Avoids.mono {bad' : Z → Prop} (h : ∀ z, bad' z → bad z) {p : Prog Z V α} (hp : Avoids bad p) : Avoids bad' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨fun e => hp.1 (h z e), fun v => ih v (hp.2 v)⟩

/-- The table with its values at the points of `bad` dropped. -/
def dropAt (bad : Z → Prop) (T : Tab V) : Tab V := fun z => if bad z then none else T z
theorem dropAt_update_bad {z : Z} (h : bad z) (T : Tab V) (v : Option (V z)) : dropAt bad (update T z v) = dropAt bad T := by
  funext y; unfold dropAt; split
  · rfl
  · rw [update_of_ne (by rintro rfl; contradiction)]
theorem dropAt_update {z : Z} (h : ¬ bad z) (T : Tab V) (v : Option (V z)) :
    dropAt bad (update T z v) = update (dropAt bad T) z v := by
  funext y; by_cases e : y = z
  · subst e; simp [dropAt, h]
  · simp [dropAt, update_of_ne e]

variable (ν : (z : Z) → PMF (V z))
theorem mean_ro_drop {z : Z} (h : ¬ bad z) (T : Tab V) (G : V z × Tab V → ℝ≥0∞) :
    mean (ro ν z T) (fun r => G (r.1, dropAt bad r.2)) = mean (ro ν z (dropAt bad T)) G := by
  rcases e : T z with _ | v
  · rw [ro_none ν e, ro_none ν (by simp [dropAt, e]), mean_map, mean_map]
    simp only [dropAt_update h]
  · rw [ro_some ν e, ro_some ν (v := v) (by simp [dropAt, e, h]), mean_pure, mean_pure]
/-- A program that avoids the dropped points runs on the table with them dropped as on the table. -/
theorem mean_avoids {p : Prog Z V α} (hp : Avoids bad p) (T : Tab V) (G : α × Tab V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun r => G (r.1, dropAt bad r.2)) = mean (lawWith (ro ν) p (dropAt bad T)) G := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b (hp b) T
  | ask z k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_ro_drop ν hp.1]
    exact mean_congr _ fun r _ => ih r.1 (hp.2 _) r.2
theorem mem_ro_drop {z : Z} (h : bad z) {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    dropAt bad r.2 = dropAt bad T := by rw [(mem_ro ν hr).1, dropAt_update_bad h]
/-- A program that avoids the points of `bad` leaves the table there as it is. -/
theorem avoids_keeps {p : Prog Z V α} (hp : Avoids bad p) {T : Tab V} {r : α × Tab V}
    (hr : r ∈ (lawWith (ro ν) p T).support) {z : Z} (hz : bad z) : r.2 z = T z := by
  induction p generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]
  | draw l k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hb
  | ask y k ih =>
    obtain ⟨w, hw, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih w.1 (hp.2 _) hb, (mem_ro ν hw).1, update_of_ne (by rintro rfl; exact hp.1 hz)]
theorem mean_replay {p : Prog Z V α} {T : Tab V} {a : α} (h : replay T p = some a) (G : α × Tab V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) G = G (a, T) := by rw [replayHolds ν p T a h, mean_pure]
theorem mem_replay {p : Prog Z V α} {T : Tab V} {a : α} (h : replay T p = some a) {r : α × Tab V}
    (hr : r ∈ (lawWith (ro ν) p T).support) : r = (a, T) := by
  rw [replayHolds ν p T a h] at hr; simpa using hr
end Nunatak.Engine.Honest
