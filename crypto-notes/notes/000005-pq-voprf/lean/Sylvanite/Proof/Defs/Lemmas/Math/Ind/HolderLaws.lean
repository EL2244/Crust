import Sylvanite.Spec.Ind.Holder
/-!
Extensionality and updates of `Held`, and the laws of `get`, `put` and `rest`: `get` and `rest` determine the state,
`put` keeps `rest`, and modes that are apart do not interfere.
-/
namespace Sylvanite.Ind.Holder
open Final Final.Model Function

@[ext] theorem Held.ext' {α κ} {s t : Held α κ} (a : ∀ c, s.phase c = t.phase c)
    (b : ∀ c, c ∈ s.counted ↔ c ∈ t.counted) (c : ∀ r, s.pinned r = t.pinned r)
    (d : ∀ r, s.keys r = t.keys r) : s = t := by
  cases s; cases t; simp only [Held.mk.injEq]
  exact ⟨funext a, Finset.ext b, funext c, funext d⟩

section
variable {α κ : Type} (s : Held α κ)
@[simp] theorem job_phase (c p b c') : (s.job c p b).phase c' = if c' = c then p else s.phase c' := by
  simp [Held.job, update_apply]
@[simp] theorem job_counted (c p b c') :
    c' ∈ (s.job c p b).counted ↔ if c' = c then b = true else c' ∈ s.counted := by
  cases b <;> by_cases h : c' = c <;> simp [Held.job, h]
@[simp] theorem job_pinned (c p b) : (s.job c p b).pinned = s.pinned := rfl
@[simp] theorem job_keys (c p b) : (s.job c p b).keys = s.keys := rfl
@[simp] theorem job_room (c p b lim) : (s.job c p b).room lim c = s.room lim c := by
  have : (s.job c p b).counted.erase c = s.counted.erase c := by
    ext k; by_cases h : k = c <;> simp [h]
  simp only [Held.room, this]
@[simp] theorem key_phase (r p k) : (s.key r p k).phase = s.phase := rfl
@[simp] theorem key_counted (r p k) : (s.key r p k).counted = s.counted := rfl
@[simp] theorem key_room (r p k lim c) : (s.key r p k).room lim c = s.room lim c := rfl
@[simp] theorem key_pinned (r p k r') : (s.key r p k).pinned r' = if r' = r then p else s.pinned r' := by
  simp [Held.key, update_apply]
@[simp] theorem key_keys (r p k r') : (s.key r p k).keys r' = if r' = r then k else s.keys r' := by
  simp [Held.key, update_apply]
end

theorem unit_eq {a b : Option Unit} (h : a.isSome = b.isSome) : a = b := by
  cases a <;> cases b <;> simp_all

variable (lim : ℕ) (shows : Bool)

/-- What equal rests share. -/
theorem rest_iff (m) (a a' : A) : rest m a = rest m a' ↔ a.1 = a'.1 ∧ match m with
    | .key r => a.2.phase = a'.2.phase ∧ a.2.counted = a'.2.counted ∧
        ∀ r' ≠ r, a.2.pinned r' = a'.2.pinned r' ∧ a.2.keys r' = a'.2.keys r'
    | .job c _ => a.2.pinned = a'.2.pinned ∧ a.2.keys = a'.2.keys ∧
        ∀ c' ≠ c, a.2.phase c' = a'.2.phase c' ∧ (c' ∈ a.2.counted ↔ c' ∈ a'.2.counted)
    | .wire => True
    | .own c => a.2.pinned = a'.2.pinned ∧ a.2.keys = a'.2.keys ∧ a.2.counted = a'.2.counted ∧
        ∀ c' ≠ c, a.2.phase c' = a'.2.phase c' := by
  obtain ⟨x, s⟩ := a; obtain ⟨x', s'⟩ := a'
  cases m <;> simp only [rest, put, Prod.mk.injEq, Held.ext'_iff, and_true, job_phase, job_counted, job_pinned,
    job_keys, key_phase, key_counted, key_pinned, key_keys, update_apply, funext_iff, Finset.ext_iff] <;>
    grind

theorem law_ext (m) (a a' : A) (g : get lim shows m a = get lim shows m a') (r : rest m a = rest m a') : a = a' := by
  obtain ⟨x, s⟩ := a; obtain ⟨x', s'⟩ := a'
  rw [rest_iff] at r
  obtain ⟨rfl, r⟩ := r
  cases m <;> simp only [get, Prod.mk.injEq, Job.mk.injEq, decide_eq_decide, true_and] at g r ⊢
  · rename_i k
    ext1 c
    exacts [by rw [r.1], by rw [r.2.1], by by_cases h : c = k; exacts [h ▸ g.1, (r.2.2 c h).1],
      by by_cases h : c = k; exacts [h ▸ unit_eq g.2, (r.2.2 c h).2]]
  · rename_i k _
    ext1 c
    exacts [by by_cases h : c = k; exacts [h ▸ g.2.1, (r.2.2 c h).1],
      by by_cases h : c = k; exacts [h ▸ g.2.2, (r.2.2 c h).2], by rw [r.1], by rw [r.2.1]]
  · exact g
  · rename_i k
    ext1 c
    exacts [by by_cases h : c = k; exacts [h ▸ g, r.2.2.2 c h], by rw [r.2.2.1], by rw [r.1], by rw [r.2.1]]

theorem law_get_put (m u) (a a' : A) (g : get lim shows m a = get lim shows m a') :
    get lim shows m (put m u a) = get lim shows m (put m u a') := by
  obtain ⟨x, s⟩ := a; obtain ⟨x', s'⟩ := a'
  cases m <;> simp_all [get, put]

theorem law_rest_put (m u) (a : A) : rest m (put m u a) = rest m a := by
  obtain ⟨x, s⟩ := a
  rw [rest_iff]
  cases m <;> simp +contextual [put, update_apply]

theorem law_apart_get (w m) (a a' : A) (p : Mode.apart w m) (r : rest w a = rest w a') :
    get lim shows m a = get lim shows m a' := by
  obtain ⟨x, s⟩ := a; obtain ⟨x', s'⟩ := a'
  rw [rest_iff] at r
  obtain ⟨rfl, r⟩ := r
  cases w <;> cases m <;> simp only [Mode.apart] at p <;>
    simp only [get, Held.room, Prod.mk.injEq, Job.mk.injEq, decide_eq_decide, true_and] at r ⊢ <;> grind

theorem law_apart_put (w m u) (a a' : A) (p : Mode.apart w m) : get lim shows w (put m u a) = get lim shows w a ∧
    (rest w a = rest w a' → rest w (put m u a) = rest w (put m u a')) := by
  obtain ⟨x, s⟩ := a; obtain ⟨x', s'⟩ := a'
  simp only [rest_iff]
  cases w <;> cases m <;> simp only [Mode.apart] at p <;>
    simp only [get, put, Held.room, Prod.mk.injEq, Job.mk.injEq, decide_eq_decide, true_and, job_phase, job_counted, job_pinned,
    job_keys, key_phase, key_counted, key_pinned, key_keys, update_apply, funext_iff, Finset.ext_iff] <;> grind

end Sylvanite.Ind.Holder
