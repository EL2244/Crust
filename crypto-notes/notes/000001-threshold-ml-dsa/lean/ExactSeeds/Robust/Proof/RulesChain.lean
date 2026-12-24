import ExactSeeds.Robust.Proof.RulesStep
/-! # One chain of views

On one chain of views a commit, a reveal, Low or Band comes once for an attempt, and attempts and gates correspond, since a gate that
a check has taken does not return to the list of free gates. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Common
variable {Γ : Profile} {r : Request Γ} {e : ℕ → Vec 6 ℤ} {u u' v w : List Reply} {a a' g g' : ℕ} {k : Check}
  {w1 w1' : ℕ → Tops} {s : Step}

/-- Two moments at which checks start on one chain are equal, or differ in attempt and gate, and the earlier attempt has closed. -/
theorem At.compare {b b'} (h : At r e b w1 a g) (h' : At r e b' w1' a' g') (p : b <+: w) (p' : b' <+: w) : w1 = w1' ∧
    ((b = b' ∧ a = a' ∧ g = g') ∨ (a ≠ a' ∧ g ≠ g' ∧
      ((∃ blk, Closed Γ.setting.B r.short (w1 a) (e a) blk ∧ b ++ blk <+: b') ∨
        ∃ blk, Closed Γ.setting.B r.short (w1 a') (e a') blk ∧ b' ++ blk <+: b))) := by
  obtain ⟨_, φ, _, φ', bs, k, fr, rfl, hb, hk, hg⟩ := h
  obtain ⟨_, ψ, _, ψ', bs', k', fr', rfl, hb', hk', hg'⟩ := h'
  obtain ⟨y, rfl⟩ := p
  obtain ⟨y', p'⟩ := p'
  simp only [List.cons_append, List.cons.injEq, Reply.marks.injEq, Reply.tops.injEq, Reply.shifts.injEq] at p'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, p'⟩ := p'
  have q : bs <+: bs ++ y := List.prefix_append _ y
  have q' : bs' <+: bs ++ y := ⟨y', p'⟩
  have ne (n : k ≠ k') : a ≠ a' := fun c => n <|
    (List.getElem?_inj (List.getElem?_eq_some_iff.1 hk).1 (nodup_unmarked _)).1 (hk.trans (c ▸ hk').symm)
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy k k' with l | rfl | l
  · obtain ⟨n, blk, c, pr⟩ := blocks_later hb hb' q q' List.nodup_range l hk hg
    exact .inr ⟨ne l.ne, fun c => n (c ▸ pick_mem hg'), .inl ⟨blk, c, by simpa using pr⟩⟩
  · obtain ⟨rfl, rfl⟩ := blocks_unique hb hb' q q'
    obtain rfl := Option.some.inj (hk.symm.trans hk')
    exact .inl ⟨rfl, rfl, Option.some.inj (hg.symm.trans hg')⟩
  · obtain ⟨n, blk, c, pr⟩ := blocks_later hb' hb q' q List.nodup_range l hk' hg'
    exact .inr ⟨ne l.ne', fun c => n (c ▸ pick_mem hg), .inr ⟨blk, c, by simpa using pr⟩⟩
theorem At.match {b b'} (h : At r e b w1 a g) (h' : At r e b' w1' a' g') (p : b <+: w) (p' : b' <+: w) : a = a' ↔ g = g' := by
  have := (h.compare h' p p').2; tauto
theorem At.unique {b b'} (h : At r e b w1 a g) (h' : At r e b' w1' a' g') (p : b <+: w) (p' : b' <+: w)
    (c : a = a' ∨ g = g') : b = b' ∧ w1 = w1' ∧ a = a' ∧ g = g' := by
  have := h.compare h' p p'; tauto
/-- On one chain of views, attempts and gates correspond. -/
theorem spot_match (h : spot (r.step e u) = some (a, g)) (h' : spot (r.step e u') = some (a', g')) (p : u <+: w)
    (p' : u' <+: w) : a = a' ↔ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at (late_of_spot h)
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at (late_of_spot h')
  obtain ⟨rfl, rfl⟩ := H.spot h
  obtain ⟨rfl, rfl⟩ := H'.spot h'
  exact A.match A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p')
theorem prefix_eq_of_length {α : Type} {u u' w : List α} (p : u <+: w) (p' : u' <+: w) (l : u.length = u'.length) : u = u' :=
  (List.prefix_of_prefix_length_le p p' l.le).eq_of_length l
/-- On one chain of views, the levels come once for an attempt and once for a gate. -/
theorem levels_unique (h : r.step e u = .levels a g) (h' : r.step e u' = .levels a' g') (p : u <+: w) (p' : u' <+: w)
    (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨-, _, A⟩ := step_levels h
  obtain ⟨-, _, A'⟩ := step_levels h'
  exact let ⟨x, _, y⟩ := A.unique A' p p' c; ⟨x, y⟩
/-- On one chain of views, Low comes once for an attempt and once for a gate. -/
theorem low_unique (h : r.step e u = .low a g) (h' : r.step e u' = .low a' g') (p : u <+: w) (p' : u' <+: w)
    (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  cases H; cases H'
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨rfl, rfl, rfl⟩
/-- On one chain of views, the commit of each check comes once for an attempt and once for a gate. -/
theorem commit_unique (h : r.step e u = .commit k a g) (h' : r.step e u' = .commit k a' g') (p : u <+: w)
    (p' : u' <+: w) (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  obtain ⟨rfl, rfl⟩ := H.spot rfl
  obtain ⟨rfl, rfl⟩ := H'.spot rfl
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨prefix_eq_of_length p p' (by cases H <;> cases H' <;> simp), rfl, rfl⟩
/-- On one chain of views, the reveal of each check comes once for an attempt and once for a gate. -/
theorem reveal_unique (h : r.step e u = .reveal k a g) (h' : r.step e u' = .reveal k a' g') (p : u <+: w)
    (p' : u' <+: w) (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  obtain ⟨rfl, rfl⟩ := H.spot rfl
  obtain ⟨rfl, rfl⟩ := H'.spot rfl
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨prefix_eq_of_length p p' (by cases H <;> cases H' <;> simp), rfl, rfl⟩
/-- On one chain of views, Band comes once for an attempt and once for a gate. -/
theorem band_unique {D D'} (h : r.step e u = .band a g D) (h' : r.step e u' = .band a' g' D') (p : u <+: w)
    (p' : u' <+: w) (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  obtain ⟨rfl, rfl⟩ := H.spot rfl
  obtain ⟨rfl, rfl⟩ := H'.spot rfl
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨prefix_eq_of_length p p' (by cases H; cases H'; simp), rfl, rfl⟩
/-- On one chain of views, Release comes once for an attempt. -/
theorem release_unique (h : r.step e u = .release a) (h' : r.step e u' = .release a) (p : u <+: w) (p' : u' <+: w) :
    u = u' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  have q := (List.prefix_append _ _).trans p
  have q' := (List.prefix_append _ _).trans p'
  cases H <;> cases H' <;> obtain ⟨rfl, rfl, -, rfl⟩ := A.unique A' q q' (.inl rfl)
  · exact prefix_eq_of_length p p' (by simp)
  · obtain ⟨y, rfl⟩ := p; obtain ⟨y', p'⟩ := p'; simp_all
  · obtain ⟨y, rfl⟩ := p; obtain ⟨y', p'⟩ := p'; simp_all
  · exact prefix_eq_of_length p p' (by simp)
end ExactSeeds.Robust.Proof
