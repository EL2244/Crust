import AllLive.Proof.Box.KeyBase
/-! # The points that the simulator sets are challenge inputs of complete sessions -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
variable {α : Type} {r : Row} (C : Finset r.Party) (qs : ℕ)

/-- Each set point is a challenge input of a session with a plan. -/
def SetOk (s : Inner.State r) : Prop :=
  ∀ y v, s.set y = some v → ∃ c ∈ s.contents, c.plan.isSome ∧ ∃ (X : Rime.Cells) (j : Fin 8), y = Inner.points c.mu X j
theorem put_some {s : Inner.Cover} {y : Fin 8 → Bytes} {o : Fin 8 → Out} {x : Bytes} {v : Out} (h : s.put y o x = some v) :
    (∃ j, y j = x) ∨ s x = some v := by
  unfold Inner.Cover.put at h; split_ifs at h with e
  · exact .inl e
  · exact .inr h
theorem puts_some {K : ℕ} (s : Inner.Cover) (y : Fin K → Fin 8 → Bytes) (o : Fin K → Fin 8 → Out) {x : Bytes} {v : Out}
    (h : s.puts y o x = some v) : (∃ k j, y k j = x) ∨ s x = some v := by
  unfold Inner.Cover.puts at h
  suffices ∀ (l : List (Fin K)) (s : Inner.Cover), (l.foldl (fun s k => s.put (y k) (o k)) s) x = some v →
      (∃ k j, y k j = x) ∨ s x = some v from this _ s h
  intro l
  induction l with
  | nil => exact fun s h => .inr h
  | cons k l ih =>
    intro s h
    rcases ih _ h with e | e
    · exact .inl e
    · rcases put_some e with ⟨j, e⟩ | e
      · exact .inl ⟨k, j, e⟩
      · exact .inr e
/-- Setting one session keeps the property, if its challenge inputs and plan stay. -/
theorem setOk_set {s : Inner.State r} (hs : SetOk s) {m : ℕ} {c : Inner.Content r} (hc : s.contents[m]? = some c)
    (c' : Inner.Content r) (s' : Inner.State r) (hcont : s'.contents = s.contents.set m c') (mu : c'.mu = c.mu)
    (plan : c.plan.isSome → c'.plan.isSome)
    (hset : ∀ y v, s'.set y = some v → s.set y = some v ∨ (c'.plan.isSome ∧ ∃ (X : Rime.Cells) (j : Fin 8), y = Inner.points c.mu X j)) :
    SetOk s' := by
  have hm : m < s.contents.length := (List.getElem?_eq_some_iff.1 hc).1
  have hcm : s.contents[m] = c := (List.getElem?_eq_some_iff.1 hc).2
  have new : c' ∈ s'.contents := by rw [hcont]; exact List.mem_set hm c'
  intro y v hy
  rcases hset y v hy with hy | ⟨hp, X, j, e⟩
  · obtain ⟨d, hd, hp, X, j, e⟩ := hs y v hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    by_cases him : i = m
    · subst him; rw [hcm] at hp e
      exact ⟨c', new, plan hp, X, j, mu ▸ e⟩
    · have mem : s.contents[i] ∈ s'.contents := by
        rw [hcont]; exact List.mem_iff_getElem.2 ⟨i, by rw [List.length_set]; exact hi, by rw [List.getElem_set_ne (Ne.symm him)]⟩
      exact ⟨s.contents[i], mem, hp, X, j, e⟩
  · exact ⟨c', new, hp, X, j, mu ▸ e⟩
theorem setOk_answer (h : Bytes → P Out) (x : Call r) (s : Inner.State r) (hs : SetOk s) :
    Leaves (fun y => SetOk y.2) (Inner.answer C qs h x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => hs
  | start mu =>
    show SetOk { s with contents := _ }
    intro y v hy; obtain ⟨d, hd, hp, X, j, e⟩ := hs y v hy
    exact ⟨d, List.mem_append_left _ hd, hp, X, j, e⟩
  | bind m i off =>
    simp only [Inner.answer]
    rcases hc : s.contents[m]? with _ | c
    · exact hs
    · dsimp only
      split_ifs with h1 h2
      · refine leaves_bind (leaves_true _) fun b _ => leaves_bind (leaves_true _) fun x _ => ?_
        split_ifs with h3
        · show SetOk _
          refine setOk_set hs hc _ _ rfl rfl (fun _ => rfl) fun y v hy => ?_
          rcases puts_some _ _ _ hy with ⟨k, j, e⟩ | e
          · exact .inr ⟨rfl, _, j, e.symm⟩
          · exact .inl e
        · intro y v hy; exact hs y v hy
      · refine leaves_map _ fun w => ?_
        exact setOk_set hs hc _ _ rfl rfl id fun y v hy => .inl hy
      · exact hs
  | flag m i streams =>
    simp only [Inner.answer]
    rcases hc : s.contents[m]? with _ | c
    · exact hs
    · dsimp only; split_ifs
      · exact leaves_map _ fun f => setOk_set hs hc _ _ rfl rfl id fun y v hy => .inl hy
      · exact hs
  | respond m i want =>
    simp only [Inner.answer]
    rcases hc : s.contents[m]? with _ | c
    · exact hs
    · dsimp only; split_ifs
      · show SetOk _
        exact setOk_set hs hc _ _ rfl rfl id fun y v hy => .inl hy
      · exact hs
theorem leaves_serve_inv {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ : Type} (I : σ → Prop)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (hI : ∀ x s, I s → Leaves (fun y => I y.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : I s) : Leaves (fun y => I y.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih => exact leaves_bind (hI x s hs) fun y hy => ih y.1 y.2 hy
end AllLive.Proof.Steps
