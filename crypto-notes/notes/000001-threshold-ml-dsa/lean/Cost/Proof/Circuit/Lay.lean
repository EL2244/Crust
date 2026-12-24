import Cost.Proof.Circuit.Ops
/-! # The forms of a layout -/
noncomputable section
namespace Cost.Circuit
open Classical Common Val Shape
variable {L : Lent} {a g : ℕ} {t : Shape} {z : Laid}

theorem lay_pair {c c' : Code} (h : lay L a g (.pair c c') t = some z) : ∃ x y, lay L a g c t = some x ∧ lay L a g c' t = some y ∧
    laid (both x.out y.out) (x.pre + y.pre) (fun d => ((x.back d.fst).1 + (y.back d.snd).1, (x.back d.fst).2.union (y.back d.snd).2)) = some z := by
  simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, h⟩
theorem lay_comp {c c' : Code} (h : lay L a g (.comp c c') t = some z) : ∃ x y, lay L a g c' t = some x ∧ lay L a g c x.out = some y ∧
    laid y.out (x.pre + y.pre) (fun d => ((y.back d).1 + (x.back (y.back d).2).1, (x.back (y.back d).2).2)) = some z := by
  simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, h⟩
theorem lay_ite {b c c' : Code} (h : lay L a g (.ite b c c') t = some z) : ∃ k, lay L a g b t = some k ∧
    ((∃ w p q x y, k.out = cell w p q ∧ lay L a g c t = some x ∧ lay L a g c' t = some y ∧
      laid (x.out.join y.out) (k.pre + x.pre + y.pre + (x.out.join y.out).text + min x.out.text y.out.text) (fun d =>
        ((k.back (.part (w + 1) .none .none)).1 + (x.back ((x.out.join y.out).trim d)).1 + (y.back ((x.out.join y.out).trim d)).1 + w + 1 +
          (x.out.join y.out).reads d, (k.back (.part (w + 1) .none .none)).2.union
          ((x.back ((x.out.join y.out).trim d)).2.union (y.back ((x.out.join y.out).trim d)).2))) = some z) ∨
    (∃ y, (∀ u, k.out.Holds u → u = num 0) ∧ lay L a g c' t = some y ∧ laid y.out (k.pre + y.pre) y.back = some z) ∨
    ∃ x, (∀ u, k.out.Holds u → u ≠ num 0) ∧ lay L a g c t = some x ∧ laid x.out (k.pre + x.pre) x.back = some z) := by
  simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  refine ⟨k, hk, ?_⟩
  split at h <;> simp only [Option.bind_eq_some_iff] at h
  · obtain ⟨x, hx, y, hy, h⟩ := h
    exact .inl ⟨_, _, _, x, y, ‹_›, hx, hy, h⟩
  · obtain ⟨y, hy, h⟩ := h
    rename_i e
    exact .inr (.inl ⟨y, fun u s => by rw [e] at s; exact s, hy, h⟩)
  · obtain ⟨y, hy, h⟩ := h
    rename_i e
    exact .inr (.inl ⟨y, fun u s => by rw [e] at s; exact s.1, hy, h⟩)
  · obtain ⟨x, hx, h⟩ := h
    rename_i e₁ e₂ e₃
    refine .inr (.inr ⟨x, ?_, hx, h⟩)
    rintro _ s rfl
    cases e : k.out <;> rw [e] at s
    exacts [e₂ (e.trans (congrArg known s.symm)), s, e₁ _ _ _ e, e₃ _ (e.trans (by rw [← s.1]))]
theorem lay_op {o : Op} (h : lay L a g (.op o) t = some z) : (∀ w x y, t ≠ cell w x y) ∧
    ((∃ x y, t.left.value = some x ∧ t.right.value = some y ∧ laid (known (o.run x y).1) (o.run x y).2 (0, ·) = some z) ∨
      wired a o t.left t.right = some z) := by
  unfold lay at h
  split at h
  · cases h
  · exact ⟨fun _ _ _ e => by subst e; rename_i c _ _; exact c _ _ _ rfl, .inl ⟨_, _, ‹_›, ‹_›, h⟩⟩
  · rename_i c _; exact ⟨fun _ _ _ e => c _ _ _ e, .inr h⟩
theorem lay_call {j : Option ℕ} (h : called L g j t = some z) : ∃ u, L.out j t = some u ∧ laid u 0 (fun d =>
    (t.whole + L.fee j t u d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze j t u d)), .all)) = some z :=
  Option.bind_eq_some_iff.1 h
end Cost.Circuit
