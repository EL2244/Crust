import MoulinMajority.Sealed.Adaptive.Moves.Reduction
/-! # Labels keep the two directions of a pair apart -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common
variable {G : Setup} {h h' : Option (Handle G)} {R R' : Finset (Party G)} {a b : Party G}

theorem number_empty (j : Party G) : number ∅ j = G.point j := by simp [number]
theorem proper_empty : Proper h ∅ a b ↔ Proper h' ∅ a b := by simp [Proper]
theorem nums_empty : nums h ∅ a b = nums h' ∅ a b := by unfold nums; rw [proper_empty (h' := h')]
theorem marks_empty : marks h ∅ a b = marks h' ∅ a b := by unfold marks; rw [proper_empty (h' := h')]
theorem rising_empty {p} : rising h ∅ p = rising h' ∅ p := by
  unfold rising; rw [proper_empty (h' := h'), marks_empty (h' := h'), marks_empty (h' := h') (a := p.1)]
theorem Proper.symm (p : Proper h R a b) : Proper h R b a :=
  p.imp (fun x => ⟨x.1.symm, x.2.1.symm, x.2.2.imp Ne.symm Eq.symm⟩) fun ⟨x, y, z, u, v, w⟩ => ⟨x.symm, by tauto, z.symm, u, v, w.2, w.1⟩
theorem Proper.ne (p : Proper h R a b) (n : a ≠ b) : number R a ≠ number R b := by
  obtain ⟨-, x, y⟩ | ⟨-, -, x, -⟩ := p
  · replace y := y.resolve_right n
    unfold number; by_cases c : a ∈ R
    · rw [if_pos c, if_pos (x.1 c)]; omega
    · rw [if_neg c, if_neg (mt x.2 c)]; omega
  · exact x
theorem proper_swap (ne : a ≠ b) (p : Proper h R a b) (q : Proper h R' b a) (w w' : ℕ) (e₁ : number R a + w = number R' b + w') (e₂ : number R b + w = number R' a + w') : False := by
  have n := p.ne ne
  obtain ⟨c, x, y⟩ | ⟨c, -, -, u, v, x, y⟩ := p <;> obtain ⟨c', x', y'⟩ | ⟨c', -, -, u', v', x', y'⟩ := q
  · replace y := y.resolve_right ne
    unfold number at *
    by_cases i : a ∈ R <;> by_cases j : a ∈ R' <;> simp only [i, j, ← x, x', if_true, if_false] at e₁ e₂ <;> omega
  · exact c' c.symm
  · exact c c'.symm
  · cases Option.mem_unique v v'
    have s : number R' a = number R a := by unfold number; rw [if_congr (y'.trans x.symm) rfl rfl]
    have t : number R' b = number R b := by unfold number; rw [if_congr (x'.trans y.symm) rfl rfl]
    omega
/-- The labels from a to b are never those from b to a under the same name. -/
theorem nums_swap (n : a ≠ b) : nums h R a b ≠ nums h R' b a := by
  unfold nums; split_ifs with p q q <;> intro e <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  exacts [proper_swap n p q 0 0 (by omega) (by omega), n e.1]
theorem marks_swap (n : a ≠ b) : marks h R a b ≠ marks h R' b a := by
  unfold marks; dsimp only
  generalize (if R = ∅ then 0 else 2 ^ 16) = w; generalize (if R' = ∅ then 0 else 2 ^ 16) = w'
  split_ifs with p q q <;> intro e <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  exacts [proper_swap n p q w w' e.1 e.2, n e.1]
theorem facing_of {f : Finset (Party G) → Party G → Party G → Labels G} (sw : ∀ R R' a b, a ≠ b → f R a b ≠ f R' b a) (R a b) :
    facing f (Sessions.pairOf a b) (f R a b) = (a, b) := by
  unfold facing Sessions.pairOf
  rcases lt_trichotomy a b with c | rfl | c
  · rw [min_eq_left c.le, max_eq_right c.le, if_neg fun ⟨R', e⟩ => sw R R' a b c.ne e]
  · rw [min_self, max_self]; split <;> rfl
  · rw [min_eq_right c.le, max_eq_left c.le, if_pos ⟨R, rfl⟩]; rfl
/-- The labels of an honest call give back its direction. -/
theorem facing_nums (h R) (a b : Party G) : facing (nums h) (Sessions.pairOf a b) (nums h R a b) = (a, b) := facing_of (fun _ _ _ _ => nums_swap) ..
theorem facing_marks (h R) (a b : Party G) : facing (marks h) (Sessions.pairOf a b) (marks h R a b) = (a, b) := facing_of (fun _ _ _ _ => marks_swap) ..
instance : LawfulBEq (Tab' G) where
  eq_of_beq {a b} h := by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg _ (eq_of_beq (show (a == b) = true from h))
    · cases h
    · cases h
    · exact congrArg _ (eq_of_beq (show (a == b) = true from h))
  rfl {a} := by rcases a with a | a <;> exact beq_self_eq_true a
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
