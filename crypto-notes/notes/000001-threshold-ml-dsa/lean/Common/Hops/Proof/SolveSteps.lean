import Common.Hops.Proof.SolveSolve
/-! # The steps of a composed layer -/
noncomputable section
namespace Common.Hop.Made
open Classical Quantum
variable {I' Q' α' I'' Q'' α'' Z₀ Z₁ β : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
  {L' : Layer I' R' α' I'' R'' α''} {o' : Q' → Bool} {o'' : Q'' → Bool} {c' : ℕ → ℕ} {Inv' : L'.σ → Prop} {w' : ℕ}

theorem spends_right {p : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ} {P : β → ℕ → Prop}
    (u : Law.Spends (Sum.elim o'' fun _ => true) p n P) : Law.Spends (Sum.elim o'' fun _ => true) (right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret b => exact u
  | draw q g ih => exact fun b hb => ih b (u b hb)
  | ask y g ih => rcases y with x | z <;> exact ⟨u.1, fun r => ih r (u.2 r)⟩
/-- A program with at most a marked calls and b messages, served by the layer below. -/
theorem spends_inner (pr : L'.Profile o' o'' c') (st : L'.Steps o' (Sum.elim o'' fun _ => true) Inv' w')
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P : β → Prop} {a b N d : ℕ} {s : L'.σ}
    (u : Law.Spends (Sum.elim o' fun _ => true) p a fun y _ => P y) (v : Law.Calls (onBelow (!o' ·)) p b) (hs : Inv' s)
    (l : a * max 1 (c' 1) + b * w' + d ≤ N) :
    Law.Spends (Sum.elim o'' fun _ => true) (p.serve (L'.inner V₀) s) N fun r m => P r.1 ∧ Inv' r.2 ∧ d ≤ m := by
  have one := le_max_left 1 (c' 1); have two := le_max_right 1 (c' 1)
  generalize max 1 (c' 1) = K at one two l
  induction p generalizing a b N s with
  | ret y => exact ⟨u, hs, by omega⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) hs l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine spends_right ?_
      have u1 := u.1; have u2 := u.2; have v1 := v.1; have v2 := v.2
      cases hx : o' x
      · simp only [Sum.elim_inl, hx, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' v1
        rw [Nat.add_mul] at l
        exact spends_up (st.host x s (by simp [hx]) hs) (by omega) fun r m hr lm => ih r.1 (u2 r.1) (v2 r.1) hr
          (by rw [Nat.add_sub_cancel]; omega)
      · simp only [Sum.elim_inl, hx, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
        obtain ⟨f, e, wf⟩ := pr x s hx
        rw [Nat.add_mul] at l
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (weigh_plain (wf 1)).calls (by omega) fun r m lm => ih r (u2 r) (v2 r) hs
          (by rw [Nat.add_sub_cancel]; omega)
    · have u1 : 1 ≤ a := u.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [Nat.add_mul] at l
      exact ⟨show 1 ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) hs (show a * K + b * w' + d ≤ N - 1 by omega)⟩
theorem calls_of_spends {G : Type} {RG : G → Type} {a : G → Bool} {p : Prog G RG β} {n : ℕ} {P : β → ℕ → Prop}
    (u : Law.Spends a p n P) : Law.Calls a p n := Law.calls_iff.2 (u.imp fun _ _ _ => trivial)
theorem steps : StepsCompose := fun _ _ _ _ _ _ _ _ _ _ _ _ L L' _ _ _ c' _ _ w m w' pr u v st => by
  refine ⟨fun i => Law.spends_bind.2 (spends_right (spends_up (st.first i) (by rw [Nat.add_mul]; omega) fun y n hy l => ?_)),
    fun x s hx hs => ?_, fun a s hs => Law.calls_bind.2 ?_⟩
  · exact Law.spends_map.2 ((spends_inner (d := 0) pr st (u.first y.1) (calls_of_spends (v.first y.1)) hy
      (by rw [Nat.add_mul] at l; omega)).imp fun r _ h => ⟨h.1, h.2.1⟩)
  · exact Law.spends_map.2 ((spends_inner (d := 0) pr st (u.host x s.1 hx hs.1) (calls_of_spends (v.host x s.1 hx hs.1)) hs.2
      (by rw [Nat.add_mul]; omega)).imp fun r _ h => ⟨h.1, h.2.1⟩)
  · exact (spends_inner (d := w') pr st (Law.calls_iff.1 (u.last a s.1 hs.1)) (v.last a s.1 hs.1) hs.2
      (by rw [Nat.add_mul]; omega)).imp fun r _ h =>
        calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (st.last r.1 r.2 h.2.1) h.2.2)))
end Common.Hop.Made
