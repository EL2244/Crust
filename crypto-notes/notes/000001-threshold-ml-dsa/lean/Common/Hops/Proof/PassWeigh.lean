import Common.Hops.Proof.PassOwn
/-! # Weights of routines, messages through a layer, and composed profiles -/
noncomputable section
namespace Common.Hop.Pass
open Classical Function
variable {I Q α I' Q' α' I'' Q'' α'' G Z Z₀ β γ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {RG : G → Type}
  {V : Z → Type} {V₀ : Z₀ → Type} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {k m m' : ℕ}

theorem weigh_mono {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k f m) (l : m ≤ m') : Weigh o' k f m' := by
  induction f generalizing m m' with
  | ret a => trivial
  | draw p c ih => exact h
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨h.1, h.2.1.trans l, fun r => ih r (h.2.2 r) (by omega)⟩
    · exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem weigh_bind {f : Prog (Q' ⊕ Z) (Two R' V) β} {g : β → Prog (Q' ⊕ Z) (Two R' V) γ} (h : Weigh o' k f m)
    (h' : ∀ b, Weigh o' k (g b) m') : Weigh o' k (f.bind g) (m + m') := by
  induction f generalizing m with
  | ret a => exact weigh_mono (h' a) (Nat.le_add_left ..)
  | draw p c ih => exact h
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨h.1, h.2.1.trans (Nat.le_add_right ..), fun r => weigh_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
    · exact ⟨h.1.trans (Nat.le_add_right ..), fun r => weigh_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem weigh_right {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k f m) : Weigh o' k (right (V₀ := V₀) f) m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem weigh_plain {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' 1 f m) : Law.Plain (Sum.elim o' fun _ => true) f m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact ⟨rfl, h.1, fun r => ih r (h.2 r)⟩
theorem weigh_silent {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k f m) : Law.Calls (onBelow (!o' ·)) f 0 := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h.elim
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2.2 r)⟩
    · exact ⟨le_rfl, fun r => ih r (h.2 r)⟩
/-- A host answers a routine without a change of state, by one routine whose measure M is at most the weight. -/
theorem weigh_serve {H : (y : Q' ⊕ Z₀) → τ → Prog G RG (Two R' V₀ y × τ)} (t : τ)
    (M : {δ : Type} → Prog G RG δ → ℕ → Prop) (ret : ∀ {δ : Type} (b : δ) n, M (.ret b) n)
    (bind : ∀ {δ ε : Type} (p : Prog G RG δ) (g : δ → Prog G RG ε) a b, M p a → (∀ y, M (g y) b) → M (p.bind g) (a + b))
    (below : ∀ x, o' x → ∃ g, H (.inl x) t = (·, t) <$> g ∧ M g k) (side : ∀ z, ∃ g, H (.inr z) t = (·, t) <$> g ∧ M g 1) :
    ∃ g : Prog (Q' ⊕ Z₀) (Two R' V₀) β → Prog G RG β, ∀ f, (∃ m, Weigh o' k f m) →
      f.serve H t = (·, t) <$> g f ∧ ∀ m, Weigh o' k f m → M (g f) m := by
  have one (f : Prog (Q' ⊕ Z₀) (Two R' V₀) β) : ∃ g : Prog G RG β, (∃ m, Weigh o' k f m) →
      f.serve H t = (·, t) <$> g ∧ ∀ m, Weigh o' k f m → M g m := by
    induction f with
    | ret a => exact ⟨.ret a, fun _ => ⟨rfl, fun m _ => ret a m⟩⟩
    | draw p c ih => choose g _ using ih; exact ⟨.draw p g, fun ⟨_, h⟩ => h.elim⟩
    | ask y c ih =>
      choose g e using ih
      have step {a : ℕ} (g₀ : Prog G RG (Two R' V₀ y)) (e₀ : H y t = (·, t) <$> g₀) (M₀ : M g₀ a)
          (w : ∀ m, Weigh o' k (.ask y c) m → a ≤ m ∧ ∀ r, Weigh o' k (c r) (m - a)) (h : ∃ m, Weigh o' k (.ask y c) m) :
          (Prog.ask y c).serve H t = (·, t) <$> g₀.bind g ∧ ∀ m, Weigh o' k (.ask y c) m → M (g₀.bind g) m := by
        obtain ⟨m₀, h⟩ := h
        refine ⟨?_, fun m hm => ?_⟩
        · rw [Prog.serve, e₀, Law.map_bind, Law.map_eq, Law.bind_assoc]
          exact congrArg _ (funext fun r => (e r ⟨_, (w _ h).2 r⟩).1)
        · have := bind g₀ g a (m - a) M₀ fun r => (e r ⟨_, (w _ h).2 r⟩).2 _ ((w m hm).2 r)
          rwa [Nat.add_sub_cancel' (w m hm).1] at this
      rcases y with x | z
      · by_cases hx : o' x
        · obtain ⟨g₀, e₀, M₀⟩ := below x hx; exact ⟨_, step g₀ e₀ M₀ fun m h => h.2⟩
        · exact ⟨(H (.inl x) t).bind fun r => g r.1, fun ⟨_, h⟩ => absurd h.1 hx⟩
      · obtain ⟨g₀, e₀, M₀⟩ := side z; exact ⟨_, step g₀ e₀ M₀ fun m h => h⟩
  choose g e using one
  exact ⟨g, e⟩
end Common.Hop.Pass
