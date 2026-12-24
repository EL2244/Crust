import Common.Channels.Proof.Core
import Common.Channels.Proof.Until
/-! # A random function of hashed inputs is one of plain inputs, but for a collision -/
noncomputable section
namespace Common.Channels
open Classical Function
open scoped ENNReal
variable {O X X' Y : Type} {RO : O → Type} [Fintype Y] [Nonempty Y] (E : Env O RO) (f : X → X')

/-- The calls of the second kind pass through `f`. -/
def through : (c : O ⊕ X) → Prog (O ⊕ X') (Two RO fun _ => Y) (Two RO (fun _ => Y) c)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (f y)) .ret
def Clash (T : X → Option Y) : Prop := ∃ x x', T x ≠ none ∧ T x' ≠ none ∧ x ≠ x' ∧ f x = f x'
theorem under_keeps_inl (y : O) (T : X → Option Y) (e : E.σ) :
    under E.answer (keeps (V := RO) fun _ : X => unif Y) (.inl y) (T, e) = (E.answer y e).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_keeps_some {x : X} {T : X → Option Y} {v : Y} (h : T x = some v) (e : E.σ) :
    under E.answer (keeps (V := RO) fun _ : X => unif Y) (.inr x) (T, e) = .pure (v, T, e) := by
  simp only [under, keeps, h]; exact PMF.pure_map _ _
theorem under_keeps_none {x : X} {T : X → Option Y} (h : T x = none) (e : E.σ) :
    under E.answer (keeps (V := RO) fun _ : X => unif Y) (.inr x) (T, e) = (unif Y).map fun v => (v, update T x (some v), e) := by
  simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem through_le (D : Prog (O ⊕ X) (Two RO fun _ => Y) Prop) (e : E.σ) :
    mean (lawWith E.answer (aside (fun _ => unif Y) (D.via (through f))) e) (fun r => ind r.1) ≤
      mean (lawWith E.answer (D.serve (keeps fun _ => unif Y) fun _ => none) e) fun r => ind (r.1.1 ∨ Clash f r.1.2) := by
  rw [aside, mean_lawWith_map, serve_via, mean_lawWith_serve, mean_lawWith_serve]
  refine run_until (Inv := fun (u : (X' → Option Y) × E.σ) (u' : (X → Option Y) × E.σ) => u.2 = u'.2 ∧
      (∀ x, u'.1 x ≠ none → u.1 (f x) = u'.1 x) ∧ ∀ y, u.1 y ≠ none → ∃ x, f x = y ∧ u'.1 x ≠ none)
    (Bad := fun u' => Clash f u'.1) ?_ ?_ D ⟨rfl, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  · rintro (y | x) ⟨T, e⟩ ⟨a, b, ha, hb, hab⟩ r hr
    · rw [under_keeps_inl] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨a, b, ha, hb, hab⟩
    · cases hx : T x with
      | some v =>
        rw [under_keeps_some E hx] at hr
        cases (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨a, b, ha, hb, hab⟩
      | none =>
        rw [under_keeps_none E hx] at hr
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        have keep {z} (hz : T z ≠ none) : update T x (some v) z ≠ none := by
          rw [update_of_ne fun c : z = x => hz (c ▸ hx)]; exact hz
        exact ⟨a, b, keep ha, keep hb, hab⟩
  · rintro (y | x) ⟨T', e⟩ ⟨T, _⟩ ⟨rfl, h1, h2⟩
    · have : under E.answer (fun x s => (through (RO := RO) (Y := Y) f x).serve (keeps fun _ => unif Y) s) (.inl y) (T', e) =
          under E.answer (keeps (V := RO) fun _ : X' => unif Y) (.inl y) (T', e) := by
        simp only [under, through, Prog.serve]; congr 2
      rw [this, under_keeps_inl, under_keeps_inl]
      exact .map ((Coupled.refl _).mono (fun a b c => c ▸ .inr ⟨rfl, rfl, h1, h2⟩) le_rfl le_rfl)
    · have : under E.answer (fun x s => (through (RO := RO) (Y := Y) f x).serve (keeps fun _ => unif Y) s) (.inr x) (T', e) =
          under E.answer (keeps (V := RO) fun _ : X' => unif Y) (.inr (f x)) (T', e) := by
        simp only [under, through, Prog.serve]; congr 2; exact bind_pure (m := Prog O RO) _
      rw [this]
      dsimp only at h1 h2
      cases hx : T x with
      | some v =>
        rw [under_keeps_some E hx, under_keeps_some E ((h1 x (by simp [hx])).trans hx)]
        exact .pure (.inr ⟨rfl, rfl, h1, h2⟩)
      | none =>
        rw [under_keeps_none E hx]
        cases hy : T' (f x) with
        | some w =>
          obtain ⟨z, hz, hz'⟩ := h2 (f x) (by simp [hy])
          have ne : z ≠ x := fun c => hz' (c ▸ hx)
          refine .of_forall _ fun b hb a => .inl ?_
          obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
          exact ⟨z, x, by dsimp only; rwa [update_of_ne ne], by simp, ne, hz⟩
        | none =>
          rw [under_keeps_none E hy]
          refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
          rintro v _ rfl
          refine .inr ⟨rfl, rfl, fun z hz => ?_, fun y hy' => ?_⟩ <;> dsimp only at *
          · by_cases c : z = x
            · rw [c, update_self, update_self]
            · rw [update_of_ne c] at hz ⊢
              rw [update_of_ne fun c' => hz (by rw [← h1 z hz, c', hy]), h1 z hz]
          · by_cases c : y = f x
            · exact ⟨x, c.symm, by simp⟩
            · rw [update_of_ne c] at hy'
              obtain ⟨z, a, b⟩ := h2 y hy'
              exact ⟨z, a, by rwa [update_of_ne fun c' : z = x => b (c' ▸ hx)]⟩

variable {τ : Threshold.Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ}
theorem digests : Digests (Γ := Γ) E := fun D v₀ => by
  let f (y : Γ.Handle × Γ.Input) := (y.1, Γ.hashed y.2)
  have e : toPrf D = D.via (through f) := congrArg D.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [e, collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => (through_le E f D s).trans ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_))
  · rw [aside, mean_lawWith_map]
  · simp only [toCollision, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨x, x', hx, hx', ne, c⟩
    have ex : ∃ p : Γ.View × Γ.View, (∃ x, r.1.2 x ≠ none ∧ x.2.2.2.2 = p.1) ∧ (∃ x, r.1.2 x ≠ none ∧ x.2.2.2.2 = p.2) ∧
        p.1 ≠ p.2 ∧ Γ.digest p.1 = Γ.digest p.2 := by
      obtain ⟨h, l, a, b, v⟩ := x; obtain ⟨h', l', a', b', v'⟩ := x'
      simp only [f, Suite.hashed, Prod.mk.injEq] at c
      obtain ⟨rfl, rfl, rfl, rfl, c⟩ := c
      exact ⟨(v, v'), ⟨_, hx, rfl⟩, ⟨_, hx', rfl⟩, fun e => ne (by cases e; rfl), c⟩
    rw [dif_pos ex]
    exact ex.choose_spec.2.2
end Common.Channels
