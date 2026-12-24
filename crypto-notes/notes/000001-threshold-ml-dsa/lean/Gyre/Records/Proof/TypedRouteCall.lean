import Gyre.Records.Proof.TypedRouteTools
/-! # One call and its route, and the record beside one oracle -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Function MeasureTheory
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {σ α : Type} (h : (x : Service p.N π) → σ → PMF (x.Reply × σ))

/-! ## One call on each side -/
abbrev TabOne (p : Setup) (π : Primitives) := Tab (In.Out (p := p) (π := π))
abbrev TabBelow (p : Setup) (π : Primitives) := Tab (Records.In.Out (p := p) (π := π.bare))
abbrev Both (p : Setup) (π : Primitives) :=
  Prog ((Service p.N π ⊕ Records.In p π.bare) ⊕ In p π) (Two (Two Service.Reply Records.In.Out) In.Out)
/-- A call along its route. -/
def routing (c : Core p π) (x : In p π) : Both p π x.Out := match c.route x with
  | some y => (c.turn x ∘ cast y.2) <$> call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inl (.inr y.1))
  | none => call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inr x)
/-- The two tables read along routes. -/
def look (c : Core p π) (T₁ : TabBelow p π) (T₂ : TabOne p π) (x : In p π) : Option x.Out := match c.route x with
  | some y => (T₁ y.1).map (c.turn x ∘ cast y.2)
  | none => T₂ x
/-- The one table is the two tables read along routes, and these hold nothing else. -/
structure Sync (c : Core p π) (T : TabOne p π) (T₁ : TabBelow p π) (T₂ : TabOne p π) : Prop where
  same : ∀ x v, T x = some v → look c T₁ T₂ x = some v
  below : ∀ y, T₁ y ≠ none → ∃ x, T x ≠ none ∧ ∃ y' ∈ c.route x, y'.1 = y
  aside : ∀ x, T₂ x ≠ none → T x ≠ none

theorem Sync.reroute {c c' : Core p π} {T T₁ T₂} (s : Sync c T T₁ T₂) 
    (e : ∀ x, T x ≠ none → c.route x = c'.route x ∧ c.turn x = c'.turn x) :
    Sync c' T T₁ T₂ where
  same x v hx := by
    have := s.same x v hx
    unfold look at this ⊢
    rwa [← (e x (by simp [hx])).1, ← (e x (by simp [hx])).2]
  below y hy := let ⟨x, hx, y', h1, h2⟩ := s.below y hy; ⟨x, hx, y', by rwa [← (e x hx).1], h2⟩
  aside := s.aside

theorem update_ne_none {Z : Type} {V : Z → Type} {T : Tab V} {x y : Z} {v : V x} (e : update T x (some v) y ≠ none) :
    y = x ∨ T y ≠ none := by
  by_cases hy : y = x
  · exact .inl hy
  · rw [update_of_ne hy] at e; exact .inr e
theorem ne_none_update {Z : Type} {V : Z → Type} {T : Tab V} {x y : Z} (v : V x) (e : T y ≠ none) :
    update T x (some v) y ≠ none := by
  by_cases hy : y = x
  · subst hy; simp
  · rwa [update_of_ne hy]

theorem law_ask (x : In p π) (b : σ) (T : TabOne p π) :
    lawWith (lazily In.law h) (ask x) (b, T) = (ro In.law x T).map fun r => (r.1, b, r.2) := lawWith_call _ _ _
theorem law_aside {c : Core p π} {x : In p π} (e : c.route x = none) (b : σ) (T₁ : TabBelow p π) (T₂ : TabOne p π) :
    lawWith (lazily In.law (lazily Records.In.law h)) (routing c x) ((b, T₁), T₂) =
      (ro In.law x T₂).map fun r => (r.1, (b, T₁), r.2) := by
  simp only [routing, e]; exact lawWith_call _ _ _
theorem law_below {c : Core p π} {x : In p π} {y} (e : c.route x = some y) (b : σ) (T₁ : TabBelow p π) (T₂ : TabOne p π) :
    lawWith (lazily In.law (lazily Records.In.law h)) (routing c x) ((b, T₁), T₂) =
      (ro Records.In.law y.1 T₁).map fun r => (c.turn x (cast y.2 r.1), (b, r.2), T₂) := by
  simp only [routing, e]
  rw [lawWith_map, lawWith_call]
  show (((ro Records.In.law y.1 T₁).map _).map _).map _ = _
  rw [PMF.map_comp, PMF.map_comp]; rfl

/-- A call and its route give one value and keep the tables matched. A value that is new avoids the set B. -/
theorem coupled_call {c : Core p π} (one : ∀ x x' y y', c.route x = some y → c.route x' = some y' → y.1 = y'.1 → x = x')
    (x : In p π) (B : x.Out → Prop) {ε : ℝ≥0∞} (hB : mean x.law (fun v => ind (B v)) ≤ ε) (b : σ) {T T₁ T₂}
    (s : Sync c T T₁ T₂) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1.1 = r.2.1 ∧ Sync c r.2.2 r'.2.1.2 r'.2.2 ∧
        (∀ y, r.2.2 y ≠ none → y = x ∨ T y ≠ none) ∧ (T x = none → ¬ B r.1)) 1 ε
      (lawWith (lazily In.law h) (ask x) (b, T))
      (lawWith (lazily In.law (lazily Records.In.law h)) (routing c x) ((b, T₁), T₂)) := by
  rw [law_ask]
  rcases hx : T x with _ | v
  · rw [ro_none _ hx, PMF.map_comp]
    rcases e : c.route x with _ | y
    · have h2 : T₂ x = none := by_contra fun n => s.aside x n hx
      rw [law_aside h e, ro_none _ h2, PMF.map_comp]
      refine coupled_maps _ B hB _ _ fun v hv => ⟨rfl, rfl, ⟨fun x' w hw => ?_, fun y hy => ?_, fun x' hx' => ?_⟩,
        fun y => update_ne_none, fun _ => hv⟩
      · by_cases hx' : x' = x
        · subst hx'; simpa [look, e] using hw
        · have := s.same x' w (by simpa [update_of_ne hx'] using hw)
          simpa [look, update_of_ne hx'] using this
      · obtain ⟨x', a, b⟩ := s.below y hy; exact ⟨x', ne_none_update v a, b⟩
      · rcases update_ne_none hx' with rfl | a
        · simp
        · exact ne_none_update v (s.aside x' a)
    · have h1 : T₁ y.1 = none := by_contra fun n => by
        obtain ⟨x', a, y', b, c⟩ := s.below _ n
        exact a (one x' x y' y b e c ▸ hx)
      rw [law_below h e, ro_none _ h1, PMF.map_comp, ← law_route e, PMF.map_comp]
      rw [← law_route e, mean_map] at hB
      refine coupled_maps _ (fun v => B (c.turn x (cast y.2 v))) hB _ _ fun v hv => ⟨rfl, rfl,
        ⟨fun x' w hw => ?_, fun y' hy => ?_, fun x' hx' => ne_none_update _ (s.aside x' hx')⟩, fun y => update_ne_none, fun _ => hv⟩
      · by_cases hx' : x' = x
        · subst hx'; simpa [look, e] using hw
        · have := s.same x' w (by simpa [update_of_ne hx'] using hw)
          unfold look at this ⊢
          rcases e' : c.route x' with _ | y'
          · simpa only [e', comp] using this
          · have ne : y'.1 ≠ y.1 := fun n => hx' (one x' x y' y e' e n)
            simpa only [e', comp, update_of_ne ne] using this
      · rcases update_ne_none hy with rfl | a
        · exact ⟨x, by simp, y, e, rfl⟩
        · obtain ⟨x', a, b⟩ := s.below y' a; exact ⟨x', ne_none_update _ a, b⟩
  · have := s.same x v hx
    rw [ro_some _ hx, PMF.pure_map]
    unfold look at this
    rcases e : c.route x with _ | y
    · simp only [e] at this
      rw [law_aside h e, ro_some _ this, PMF.pure_map]
      exact (Coupled.pure ⟨rfl, rfl, s, fun _ => .inr, nofun⟩).mono (fun _ _ r => r) le_rfl zero_le
    · simp only [e] at this
      obtain ⟨v', h1, rfl⟩ := Option.map_eq_some_iff.1 this
      rw [law_below h e, ro_some _ h1, PMF.pure_map]
      exact (Coupled.pure ⟨rfl, rfl, s, fun _ => .inr, nofun⟩).mono (fun _ _ r => r) le_rfl zero_le

/-! ## The record beside the one oracle -/
variable [Inhabited π.kem.CT] [Inhabited π.kem.EK] (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The record kept up with plain calls. -/
def plainly : (x : Service p.N π ⊕ In p π) → Rec p π → Code p π (Two Service.Reply In.Out x × Rec p π)
  | .inl x, r => (·, r) <$> use x
  | .inr x, r => noteG pub mat Γ H E (fun _ x => ask x) x r

theorem fixed_plainly (g : (x : In p π) → x.Out) (x : In p π) (r : Rec p π) (b : σ) :
    ∃ r', lawWith (fixedly g h) (plainly pub mat Γ H E (.inr x) r) b = .pure ((g x, r'), b) := by
  have run {α : Type} (c : Small p π α) (hc : NoDraw c) (v) (hv : fixed (fun y : In p π × (ℕ → Ext Fq) => g y.1) c = .pure v) (r : Rec p π) :
      ∃ r', lawWith (fixedly g h) (c.serve (fun (y : In p π × (ℕ → Ext Fq)) (r : Rec p π) =>
        (fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> ask y.1) r) b = .pure ((v, r'), b) := by
    induction c generalizing r with
    | ret a =>
      obtain rfl : a = v := (PMF.mem_support_pure_iff _ _).1 (hv ▸ (PMF.mem_support_pure_iff a a).2 rfl)
      exact ⟨r, rfl⟩
    | draw => exact hc.elim
    | ask y k ih =>
      obtain ⟨r', e⟩ := ih (g y.1) (hc _) hv (r.after pub mat Γ H E y.1 y.2 (g y.1))
      refine ⟨r', (lawWith_seq _ _ _ _).trans ?_⟩
      rw [lawWith_map, show lawWith (fixedly g h) (ask y.1) b = .pure (g y.1, b) from lawWith_call _ _ _, PMF.pure_map, PMF.pure_bind]
      exact e
  refine run _ (noDraw_expand _ x) _ ?_ r
  unfold expand; split
  · rw [KeyOnly.fixed_bind]; exact (congrArg _ (funext fun _ => rfl)).trans (PMF.bind_const _ (.pure (g _)))
  · rfl

theorem noted_le (P : Code p π α) (b : σ) (φ : α → Prop) :
    mean (lawWith (lazily In.law h) P (b, fun _ => none)) (fun r => ind (φ r.1)) ≤
      mean (lawWith (lazily In.law h) (P.serve (plainly pub mat Γ H E) Rec.empty) (b, fun _ => none)) fun r => ind (φ r.1.1) := by
  let _ : ∀ x : In p π, MeasurableSpace x.Out := fun _ => ⊤
  have _ : ∀ x : In p π, DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ x : In p π, Countable x.Out := fun x => by cases x <;> infer_instance
  have e1 := drawnLazily In.law h P b fun r => ind (φ r.1)
  have e2 := drawnLazily In.law h (P.serve (plainly pub mat Γ H E) Rec.empty) b fun r => ind (φ r.1.1)
  refine e1.le.trans ((lintegral_mono fun g => ?_).trans e2.ge)
  rw [mean_lawWith_serve]
  have := Coupled.run_mean (h := fixedly g h) (h' := under (fixedly g h) (plainly pub mat Γ H E)) (Inv := fun _ b u => u.2 = b) (c := fun _ => 0)
    (κ := 1) (δ := 0) le_rfl (fun x s t n _ e => ?_) (spent_zero P) (s := b) (t := (Rec.empty, b)) rfl
    (F := fun a => ind (φ a)) fun _ => ind_le_one _
  · simpa using this
  · obtain ⟨r, s'⟩ := t
    obtain rfl : s' = s := e
    rw [pow_zero, mul_zero]
    rcases x with x | x
    · have : under (fixedly g h) (plainly pub mat Γ H E) (.inl x) (r, s') = (h x s').map fun a => (a.1, r, a.2) := by
        simp only [under, plainly, use]
        rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
      rw [this]
      have := coupled_maps (Rel := fun a (a' : x.Reply × Rec p π × σ) => a.1 = a'.1 ∧ a'.2.2 = a.2) (h x s') _ (mean_never _) id
        (fun a => (a.1, r, a.2)) fun _ _ => ⟨rfl, rfl⟩
      rwa [PMF.map_id] at this
    · obtain ⟨r', e⟩ := fixed_plainly h pub mat Γ H E g x r s'
      simp only [under, e, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl⟩
end Gyre.Records.Typed
