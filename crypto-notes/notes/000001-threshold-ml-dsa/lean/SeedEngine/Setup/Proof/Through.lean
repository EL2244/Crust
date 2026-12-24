import SeedEngine.Setup.Proof.Goals
/-! A random function read through a map of its inputs is a random function of the inputs themselves, until two inputs that
were asked have one image. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Classical Common Function
open scoped ENNReal
variable {Q Z Z' σ τ α : Type} {R : Q → Type} {V : Z' → Type}

/-- Two hosts that agree until a bad event of the second, for events that read the result and the last state. -/
theorem run_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {E : α → σ → Prop} {E' : α → τ → Prop} (hE : ∀ a s t, Inv s t → E a s → E' a t) {s : σ} {t : τ}
    (hs : Inv s t) :
    mean (lawWith h p s) (fun r => ind (E r.1 r.2)) ≤ mean (lawWith h' p t) fun r => ind (E' r.1 r.2 ∨ Bad r.2) := by
  induction p generalizing s t with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono fun e => .inl (hE a s t hs e)
  | draw p k ih => simp only [lawWith, mean_bind]; exact mean_mono p fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (step x s t hs _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro r r' (b | ⟨e, i⟩)
    · exact (mean_ind_le_one _ _).trans (le_mean _ fun u hu => (ind_pos (.inr (lawWith_inv stays _ b u hu))).ge)
    · rw [← e]; exact ih r.1 i

variable (f : Z → Z') (ν : (z : Z') → PMF (V z))

/-- Two inputs in the table have one image. -/
def Clash (T : Tab fun z => V (f z)) : Prop := ∃ x x', T x ≠ none ∧ T x' ≠ none ∧ x ≠ x' ∧ f x = f x'
/-- The table `T'` of images holds the entries of `T` and no others. -/
def Image (T' : Tab V) (T : Tab fun z => V (f z)) : Prop :=
  (∀ x, T x ≠ none → T' (f x) = T x) ∧ ∀ y, T' y ≠ none → ∃ x, f x = y ∧ T x ≠ none

theorem image_none : Image f (V := V) (fun _ => none) fun _ => none := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
theorem Clash.grows {T U : Tab fun z => V (f z)} (c : Clash f T) (g : Grows T U) : Clash f U := by
  obtain ⟨a, b, ha, hb, hab⟩ := c
  have keep {z} (hz : T z ≠ none) : U z ≠ none := by
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 hz
    rw [g z v e]; simp
  exact ⟨a, b, keep ha, keep hb, hab⟩

/-- One call. -/
theorem through_step (x : Z) {T' : Tab V} {T : Tab fun z => V (f z)} (i : Image f T' T) :
    Coupled (fun r r' => Clash f r'.2 ∨ r.1 = r'.1 ∧ Image f r.2 r'.2) 1 0 (ro ν (f x) T')
      (ro (V := fun z => V (f z)) (fun z => ν (f z)) x T) := by
  obtain ⟨h1, h2⟩ := i
  cases hx : T x with
  | some v =>
    rw [ro_some _ hx, ro_some _ ((h1 x (by simp [hx])).trans hx)]
    exact .pure (.inr ⟨rfl, h1, h2⟩)
  | none =>
    rw [ro_none _ hx]
    cases hy : T' (f x) with
    | some w =>
      obtain ⟨z, hz, hz'⟩ := h2 (f x) (by simp [hy])
      have ne : z ≠ x := fun c => hz' (c ▸ hx)
      refine .of_forall _ fun b hb a => .inl ?_
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      exact ⟨z, x, by dsimp only; rwa [update_of_ne ne], by simp, ne, hz⟩
    | none =>
      rw [ro_none _ hy]
      refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro v _ rfl
      refine .inr ⟨rfl, fun z hz => ?_, fun y hy' => ?_⟩ <;> dsimp only at *
      · by_cases c : z = x
        · subst c; rw [update_self, update_self]
        · rw [update_of_ne c] at hz ⊢
          have ne : f z ≠ f x := fun c' => by
            have : T' (f z) ≠ none := by rwa [h1 z hz]
            exact this (by rw [show T' (f z) = none ↔ T' (f x) = none by rw [c']]; exact hy)
          rw [update_of_ne ne, h1 z hz]
      · by_cases c : y = f x
        · exact ⟨x, c.symm, by simp⟩
        · rw [update_of_ne c] at hy'
          obtain ⟨z, a, b⟩ := h2 y hy'
          exact ⟨z, a, by rwa [update_of_ne fun c' : z = x => b (c' ▸ hx)]⟩

/-- **A whole run over the random function alone.** -/
theorem through_le (p : Prog Z (fun z => V (f z)) α) (E : α → Prop) {T' : Tab V} {T : Tab fun z => V (f z)} (i : Image f T' T) :
    mean (lawWith (ro ν) (p.via fun z => call (f z)) T') (fun r => ind (E r.1)) ≤
      mean (lawWith (ro (V := fun z => V (f z)) fun z => ν (f z)) p T) fun r => ind (E r.1 ∨ Clash f r.2) := by
  rw [lawWith_via]
  refine run_until (Inv := Image f) (E := fun a _ => E a) (E' := fun a _ => E a)
    (fun x t b r hr => b.grows f (ro_grows _ hr)) (fun x s t i => ?_) p (fun _ _ _ _ e => e) i
  rw [lawWith_call]
  exact through_step f ν x i

/-- Calls of the second kind pass through the map. -/
def thru : (c : Q ⊕ Z) → Prog (Q ⊕ Z') (Two R V) (Two R (fun z => V (f z)) c)
  | .inl y => .ask (.inl y) .ret
  | .inr z => .ask (.inr (f z)) .ret

theorem under_keeps_inl {Y : Type} {W : Y → Type} (μ : (y : Y) → PMF (W y)) (h : (x : Q) → σ → PMF (R x × σ)) (y : Q)
    (T : Tab W) (s : σ) : under h (keeps μ) (.inl y) (T, s) = (h y s).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_keeps_inr {Y : Type} {W : Y → Type} (μ : (y : Y) → PMF (W y)) (h : (x : Q) → σ → PMF (R x × σ)) (y : Y)
    (T : Tab W) (s : σ) : under h (keeps μ) (.inr y) (T, s) = (ro μ y T).map fun r => (r.1, r.2, s) := by
  cases e : T y with
  | some v => simp only [under, keeps, e, ro_some μ e, PMF.pure_map]; exact PMF.pure_map _ _
  | none => simp only [under, keeps, e, ro_none μ e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

/-- **A whole run with a private random function,** beside any host for the other calls. -/
theorem thru_le (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R fun z => V (f z)) α) (E : α → σ → Prop)
    {T' : Tab V} {T : Tab fun z => V (f z)} (i : Image f T' T) (s : σ) :
    mean (lawWith h ((p.via (thru f)).serve (keeps ν) T') s) (fun r => ind (E r.1.1 r.2)) ≤
      mean (lawWith h (p.serve (keeps (V' := fun z => V (f z)) fun z => ν (f z)) T) s) fun r =>
        ind (E r.1.1 r.2 ∨ Clash f r.1.2) := by
  rw [serve_via, mean_lawWith_serve, mean_lawWith_serve]
  refine run_until (Inv := fun (u : Tab V × σ) (u' : (Tab fun z => V (f z)) × σ) => u.2 = u'.2 ∧ Image f u.1 u'.1)
    (Bad := fun u' => Clash f u'.1) (E := fun a u => E a u.2) (E' := fun a u => E a u.2) ?_ ?_ p
    (fun _ _ _ k e => k.1 ▸ e) ⟨rfl, i⟩
  · rintro (y | x) ⟨T, e⟩ b r hr
    · rw [under_keeps_inl] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact b
    · rw [under_keeps_inr] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact Clash.grows f b (ro_grows _ hu)
  · rintro (y | x) ⟨T', e⟩ ⟨T, _⟩ ⟨rfl, i⟩
    · have : under h (fun x s => (thru (R := R) (V := V) f x).serve (keeps ν) s) (.inl y) (T', e) =
          under h (keeps ν) (.inl y) (T', e) := by
        simp only [under, thru, Prog.serve]; congr 2
      rw [this, under_keeps_inl, under_keeps_inl]
      exact .map ((Coupled.refl _).mono (fun a b c => c ▸ .inr ⟨rfl, rfl, i⟩) le_rfl le_rfl)
    · have : under h (fun x s => (thru (R := R) (V := V) f x).serve (keeps ν) s) (.inr x) (T', e) =
          under h (keeps ν) (.inr (f x)) (T', e) := by
        simp only [under, thru, Prog.serve]; congr 2; exact bind_pure (m := Prog Q R) _
      rw [this, under_keeps_inr, under_keeps_inr]
      exact .map ((through_step f ν x i).mono (fun a b c => c.imp id fun k => ⟨k.1, rfl, k.2⟩) le_rfl le_rfl)

end SeedEngine.Setup.Proof
