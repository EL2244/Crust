import Common.Channels.Statement
import Common.Channels.Proof.Until
import Common.Tools.OracleTable
/-! # Private random oracles under other names

A table that is read through a map of its points is a table on the first points, but for two points with one image. Two tables
are one table, and a PRF under keys is a table of keys. -/
noncomputable section
namespace Graupel.Keygen.Links.Tables
open Classical Function Common Common.Channels
open scoped ENNReal
variable {O O' Q Z Z' α : Type} {RO : O → Type} {RO' : O' → Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} (E : Env O RO)
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem under_inl (y : O) (T : Tab V) (e : E.σ) :
    under E.answer (keeps ν) (.inl y) (T, e) = (E.answer y e).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_some {z : Z} {T : Tab V} {v : V z} (h : T z = some v) (e : E.σ) :
    under E.answer (keeps ν) (.inr z) (T, e) = .pure (v, T, e) := by
  simp only [under, keeps, h]; exact PMF.pure_map _ _
theorem under_none {z : Z} {T : Tab V} (h : T z = none) (e : E.σ) :
    under E.answer (keeps ν) (.inr z) (T, e) = (ν z).map fun v => (v, update T z (some v), e) := by
  simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

/-! ## A map of points -/
variable (f : Z → Z') (φ : (z : Z) → V' (f z) → V z)
/-- The point z is read at f z, and its value passes through φ. -/
def pass : (c : O ⊕ Z) → Prog (O ⊕ Z') (Two RO V') (Two RO V c)
  | .inl y => .ask (.inl y) .ret | .inr z => .ask (.inr (f z)) fun v => .ret (φ z v)
def Clash (T : Tab V) : Prop := ∃ x x', T x ≠ none ∧ T x' ≠ none ∧ x ≠ x' ∧ f x = f x'
theorem pass_le (hφ : ∀ z, (ν' (f z)).map (φ z) = ν z) (D : Prog (O ⊕ Z) (Two RO V) Prop) (e : E.σ) :
    mean (lawWith E.answer (aside ν' (D.via (pass f φ))) e) (fun r => ind r.1) ≤
      mean (lawWith E.answer (D.serve (keeps ν) fun _ => none) e) fun r => ind (r.1.1 ∨ Clash f r.1.2) := by
  rw [aside, mean_lawWith_map, serve_via, mean_lawWith_serve, mean_lawWith_serve]
  refine run_until (Inv := fun (u : Tab V' × E.σ) (u' : Tab V × E.σ) => u.2 = u'.2 ∧
      (∀ x, u'.1 x ≠ none → (u.1 (f x)).map (φ x) = u'.1 x) ∧ ∀ y, u.1 y ≠ none → ∃ x, f x = y ∧ u'.1 x ≠ none)
    (Bad := fun u' => Clash f u'.1) ?_ ?_ D ⟨rfl, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  · rintro (y | x) ⟨T, e⟩ ⟨a, b, ha, hb, hab⟩ r hr
    · rw [under_inl] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨a, b, ha, hb, hab⟩
    · cases hx : T x with
      | some v =>
        rw [under_some E hx] at hr
        cases (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨a, b, ha, hb, hab⟩
      | none =>
        rw [under_none E hx] at hr
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        have keep {z} (hz : T z ≠ none) : update T x (some v) z ≠ none := by
          rw [update_of_ne fun c : z = x => hz (c ▸ hx)]; exact hz
        exact ⟨a, b, keep ha, keep hb, hab⟩
  · rintro (y | x) ⟨T', e⟩ ⟨T, _⟩ ⟨rfl, h1, h2⟩
    · have : under E.answer (fun x s => (pass (RO := RO) f φ x).serve (keeps ν') s) (.inl y) (T', e) =
          (E.answer y e).map fun r => (r.1, T', r.2) := under_inl (ν := ν') E y T' e
      rw [this, under_inl]
      exact .map ((Coupled.refl _).mono (fun a b c => c ▸ .inr ⟨rfl, rfl, h1, h2⟩) le_rfl le_rfl)
    · have : under E.answer (fun x s => (pass (RO := RO) f φ x).serve (keeps ν') s) (.inr x) (T', e) =
          (under E.answer (keeps ν') (.inr (f x)) (T', e)).map fun r => (φ x r.1, r.2) := by
        simp only [under, pass, Prog.serve, PMF.map_comp]
        exact (congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..)
      rw [this]
      dsimp only at h1 h2
      cases hx : T x with
      | some v =>
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ((h1 x (by simp [hx])).trans hx)
        rw [under_some E hx, under_some E hw, PMF.pure_map]
        exact .pure (.inr ⟨rfl, rfl, h1, h2⟩)
      | none =>
        rw [under_none E hx]
        cases hy : T' (f x) with
        | some w =>
          obtain ⟨z, hz, hz'⟩ := h2 (f x) (by simp [hy])
          have ne : z ≠ x := fun c => hz' (c ▸ hx)
          refine .of_forall _ fun b hb a => .inl ?_
          obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
          exact ⟨z, x, by dsimp only; rwa [update_of_ne ne], by simp, ne, hz⟩
        | none =>
          rw [under_none E hy, ← hφ, PMF.map_comp, PMF.map_comp]
          refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
          rintro v _ rfl
          refine .inr ⟨rfl, rfl, fun z hz => ?_, fun y hy' => ?_⟩ <;> dsimp only [comp_apply] at *
          · by_cases c : z = x
            · subst c; rw [update_self, update_self]; rfl
            · rw [update_of_ne c] at hz ⊢
              rw [update_of_ne fun c' => hz (by rw [← h1 z hz, show T' (f z) = none from c' ▸ hy]; rfl), h1 z hz]
          · by_cases c : y = f x
            · exact ⟨x, c.symm, by simp⟩
            · rw [update_of_ne c] at hy'
              obtain ⟨z, a, b⟩ := h2 y hy'
              exact ⟨z, a, by rwa [update_of_ne fun c' : z = x => b (c' ▸ hx)]⟩
/-- An injective map of points changes nothing. -/
theorem hop (hφ : ∀ z, (ν' (f z)).map (φ z) = ν z) (hf : Injective f) (Y : Prog Q R Prop)
    {g : (x : Q) → Prog (O ⊕ Z) (Two RO V) (R x)} {g' : (x : Q) → Prog (O ⊕ Z') (Two RO V') (R x)}
    (e : ∀ x, g' x = (g x).via (pass f φ)) : E.Pr (aside ν' (Y.via g')) ≤ E.Pr (aside ν (Y.via g)) := by
  rw [funext e, ← via_via, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun s _ => (pass_le E f φ hφ _ s).trans ?_)
  rw [aside, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun c => c.resolve_right fun ⟨_, _, _, _, ne, e⟩ => ne (hf e)

/-! ## Two tables -/
variable (ν ν') in
def both : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
def left : (c : O ⊕ Z) → Prog (O ⊕ Z ⊕ Z') (Two RO (Two V V')) (Two RO V c)
  | .inl y => .ask (.inl y) .ret | .inr z => .ask (.inr (.inl z)) .ret
/-- The calls of the first family go through g, and those of the second to the second part of one table. -/
def joined (g : (y : O') → Prog (O ⊕ Z) (Two RO V) (RO' y)) : (c : O' ⊕ Z') → Prog (O ⊕ Z ⊕ Z') (Two RO (Two V V')) (Two RO' V' c)
  | .inl y => (g y).via left | .inr z => .ask (.inr (.inr z)) .ret
def split (T : Tab (Two V V')) : Tab V' × Tab V := (fun z => T (.inr z), fun z => T (.inl z))
theorem split_inl [DecidableEq (Z ⊕ Z')] (T : Tab (Two V V')) (z : Z) (v) :
    split (update T (.inl z) v) = ((split T).1, update (split T).2 z v) := by
  refine Prod.ext (funext fun y => by simp only [split]; rw [update_of_ne Sum.inr_ne_inl]) (funext fun y => ?_)
  by_cases c : y = z
  · subst c; simp only [split, update_self]
  · simp only [split]; rw [update_of_ne c, update_of_ne fun e => c (Sum.inl.inj e)]
theorem split_inr [DecidableEq (Z ⊕ Z')] (T : Tab (Two V V')) (z : Z') (v) :
    split (update T (.inr z) v) = (update (split T).1 z v, (split T).2) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => by simp only [split]; rw [update_of_ne Sum.inl_ne_inr])
  by_cases c : y = z
  · subst c; simp only [split, update_self]
  · simp only [split]; rw [update_of_ne c, update_of_ne fun e => c (Sum.inr.inj e)]
theorem serve_left (p : Prog (O ⊕ Z) (Two RO V) α) (T : Tab (Two V V')) :
    (fun r => (r.1, split r.2)) <$> (p.via left).serve (keeps (both ν ν')) T =
      (fun r => (r.1, (split T).1, r.2)) <$> p.serve (keeps ν) (split T).2 := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with y | z
    · exact congrArg (Prog.ask y) (funext fun r => ih r T)
    · show _ <$> (keeps (both ν ν') (.inr (.inl z)) T >>= fun r => ((k r.1).via left).serve _ r.2) =
        _ <$> (keeps ν (.inr z) (split T).2 >>= fun r => (k r.1).serve _ r.2)
      cases h : T (.inl z) with
      | some v => simp only [keeps, h, show (split T).2 z = some v from h]; exact ih v T
      | none =>
        simp only [keeps, h, show (split T).2 z = none from h]
        exact congrArg (Prog.draw _) (funext fun v => (ih v _).trans (by dsimp only; rw [@split_inl _ _ _ _ (_)]; rfl))
theorem aside_aside (g : (y : O') → Prog (O ⊕ Z) (Two RO V) (RO' y)) (p : Prog (O' ⊕ Z') (Two RO' V') α) :
    aside ν ((aside ν' p).via g) = aside (both ν ν') (p.via (joined g)) := by
  rw [aside, aside, aside, via_map, via_serve, serve_map, serve_serve_pair, serve_via]
  rw [show ((fun _ => none, fun _ => none) : Tab V' × Tab V) = split fun _ => none from rfl, ← serve_abs split (h := fun x s => (joined g x).serve (keeps (both ν ν')) s)]
  · simp only [Functor.map_map]
  · rintro (y | z) T
    · refine (serve_left _ T).trans ?_
      simp only [keeps, via_map, via_call, serve_map, Functor.map_map]
    · show _ <$> (keeps (both ν ν') (.inr (.inr z)) T >>= fun r => .ret (r.1, r.2)) = _
      cases h : T (.inr z) with
      | some v => simp only [keeps, h, show (split T).1 z = some v from h]; rfl
      | none =>
        simp only [keeps, h, show (split T).1 z = none from h]
        exact congrArg (Prog.draw _) (funext fun v => congrArg (fun T => Prog.ret (v, T)) (by dsimp only; rw [@split_inr _ _ _ _ (_)]))
theorem aside_aside' (p : Prog ((O ⊕ Z) ⊕ Z') (Two (Two RO V) V') α) :
    aside ν (aside ν' p) = aside (both ν ν') (p.via (joined call)) := by rw [← aside_aside, via_self]

/-! ## Keys -/
variable {H K X Y : Type} [Fintype K] [Nonempty K] (F : K → X → Y)
def byKey : (c : O ⊕ H × X) → Prog (O ⊕ H) (Two RO fun _ => K) (Two RO (fun _ => Y) c)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr y.1) fun k => .ret (F k y.2)
theorem keyed_eq (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) α) :
    Prod.fst <$> D.serve (underKeys F) (fun _ => none) = aside (fun _ => unif K) (D.via (byKey F)) := by
  rw [aside, serve_via]
  refine congrArg (fun h => _ <$> D.serve h _) (funext₂ fun x T => ?_)
  rcases x with y | y
  · rfl
  · simp only [underKeys, Suite.lookup, byKey, Prog.serve, keeps]; cases T y.1 <;> rfl
theorem unif_third {A B C D : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype D]
    [Nonempty D] : (unif (A × B × C × D)).map (·.2.2.1) = unif C := ext_mean fun ψ => by
  rw [mean_map, mean_unif_prod]
  simp only [mean_unif_prod fun y : B × C × D => ψ y.2.1, mean_unif_prod fun y : C × D => ψ y.1, mean_const]
end Graupel.Keygen.Links.Tables
