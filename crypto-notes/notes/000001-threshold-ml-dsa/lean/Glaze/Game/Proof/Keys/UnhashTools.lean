import Glaze.Game.Proof.Keys.Plan
/-! # Private oracles above or below a host, and tables that hold allowed points alone -/
noncomputable section
namespace Glaze.Game.OnKeys.Unhash
open Common hiding Vec
open Common.Channels Function Classical
open scoped ENNReal
variable {Q Q' Z S σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {Y : S → Type} (ν : (z : Z) → PMF (V z))

/-- Answers the calls in the middle from a table, and passes the others on. -/
def inside : (x : Q ⊕ Z ⊕ S) → ((z : Z) → Option (V z)) → Prog (Q ⊕ S) (Two R Y) (Two R (Two V Y) x × ((z : Z) → Option (V z)))
  | .inl x, T => .ask (.inl x) fun r => .ret (r, T)
  | .inr (.inl z), T => keeps (V := Two R Y) ν (.inr z) T
  | .inr (.inr y), T => .ask (.inr y) fun r => .ret (r, T)
/-- The host `h`, which passes the calls in the middle on. -/
def past (h : (x : Q ⊕ S) → σ → Prog Q' R' (Two R Y x × σ)) : (x : Q ⊕ Z ⊕ S) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R (Two V Y) x × σ)
  | .inl x, t => (h (.inl x) t).via fun y => .ask (.inl y) .ret
  | .inr (.inl z), t => .ask (.inr z) fun r => .ret (r, t)
  | .inr (.inr y), t => (h (.inr y) t).via fun y => .ask (.inl y) .ret
theorem keeps_left (p : Prog Q' R' α) (T) : (p.via fun y => (.ask (.inl y) .ret : Prog _ (Two R' V) _)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem past_serve (h : (x : Q ⊕ S) → σ → Prog Q' R' (Two R Y x × σ)) (p : Prog _ (Two R (Two V Y)) α) (t : σ) (T) :
    (p.serve (past h) t).serve (keeps ν) T = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (inside ν) T).serve h t := by
  induction p using Prog.induction_do generalizing t T with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, ih]
    rcases x with x | z | y
    · rw [past, keeps_left, bind_map_left, show inside ν (.inl x) T = (·, T) <$> call (R := Two R Y) (.inl x) from rfl, serve_map, serve_call,
        bind_map_left]
    · cases hT : T z with
      | some v =>
        have a : (past h (.inr (.inl z)) t).serve (keeps ν) T = pure ((v, t), T) := by
          show (keeps (V := R') ν (.inr z) T).bind _ = _; simp only [keeps, hT]; rfl
        have b : inside (R := R) (Y := Y) ν (.inr (.inl z)) T = pure (v, T) := by simp only [inside, keeps, hT]
        rw [a, b]; rfl
      | none =>
        have a : (past h (.inr (.inl z)) t).serve (keeps ν) T = (fun v => ((v, t), update T z (some v))) <$> sample (ν z) := by
          show (keeps (V := R') ν (.inr z) T).bind _ = _; simp only [keeps, hT]; rfl
        have b : inside (R := R) (Y := Y) ν (.inr (.inl z)) T = (fun v => (v, update T z (some v))) <$> sample (ν z) := by
          simp only [inside, keeps, hT]
        rw [a, b]; rfl
    · rw [past, keeps_left, bind_map_left, show inside ν (.inr (.inr y)) T = (·, T) <$> call (R := Two R Y) (.inr y) from rfl, serve_map,
        serve_call, bind_map_left]
theorem inside_serve (μ : (y : S) → PMF (Y y)) (ν' : (z : Z ⊕ S) → PMF (Two V Y z)) (e₁ : ∀ z, ν' (.inl z) = ν z) (e₂ : ∀ y, ν' (.inr y) = μ y)
    (p : Prog _ (Two R (Two V Y)) α) (W : (z : Z ⊕ S) → Option (Two V Y z)) :
    (p.serve (inside ν) fun z => W (.inl z)).serve (keeps μ) (fun y => W (.inr y)) =
      (fun r => ((r.1, fun z => r.2 (.inl z)), fun y => r.2 (.inr y))) <$> p.serve (keeps ν') W := by
  induction p using Prog.induction_do generalizing W with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases x with x | z | y
    · exact congrArg (Prog.ask x) (funext fun r => ih r W)
    · cases hT : W (.inl z) with
      | some v =>
        have a : inside (R := R) (Y := Y) ν (.inr (.inl z)) (fun z => W (.inl z)) = pure (v, fun z => W (.inl z)) := by
          simp only [inside, keeps, hT]
        have b : keeps (V := R) ν' (.inr (.inl z)) W = pure (v, W) := by simp only [keeps, hT]
        rw [a, b]; exact ih v W
      | none =>
        have a : inside (R := R) (Y := Y) ν (.inr (.inl z)) (fun z => W (.inl z)) =
            (fun v => (v, update (fun z => W (.inl z)) z (some v))) <$> sample (ν z) := by simp only [inside, keeps, hT]
        have b : keeps (V := R) ν' (.inr (.inl z)) W = (fun v => (v, update W (.inl z) (some v))) <$> sample (ν z) := by
          simp only [keeps, hT, e₁]; congr; funext v; congr; exact Subsingleton.elim _ _
        rw [a, b]
        refine congrArg (Prog.draw _) (funext fun v => .trans ?_ (ih v (update W (.inl z) (some v))))
        have c : (update (fun z => W (.inl z)) z (some v) : (z : Z) → Option (V z)) = fun x => update W (.inl z) (some v) (.inl x) :=
          funext fun x => by
            by_cases c : x = z
            · subst c; simp
            · rw [update_of_ne c, update_of_ne (by simpa using c)]
        have d : (fun y => W (.inr y) : (y : S) → Option (Y y)) = fun x => update W (.inl z) (some v) (.inr x) :=
          funext fun x => by rw [update_of_ne (by simp)]
        rw [← c, ← d]; rfl
    · cases hT : W (.inr y) with
      | some v =>
        have a : (inside (R := R) ν (.inr (.inr y)) fun z => W (.inl z)).serve (keeps μ) (fun y => W (.inr y)) =
            pure ((v, fun z => W (.inl z)), fun y => W (.inr y)) := by
          show (keeps (V := R) μ (.inr y) _).bind _ = _; simp only [keeps, hT]; rfl
        have b : keeps (V := R) ν' (.inr (.inr y)) W = pure (v, W) := by simp only [keeps, hT]
        rw [a, b]; exact ih v W
      | none =>
        have a : (inside (R := R) ν (.inr (.inr y)) fun z => W (.inl z)).serve (keeps μ) (fun y => W (.inr y)) =
            (fun v => ((v, fun z => W (.inl z)), update (fun y => W (.inr y)) y (some v))) <$> sample (μ y) := by
          show (keeps (V := R) μ (.inr y) _).bind _ = _; simp only [keeps, hT]; rfl
        have b : keeps (V := R) ν' (.inr (.inr y)) W = (fun v => (v, update W (.inr y) (some v))) <$> sample (μ y) := by
          simp only [keeps, hT, e₂]; congr; funext v; congr; exact Subsingleton.elim _ _
        rw [a, b]
        refine congrArg (Prog.draw _) (funext fun v => .trans ?_ (ih v (update W (.inr y) (some v))))
        have c : (update (fun y => W (.inr y)) y (some v) : (y : S) → Option (Y y)) = fun x => update W (.inr y) (some v) (.inr x) :=
          funext fun x => by
            by_cases c : x = y
            · subst c; simp
            · rw [update_of_ne c, update_of_ne (by simpa using c)]
        have d : (fun z => W (.inl z) : (z : Z) → Option (V z)) = fun x => update W (.inr y) (some v) (.inl x) :=
          funext fun x => by rw [update_of_ne (by simp)]
        rw [← c, ← d]; rfl

/-! ## Allowed calls -/
variable {ok : Q → Prop} {ok' : Q' → Prop}
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only ok p) (hf : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw μ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {p : Prog Q R α} (f : α → β) (h : Only ok p) : Only ok (f <$> p) := only_bind h fun _ => trivial
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_via {p : Prog Q R α} {g : (x : Q) → Prog Q' R' (R x)} (h : Only ok p) (hg : ∀ x, ok x → Only ok' (g x)) : Only ok' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact only_bind (hg x h.1) fun r => ih r (h.2 r)
theorem only_serve {p : Prog Q R α} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Only ok p) (hg : ∀ x s, ok x → Only ok' (g x s)) (s : σ) :
    Only ok' (p.serve g s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact only_bind (hg x s h.1) fun r => ih r.1 (h.2 r.1) r.2
theorem only_mapM {ι : Type} {f : ι → Prog Q R α} (h : ∀ i, Only ok (f i)) : ∀ l : List ι, Only ok (l.mapM f)
  | [] => trivial
  | i :: l => by rw [List.mapM_cons]; exact only_bind (h i) fun _ => only_bind (only_mapM h l) fun _ => trivial
/-- A table that serves allowed calls alone holds allowed points alone. -/
theorem only_table {X W : Type} [Fintype W] [Nonempty W] (E : Env Q R) {good : X → Prop} {p : Prog (Q ⊕ X) (Two R fun _ => W) α}
    (h : Only (Sum.elim (fun _ => True) good) p) (T : X → Option W) (e : E.σ) (hT : ∀ x, T x ≠ none → good x) :
    ∀ r ∈ (lawWith E.answer (p.serve (keeps fun _ => Common.unif W) T) e).support, ∀ x, r.1.2 x ≠ none → good x := by
  induction p generalizing T e with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact hT
  | draw μ k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) T e hT r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    refine ih _ (h.2 _) _ _ ?_ r hr
    rcases x with x | x
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact hT
    · simp only [keeps] at hy
      split at hy
      · rw [mem_lawWith_pure.1 hy]; exact hT
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
        intro z hz
        by_cases c : z = x
        · exact c ▸ h.1
        · exact hT z (by simpa only [update_of_ne c] using hz)
theorem rand_left {X W : Type} [Fintype W] [Nonempty W] (E : Env Q R) (p : Prog Q R α) (T : X → Option W) (e : E.σ) :
    lawWith (MoulinUnaided.EngineWire.rand E X W) (p.via fun y => .ask (.inl y) .ret) (T, e) = (lawWith E.answer p e).map fun r => (r.1, T, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := E.answer) (fun e => (T, e)) fun x e => ?_]
  exact ((lawWith_call _ (Sum.inl x) _).trans (under_keeps_inl E ..)).symm

end Glaze.Game.OnKeys.Unhash
