import MoulinCores.Proof.Wire.Locks.Defs

/-! # General steps: equal until a bad state, reads that are dropped, and tests that read some cells only -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Function Classical
open scoped ENNReal
variable {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type}

/-- Two hosts on states of their own, which a relation couples until the second reaches a bad state. -/
theorem until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : τ → Prop}
    (step : ∀ x s t, Rel s t → ¬ Bad t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (D : Prog Q R Prop) {s : σ} {t : τ} (hs : Bad t ∨ Rel s t) :
    mean (lawWith h D s) (fun r => ind r.1) ≤ mean (lawWith h' D t) fun r => ind r.1 + ind (Bad r.2) := by
  have bad_end (D : Prog Q R Prop) (t) (b : Bad t) : 1 ≤ mean (lawWith h' D t) fun r => ind r.1 + ind (Bad r.2) :=
    le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) stays D b r hr)).symm.le.trans le_add_self
  induction D generalizing s t with
  | ret a => simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b hs
  | ask x k ih =>
    by_cases b : Bad t
    · exact (mean_ind_le_one _ _).trans (bad_end _ t b)
    simp only [lawWith, mean_bind]
    simpa using step x s t (hs.resolve_left b) b (fun r => mean (lawWith h (k r.1) r.2) fun r => ind r.1)
      (fun r => mean (lawWith h' (k r.1) r.2) fun r => ind r.1 + ind (Bad r.2)) (fun _ => mean_ind_le_one _ _) fun r r' e => by
        rcases e with e | ⟨e, e'⟩
        · exact (mean_ind_le_one _ _).trans (bad_end _ _ e)
        · rw [← e]; exact ih _ (.inr e')

variable {ν : (z : Z) → PMF (V z)}
/-- Late draws, for a test at the end that reads the state and the cells. -/
theorem blur_test {k k' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, Blur ν (k x s) (k' x s)) (D : Prog Q R α) (s : σ) (T : Tab V)
    (test : α × σ → Prog Z V Prop) :
    mean (lawWith (under (ro ν) k) D (s, T)) (fun r => lazy ν (test (r.1, r.2.1)) r.2.2 True) =
      mean (lawWith (under (ro ν) k') D (s, T)) fun r => lazy ν (test (r.1, r.2.1)) r.2.2 True := by
  have := congrArg (fun l => mean l ind) (Blur.serve e D s _ test T)
  simpa only [Blur.lazy_seq, mean_bind, mean_ind_true, mean_lawWith_serve] using this

/-- The program calls only points that meet `A`. -/
def Reads (A : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Reads A (k b)
  | .ask z k => A z ∧ ∀ v, Reads A (k v)
theorem Reads.bind {A : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Reads A p) (hf : ∀ a, Reads A (f a)) : Reads A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Reads.map {A : Z → Prop} {p : Prog Z V α} (f : α → β) (hp : Reads A p) : Reads A (f <$> p) := hp.bind fun _ => trivial
theorem lazy_congr {A : Z → Prop} {p : Prog Z V α} (hp : Reads A p) {T T' : Tab V} (e : ∀ z, A z → T z = T' z) :
    lazy ν p T = lazy ν p T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (hp b) e)
  | ask z k ih =>
    rw [lazy, lazy, ← e z hp.1]
    rcases T z with _ | v
    · refine congrArg (ν z).bind (funext fun v => ih v (hp.2 v) fun y hy => ?_)
      by_cases c : y = z
      · subst c; simp
      · simp [update_of_ne c, e y hy]
    · exact ih v (hp.2 v) e
theorem lazy_pure (a : α) (T : Tab V) : lazy ν (pure a) T = .pure a := rfl
/-- The union bound for two tests in a row. -/
theorem lazy_or (a b : Prog Z V Prop) (T : Tab V) :
    lazy ν (a >>= fun x => b >>= fun y => pure (x ∨ y)) T True ≤ lazy ν a T True + lazy ν b T True := by
  have e1 : lazy ν a T = (lazy ν (a >>= fun x => b >>= fun y => pure (x, y)) T).map Prod.fst := by
    simp only [Blur.lazy_seq, PMF.map_bind]
    rw [Blur.lazy_ro, PMF.map]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_pure, PMF.pure_map]; exact (PMF.bind_const _ _).symm
  have e2 : lazy ν b T = (lazy ν (a >>= fun x => b >>= fun y => pure (x, y)) T).map Prod.snd := by
    rw [← Blur.ignored a b T]
    simp only [Blur.lazy_seq, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [Blur.lazy_ro, PMF.map]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_pure, PMF.pure_map]; rfl
  have e3 : lazy ν (a >>= fun x => b >>= fun y => pure (x ∨ y)) T =
      (lazy ν (a >>= fun x => b >>= fun y => pure (x, y)) T).map fun r => r.1 ∨ r.2 := by
    simp only [Blur.lazy_seq, PMF.map_bind]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r => ?_))
    simp only [lazy_pure, PMF.pure_map]
  rw [e1, e2, e3, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_map]
  exact mean_ind_or_le _ _ _

/-- Two counts of calls add up. -/
theorem calls_or {o₁ o₂ : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h₁ : Law.Calls o₁ p a) (h₂ : Law.Calls o₂ p b) :
    Law.Calls (fun x => o₁ x || o₂ x) p (a + b) := by
  have mono {o : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : Law.Calls o p a) (l : a ≤ b) : Law.Calls o p b := by
    induction p generalizing a b with
    | ret _ => trivial
    | draw _ k ih => exact fun c hc => ih c (h c hc) l
    | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
  induction p generalizing a b with
  | ret _ => trivial
  | draw _ k ih => exact fun c hc => ih c (h₁ c hc) (h₂ c hc)
  | ask x k ih =>
    have i₁ := h₁.1; have i₂ := h₂.1
    refine ⟨?_, fun r => mono (ih r (h₁.2 r) (h₂.2 r)) ?_⟩ <;> cases e₁ : o₁ x <;> cases e₂ : o₂ x <;> simp_all <;> omega

section Drops
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
theorem win_drop (w : Touch) (ws : List Touch) (mode : Mode) (D : Env R) : win C C' (w :: ws) mode D = win C C' ws mode D := by
  have := blur_test (ν := Cell.law R) (k := mid C C' (w :: ws) mode) (k' := mid C C' ws mode) (fun x S => Blur.drop _ _) D {}
    (fun _ => none) fun r => pure r.1
  have e (a : Prop) (T : Cells R) : lazy (Cell.law R) (pure a : Code R Prop) T True = ind a := by
    rw [← mean_ind_true]; exact mean_pure _ _
  simp only [e] at this; exact this
theorem lose_drop (w : Touch) (ws : List Touch) (mode : Mode) (D : Env R) : lose C C' (w :: ws) mode D = lose C C' ws mode D :=
  blur_test (ν := Cell.law R) (k := mid C C' (w :: ws) mode) (k' := mid C C' ws mode) (fun x S => Blur.drop _ _) D {}
    (fun _ => none) fun r => anyOf C' r.2 r.2.log
end Drops

end MoulinCores.Wire.Locks
