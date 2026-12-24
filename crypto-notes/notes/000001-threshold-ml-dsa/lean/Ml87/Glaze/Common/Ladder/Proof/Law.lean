import Ml87.Glaze.Common.Hardness
-- A copy of `Common.Ladder.Proof.Law`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Rules for computing with programs and their distributions -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind, ih]
  | ask x k ih => simp only [Prog.bind, ih]
theorem bind_bind (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind, ih]
  | ask x k ih => simp only [Prog.bind, ih]
instance lawful : LawfulMonad (Prog Q R) := LawfulMonad.mk' _
  (id_map := fun p => bind_ret p) (pure_bind := fun _ _ => rfl) (bind_assoc := bind_bind)
theorem bind_def (p : Prog Q R α) (f : α → Prog Q R β) : p >>= f = p.bind f := rfl
theorem sample_bind (p : PMF α) (f : α → Prog Q R β) : sample p >>= f = .draw p f := rfl
/-! ## Hosts -/
variable (h : (x : Q) → σ → PMF (R x × σ))
@[simp] theorem lawWith_pure (a : α) (s : σ) : lawWith h (pure a) s = .pure (a, s) := rfl
theorem lawWith_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => simp [bind_def, Prog.bind, lawWith]
  | draw p k ih => simp only [bind_def, Prog.bind, lawWith, PMF.bind_bind] at *; simp only [ih]
  | ask x k ih => simp only [bind_def, Prog.bind, lawWith, PMF.bind_bind] at *; simp only [ih]
theorem lawWith_map (f : α → β) (p : Prog Q R α) (s : σ) :
    lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, lawWith_bind]; rfl
@[simp] theorem lawWith_sample_bind (p : PMF α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (sample p >>= f) s = p.bind fun a => lawWith h (f a) s := rfl
theorem lawWith_sample (p : PMF α) (s : σ) : lawWith h (sample p) s = p.map (·, s) := rfl
theorem lawWith_call (x : Q) (s : σ) : lawWith h (call x) s = h x s := by
  simp [call, lawWith]
/-- A host that is a program, run under a host below, is one host on both states. -/
theorem lawWith_serve (g : (x : Q') → τ → PMF (R' x × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ)
    (t : τ) : lawWith g (p.serve k s) t =
      (lawWith (fun x (st : σ × τ) => (lawWith g (k x st.1) st.2).map fun r => (r.1.1, r.1.2, r.2)) p (s, t)).map
        fun r => ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => simp [Prog.serve, lawWith, PMF.pure_map]
  | draw p f ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x f ih =>
    simp only [Prog.serve, lawWith, PMF.map_bind, PMF.bind_map]
    rw [← bind_def, lawWith_bind]; simp only [ih]; rfl

/-! ## Programs with one distribution under every host -/
/-- The two programs give one joint distribution of result and state under every host. -/
def Same (p p' : Prog Q R α) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, lawWith h p s = lawWith h p' s
namespace Same
@[refl] theorem refl (p : Prog Q R α) : Same p p := fun _ _ _ => rfl
theorem trans {p p' p'' : Prog Q R α} (e : Same p p') (e' : Same p' p'') : Same p p'' := fun σ h s => (e σ h s).trans (e' σ h s)
instance : Trans (Same (Q := Q) (R := R) (α := α)) Same Same := ⟨trans⟩
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (e : Same p p') (e' : ∀ a, Same (f a) (f' a)) :
    Same (p >>= f) (p' >>= f') := fun σ h s => by
  rw [lawWith_bind, lawWith_bind, e]; exact congrArg _ (funext fun r => e' _ _ _ _)
theorem right (p : Prog Q R α) {f f' : α → Prog Q R β} (e' : ∀ a, Same (f a) (f' a)) : Same (p >>= f) (p >>= f') :=
  bind (refl p) e'
theorem sample_pure (a : α) (f : α → Prog Q R β) : Same (sample (pure a) >>= f) (f a) := fun σ h s => by
  simp only [lawWith_sample_bind]; exact PMF.pure_bind _ _
theorem sample_bind (p : PMF α) (g : α → PMF β) (f : β → Prog Q R γ) :
    Same (sample (p >>= g) >>= f) (sample p >>= fun a => sample (g a) >>= f) := fun σ h s => by
  simp only [lawWith_sample_bind]; exact PMF.bind_bind _ _ _
theorem law {p p' : Prog Q R α} (e : Same p p') (E : Env Q R) : E.law p = E.law p' := by
  unfold Env.law; simp only [e _ E.answer]
theorem pr {p p' : Prog Q R Prop} (e : Same p p') (E : Env Q R) : E.Pr p = E.Pr p' := by
  unfold Env.Pr; rw [e.law]
end Same
/-! ## Probabilities of success -/
/-- The probability of a true result from the state `s`. -/
def win (p : Prog Q R Prop) (s : σ) : ℝ≥0∞ := ((lawWith h p s).map Prod.fst) True
theorem win_bind (p : Prog Q R α) (f : α → Prog Q R Prop) (s : σ) :
    win h (p >>= f) s = ∑' r, lawWith h p s r * win h (f r.1) r.2 := by
  simp only [win, lawWith_bind, PMF.map_bind, PMF.bind_apply]
theorem win_pure (a : Prop) (s : σ) : win h (pure a) s = if a then 1 else 0 := by
  simp only [win, lawWith_pure, PMF.pure_map, PMF.pure_apply, eq_iff_iff, true_iff]
theorem win_eq_measure (p : Prog Q R Prop) (s : σ) : win h p s = (lawWith h p s).toOuterMeasure {r | r.1} := by
  rw [win, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1; ext r; simp
theorem law_true (E : Env Q R) (p : Prog Q R Prop) : E.law p True = ∑' s, E.start s * win E.answer p s := by
  simp only [Env.law, PMF.bind_apply, win]
theorem law_ne_top (E : Env Q R) (p : Prog Q R Prop) : E.law p True ≠ ⊤ := PMF.apply_ne_top _ _
theorem pr_mono (E : Env Q R) {p p' : Prog Q R Prop} (e : ∀ s, win E.answer p s ≤ win E.answer p' s) : E.Pr p ≤ E.Pr p' := by
  refine ENNReal.toReal_mono (law_ne_top E p') ?_
  rw [law_true, law_true]; exact ENNReal.tsum_le_tsum fun s => by gcongr; exact e s
theorem win_bind_mono (p : Prog Q R α) {f f' : α → Prog Q R Prop} (s : σ)
    (e : ∀ r ∈ (lawWith h p s).support, win h (f r.1) r.2 ≤ win h (f' r.1) r.2) : win h (p >>= f) s ≤ win h (p >>= f') s := by
  rw [win_bind, win_bind]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (lawWith h p s).support
  · gcongr; exact e r hr
  · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul, zero_mul]
/-- If every result in the support is true, the program wins for sure. -/
theorem win_eq_one {p : Prog Q R Prop} {s : σ} (e : ∀ r ∈ (lawWith h p s).support, r.1) : win h p s = 1 := by
  rw [win_eq_measure, PMF.toOuterMeasure_apply_eq_one_iff]; exact e
/-! ## The laws on random and on fixed oracles -/
theorem lawWith_random {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : (z : Z) → Option (V z)) :
    (lawWith (Env.random ν).answer p T).map Prod.fst = lazy ν p T := by
  induction p generalizing T with
  | ret a => simp [lawWith, lazy, PMF.pure_map]
  | draw p k ih => simp only [lawWith, lazy, PMF.map_bind, ih]
  | ask x k ih =>
    show PMF.map _ (PMF.bind (match T x with | some v => .pure (v, T) | none => (ν x).map fun v => (v, update T x (some v)))
      fun r => lawWith (Env.random ν).answer (k r.1) r.2) = _
    rw [lazy, PMF.map_bind]; simp only [ih]
    cases T x <;> simp [PMF.bind_map, Function.comp_def]
theorem law_random {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) :
    (Env.random ν).law p = lazy ν p fun _ => none := by
  rw [← lawWith_random]; exact PMF.pure_bind _ _
theorem law_eq_lazy (p : P α) (T) : law p T = lazy (fun _ => unif Out) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [law, lazy, ih]
  | ask x k ih => rw [law, lazy]; cases T x <;> simp only [ih]; congr!
theorem rom_pr (p : P Prop) : World.rom.Pr p = Pr p := by
  rw [Pr, law_eq_lazy, ← law_random]; rfl

/-! ## Counts of calls -/
theorem calls_sample {o : Q → Bool} (p : PMF α) (n : ℕ) : (sample p : Prog Q R α).Calls o n := fun _ => trivial
end Common.Ladder
