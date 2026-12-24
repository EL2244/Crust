import Common.Hardness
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
theorem pure_def (a : α) : (pure a : Prog Q R α) = .ret a := rfl
theorem map_def (f : α → β) (p : Prog Q R α) : f <$> p = p.bind fun a => .ret (f a) := rfl
theorem sample_bind (p : PMF α) (f : α → Prog Q R β) : sample p >>= f = .draw p f := rfl
theorem call_bind (x : Q) (f : R x → Prog Q R β) : call x >>= f = .ask x f := rfl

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
theorem of_eq {p p' : Prog Q R α} (e : p = p') : Same p p' := e ▸ refl p
theorem symm {p p' : Prog Q R α} (e : Same p p') : Same p' p := fun σ h s => (e σ h s).symm
theorem trans {p p' p'' : Prog Q R α} (e : Same p p') (e' : Same p' p'') : Same p p'' := fun σ h s => (e σ h s).trans (e' σ h s)
instance : Trans (Same (Q := Q) (R := R) (α := α)) Same Same := ⟨trans⟩
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (e : Same p p') (e' : ∀ a, Same (f a) (f' a)) :
    Same (p >>= f) (p' >>= f') := fun σ h s => by
  rw [lawWith_bind, lawWith_bind, e]; exact congrArg _ (funext fun r => e' _ _ _ _)
theorem right (p : Prog Q R α) {f f' : α → Prog Q R β} (e' : ∀ a, Same (f a) (f' a)) : Same (p >>= f) (p >>= f') :=
  bind (refl p) e'
theorem left {p p' : Prog Q R α} (e : Same p p') (f : α → Prog Q R β) : Same (p >>= f) (p' >>= f) := bind e fun _ => refl _
theorem sample_right (p : PMF α) {f f' : α → Prog Q R β} (e : ∀ a ∈ p.support, Same (f a) (f' a)) :
    Same (sample p >>= f) (sample p >>= f') := fun σ h s => by
  simp only [lawWith_sample_bind]
  ext y; simp only [PMF.bind_apply]
  exact tsum_congr fun a => by
    by_cases ha : a ∈ p.support
    · rw [e a ha]
    · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
theorem sample_pure (a : α) (f : α → Prog Q R β) : Same (sample (pure a) >>= f) (f a) := fun σ h s => by
  simp only [lawWith_sample_bind]; exact PMF.pure_bind _ _
theorem sample_bind (p : PMF α) (g : α → PMF β) (f : β → Prog Q R γ) :
    Same (sample (p >>= g) >>= f) (sample p >>= fun a => sample (g a) >>= f) := fun σ h s => by
  simp only [lawWith_sample_bind]; exact PMF.bind_bind _ _ _
theorem sample_map (p : PMF α) (g : α → β) (f : β → Prog Q R γ) :
    Same (sample (g <$> p) >>= f) (sample p >>= fun a => f (g a)) := fun σ h s => by
  simp only [lawWith_sample_bind]; exact PMF.bind_map _ _ _
/-- A draw commutes with any program that does not read it. -/
theorem sample_comm (p : PMF α) (x : Prog Q R β) (f : α → β → Prog Q R γ) :
    Same (sample p >>= fun a => x >>= f a) (x >>= fun b => sample p >>= fun a => f a b) := fun σ h s => by
  rw [lawWith_sample_bind, lawWith_bind]; simp only [lawWith_sample_bind]; simp only [lawWith_bind]; exact PMF.bind_comm _ _ _
theorem sample_const (p : PMF α) (x : Prog Q R β) : Same (sample p >>= fun _ => x) x := fun σ h s => by
  simp only [lawWith_sample_bind]; exact PMF.bind_const _ _
theorem law {p p' : Prog Q R α} (e : Same p p') (E : Env Q R) : E.law p = E.law p' := by
  unfold Env.law; simp only [e _ E.answer]
theorem pr {p p' : Prog Q R Prop} (e : Same p p') (E : Env Q R) : E.Pr p = E.Pr p' := by
  unfold Env.Pr; rw [e.law]
end Same
/-- A program with no call is a draw. -/
theorem exists_sample {p : Prog Q R α} (hp : p.Calls (fun _ => true) 0) : ∃ κ : PMF α, Same p (sample κ) := by
  induction p with
  | ret a => exact ⟨pure a, fun σ h s => by rw [lawWith_sample]; exact (PMF.pure_map (·, s) a).symm⟩
  | draw p k ih =>
    choose κ hκ using fun b => ih b (hp b)
    refine ⟨p.bind κ, fun σ h s => ?_⟩
    rw [lawWith_sample, PMF.map_bind]; exact congrArg _ (funext fun b => hκ b σ h s)
  | ask x k ih => exact absurd hp.1 (by simp)

/-! ## Probabilities of success -/
/-- The probability of a true result from the state `s`. -/
def win (p : Prog Q R Prop) (s : σ) : ℝ≥0∞ := ((lawWith h p s).map Prod.fst) True
theorem win_le_one (p : Prog Q R Prop) (s : σ) : win h p s ≤ 1 := PMF.coe_le_one _ _
theorem win_bind (p : Prog Q R α) (f : α → Prog Q R Prop) (s : σ) :
    win h (p >>= f) s = ∑' r, lawWith h p s r * win h (f r.1) r.2 := by
  simp only [win, lawWith_bind, PMF.map_bind, PMF.bind_apply]
theorem win_sample_bind (p : PMF α) (f : α → Prog Q R Prop) (s : σ) :
    win h (sample p >>= f) s = ∑' a, p a * win h (f a) s := by
  simp only [win, lawWith_sample_bind, PMF.map_bind, PMF.bind_apply]
theorem win_pure (a : Prop) (s : σ) : win h (pure a) s = if a then 1 else 0 := by
  simp only [win, lawWith_pure, PMF.pure_map, PMF.pure_apply, eq_iff_iff, true_iff]
theorem win_eq_measure (p : Prog Q R Prop) (s : σ) : win h p s = (lawWith h p s).toOuterMeasure {r | r.1} := by
  rw [win, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1; ext r; simp
theorem law_true (E : Env Q R) (p : Prog Q R Prop) : E.law p True = ∑' s, E.start s * win E.answer p s := by
  simp only [Env.law, PMF.bind_apply, win]
theorem pr_eq (E : Env Q R) (p : Prog Q R Prop) : E.Pr p = (∑' s, E.start s * win E.answer p s).toReal := by
  rw [Env.Pr, law_true]
theorem law_ne_top (E : Env Q R) (p : Prog Q R Prop) : E.law p True ≠ ⊤ := PMF.apply_ne_top _ _
theorem pr_nonneg (E : Env Q R) (p : Prog Q R Prop) : 0 ≤ E.Pr p := ENNReal.toReal_nonneg
theorem pr_le_one (E : Env Q R) (p : Prog Q R Prop) : E.Pr p ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
theorem pr_mono (E : Env Q R) {p p' : Prog Q R Prop} (e : ∀ s, win E.answer p s ≤ win E.answer p' s) : E.Pr p ≤ E.Pr p' := by
  refine ENNReal.toReal_mono (law_ne_top E p') ?_
  rw [law_true, law_true]; exact ENNReal.tsum_le_tsum fun s => by gcongr; exact e s
theorem pr_le_add (E : Env Q R) {p p' p'' : Prog Q R Prop}
    (e : ∀ s, win E.answer p s ≤ win E.answer p' s + win E.answer p'' s) : E.Pr p ≤ E.Pr p' + E.Pr p'' := by
  unfold Env.Pr
  rw [← ENNReal.toReal_add (law_ne_top E p') (law_ne_top E p'')]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨law_ne_top E p', law_ne_top E p''⟩) ?_
  simp only [law_true, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun s => by gcongr; exact e s
theorem pr_le_add_const (E : Env Q R) {p p' : Prog Q R Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (e : ∀ s, win E.answer p s ≤ win E.answer p' s + .ofReal ε) : E.Pr p ≤ E.Pr p' + ε := by
  unfold Env.Pr
  rw [← ENNReal.toReal_ofReal hε, ← ENNReal.toReal_add (law_ne_top E p') ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨law_ne_top E p', ENNReal.ofReal_ne_top⟩) ?_
  calc E.law p True ≤ ∑' s, E.start s * (win E.answer p' s + .ofReal ε) := by
        rw [law_true]; exact ENNReal.tsum_le_tsum fun s => by gcongr; exact e s
    _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, law_true]
theorem win_bind_mono (p : Prog Q R α) {f f' : α → Prog Q R Prop} (s : σ)
    (e : ∀ r ∈ (lawWith h p s).support, win h (f r.1) r.2 ≤ win h (f' r.1) r.2) : win h (p >>= f) s ≤ win h (p >>= f') s := by
  rw [win_bind, win_bind]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (lawWith h p s).support
  · gcongr; exact e r hr
  · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul, zero_mul]
theorem win_bind_le_add (p : Prog Q R α) {f f' f'' : α → Prog Q R Prop} (s : σ)
    (e : ∀ r ∈ (lawWith h p s).support, win h (f r.1) r.2 ≤ win h (f' r.1) r.2 + win h (f'' r.1) r.2) :
    win h (p >>= f) s ≤ win h (p >>= f') s + win h (p >>= f'') s := by
  simp only [win_bind, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (lawWith h p s).support
  · gcongr; exact e r hr
  · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul, zero_mul]
theorem win_bind_le_add_const (p : Prog Q R α) {f f' : α → Prog Q R Prop} (s : σ) (ε : ℝ≥0∞)
    (e : ∀ r ∈ (lawWith h p s).support, win h (f r.1) r.2 ≤ win h (f' r.1) r.2 + ε) :
    win h (p >>= f) s ≤ win h (p >>= f') s + ε := by
  calc win h (p >>= f) s ≤ ∑' r, lawWith h p s r * (win h (f' r.1) r.2 + ε) := by
        rw [win_bind]
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ (lawWith h p s).support
        · gcongr; exact e r hr
        · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul, zero_mul]
    _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, win_bind]
/-- If every result in the support is true, the program wins for sure. -/
theorem win_eq_one {p : Prog Q R Prop} {s : σ} (e : ∀ r ∈ (lawWith h p s).support, r.1) : win h p s = 1 := by
  rw [win_eq_measure, PMF.toOuterMeasure_apply_eq_one_iff]; exact e
theorem win_eq_zero {p : Prog Q R Prop} {s : σ} (e : ∀ r ∈ (lawWith h p s).support, ¬ r.1) : win h p s = 0 := by
  rw [win_eq_measure, PMF.toOuterMeasure_apply_eq_zero_iff]; exact Set.disjoint_left.2 e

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
theorem law_fixed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) : (Env.fixed g).law p = fixed g p := by
  have : ∀ p : Prog Z V α, (lawWith (Env.fixed g).answer p ()).map Prod.fst = fixed g p := fun p => by
    induction p with
    | ret a => simp [lawWith, fixed, PMF.pure_map]
    | draw p k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
    | ask x k ih => simp only [lawWith, fixed, Env.fixed, PMF.pure_bind] at *; exact ih _
  rw [← this]; exact PMF.pure_bind _ _
theorem law_eq_lazy (p : P α) (T) : law p T = lazy (fun _ => unif Out) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [law, lazy, ih]
  | ask x k ih => rw [law, lazy]; cases T x <;> simp only [ih]; congr!
theorem rom_pr (p : P Prop) : World.rom.Pr p = Pr p := by
  rw [Pr, law_eq_lazy, ← law_random]; rfl

/-! ## Counts of calls -/
theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {n m : ℕ} (hp : p.Calls o n) (e : n ≤ m) : p.Calls o m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b) e
  | ask x k ih => exact ⟨hp.1.trans e, fun r => ih r (hp.2 r) (by omega)⟩
theorem calls_bind {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (hp : p.Calls o n)
    (hf : ∀ a, (f a).Calls o m) : (p >>= f).Calls o (n + m) := by
  induction p generalizing n with
  | ret a => exact calls_mono (hf a) (by omega)
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => calls_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
theorem calls_pure {o : Q → Bool} (a : α) (n : ℕ) : (pure a : Prog Q R α).Calls o n := trivial
theorem calls_sample {o : Q → Bool} (p : PMF α) (n : ℕ) : (sample p : Prog Q R α).Calls o n := fun _ => trivial
theorem law_calls_of_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
end Common.Ladder
